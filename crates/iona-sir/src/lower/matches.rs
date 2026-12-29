//! Match lowering: the scrutinee, each arm's pattern and binders, and the releases a match ends with.

use super::*;

impl<'a> Lowering<'a> {
    /// The data type a core type is an instance of: its declared type, or the head of an application.
    pub(super) fn core_data_head(&self, core: CoreTypeId) -> Result<DataId, LowerError> {
        let mut head = core;
        while let CoreTy::Apply(f, _) = self.program.types.get(head) {
            head = f;
        }
        match self.program.types.get(head) {
            CoreTy::Data(def) => self.data_of[def.index()]
                .ok_or_else(|| bug("a type names a non-data definition", String::new())),
            CoreTy::Union(index) => self.union_data(index),
            _ => Err(bug("a match on a type that is not data", String::new())),
        }
    }

    pub(super) fn start_match(&mut self, i: usize, kids: &[usize]) -> Result<(), LowerError> {
        let body = self.body();
        let scrut = kids[0];
        let scrut_ty = body.ty[scrut];
        let ty = self.ty(body.ty[i])?;
        let roots = self.roots_of(i, ty)?;
        let dst = if self.is_tail(i) {
            for &arm in &kids[1..] {
                let arm_kids = body.children(arm);
                self.mark_tail(arm_kids[2]);
            }
            self.result_local()
        } else {
            self.temp(ty, roots)
        };
        let mut consumed = None;
        let (data, mode, placed) = match self.program.types.get(scrut_ty) {
            CoreTy::Ref(ref_mode_of, inner) => {
                // A reference is matched through. A data referent is matched by reference, from
                // the reference's own value (match_scrut); an integer referent is copied out of it.
                match self.program.types.get(inner) {
                    CoreTy::Data(_) | CoreTy::Apply(..) | CoreTy::Union(_) => {
                        let data = self.core_data_head(inner)?;
                        let mode = MatchMode::Ref(ref_mode_of);
                        let placed = if body.kind[scrut].is_place() {
                            let (place, _) = self.place_of(scrut, true)?;
                            // Matching a moved reference through it consumes the reference: its
                            // local is released once the match is done, when the arms' references
                            // are out of scope.
                            if body.mode[scrut] == Some(UseMode::Move) && place.path.len == 0 {
                                consumed = Some(place.local);
                            }
                            Some(place)
                        } else {
                            // Any other reference is held in a temporary (match_scrut).
                            None
                        };
                        (Some(data), mode, placed)
                    }
                    CoreTy::Int => (None, MatchMode::Move, None),
                    CoreTy::Unknown => {
                        return Err(bug(
                            "a type was not inferred before lowering",
                            String::new(),
                        ));
                    }
                    _ => return Err(bug("a reference to a reference is matched", String::new())),
                }
            }
            CoreTy::Data(_) | CoreTy::Apply(..) | CoreTy::Union(_) => {
                let data = self.core_data_head(scrut_ty)?;
                match body.kind[scrut] {
                    Kind::Local | Kind::Field if body.mode[scrut].is_some() => {
                        let (place, _) = self.place_of(scrut, false)?;
                        (Some(data), MatchMode::Move, Some(place))
                    }
                    _ => (Some(data), MatchMode::Move, None),
                }
            }
            CoreTy::Int => (None, MatchMode::Move, None),
            CoreTy::Param { .. } => {
                return Err(bug("a match on a type parameter", String::new()));
            }
            CoreTy::Proj { .. } => {
                return Err(LowerError::Unsupported {
                    what: "a match on an associated type",
                    span: body.origin[scrut],
                    item: "15",
                });
            }
            CoreTy::Fn(_) => {
                return Err(bug("a match on a function value", String::new()));
            }
            CoreTy::Session(_) => {
                return Err(bug("a match on a session type", String::new()));
            }
            CoreTy::Unknown => {
                return Err(bug(
                    "a type was not inferred before lowering",
                    String::new(),
                ));
            }
        };
        // The reader decided the route once; a chain is every match that is not one switch.
        let chain = !body.flat[i];
        self.arm_scopes.push(ArmScope::Match(i));
        self.frames.push(Frame::Match(MatchFrame {
            node: i,
            dst,
            data,
            mode,
            scrut: placed,
            int_temp: None,
            int_place: None,
            consumed,
            scrut_ref: None,
            arms: Vec::new(),
            chain,
            done: None,
        }));
        self.tasks.push(Task::Finish(i));
        for &arm in kids[1..].iter().rev() {
            self.tasks.push(Task::Visit(arm));
        }
        if placed.is_none() {
            self.tasks.push(Task::MatchScrut(i));
            self.tasks.push(Task::Visit(scrut));
        }
        Ok(())
    }

    /// Sets the scrutinee of a match whose value was computed: a data value is put in a temporary
    /// the match consumes; an integer is kept in a temporary, and the match reads a copy of it.
    pub(super) fn match_scrut(&mut self, i: usize) -> Result<(), LowerError> {
        let val = self.pop_val()?;
        let Some(Frame::Match(frame)) = self.frames.last_mut() else {
            return Err(bug("a scrutinee has no match", String::new()));
        };
        debug_assert_eq!(frame.node, i);
        let data = frame.data;
        // A reference scrutinee is held in a temporary that carries its roots; the match reads
        // its referent, and the temporary is released after the match.
        let through_ref = self.m.is_ref(val.ty);
        let roots = if through_ref {
            let scrut_node = self.body().children(i)[0];
            self.roots_of(scrut_node, val.ty)?
        } else {
            None
        };
        if data.is_some() {
            let t = self.temp(val.ty, roots);
            self.emit_here(Stmt::Assign {
                dst: whole(t),
                rv: Rvalue::Use(val.op),
            });
            let place = if through_ref { deref_of(t) } else { whole(t) };
            if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                frame.scrut = Some(place);
                frame.scrut_ref = through_ref.then_some(t);
            }
        } else {
            // An integer matched through a reference is copied out of its referent.
            // A chain's place is the referent itself: its tests copy from it, and a catch-all
            // binder borrows it, from the reference's roots.
            let (op, value_ty, referent) = if through_ref {
                let r = self.temp(val.ty, roots);
                self.emit_here(Stmt::Assign {
                    dst: whole(r),
                    rv: Rvalue::Use(val.op),
                });
                if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                    frame.scrut_ref = Some(r);
                }
                (Operand::Copy(deref_of(r)), self.int_ty, Some(deref_of(r)))
            } else {
                // An integer scrutinee that a match views or edits names a place that stays
                // whole for the match, so a binder Own holds as a reference of it borrows the
                // place itself. A moved scrutinee is consumed, and its binders are copies.
                let scrut_node = self.body().children(i)[0];
                let body = self.body();
                let kept = matches!(body.mode[scrut_node], Some(UseMode::View | UseMode::Mut));
                let named = body.kind[scrut_node].is_place() && kept;
                let place = if named {
                    Some(self.place_of(scrut_node, false)?.0)
                } else {
                    None
                };
                (val.op, val.ty, place)
            };
            if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                frame.int_place = referent;
            }
            let s = self.temp(value_ty, None);
            self.emit_here(Stmt::Assign {
                dst: whole(s),
                rv: Rvalue::Use(op),
            });
            if let Some(Frame::Match(frame)) = self.frames.last()
                && frame.chain
            {
                // A chain copies the integer for each test, so the place itself is the place of
                // the tests when there is one, and the temporary otherwise.
                let Some(Frame::Match(frame)) = self.frames.last_mut() else {
                    unreachable!("the match frame is on top");
                };
                frame.scrut = Some(referent.unwrap_or(whole(s)));
                frame.int_temp = Some(s);
                return Ok(());
            }
            let m = self.temp(value_ty, None);
            self.emit_here(Stmt::Assign {
                dst: whole(m),
                rv: Rvalue::Use(Operand::Copy(whole(s))),
            });
            if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                frame.scrut = Some(whole(m));
                frame.int_temp = Some(s);
            }
        }
        Ok(())
    }

    pub(super) fn start_arm(&mut self, i: usize, kids: &[usize]) -> Result<(), LowerError> {
        let body = self.body();
        let pattern = kids[1];
        let body_node = kids[2];
        let (data, scrut_place, mode, int_temp, int_place, dst, chain, done) =
            match self.frames.last() {
                Some(Frame::Match(frame)) => (
                    frame.data,
                    frame.scrut,
                    frame.mode,
                    frame.int_temp,
                    frame.int_place,
                    frame.dst,
                    frame.chain,
                    frame.done,
                ),
                _ => return Err(bug("an arm is outside its match", String::new())),
            };
        if chain {
            let done = match done {
                Some(done) => done,
                None => {
                    let done = self.open_done(i);
                    if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                        frame.done = Some(done);
                    }
                    done
                }
            };
            let scrut =
                scrut_place.ok_or_else(|| bug("a chain has no scrutinee", String::new()))?;
            let arm = self.start_chain_arm(i, pattern, done, scrut, mode, dst)?;
            self.arm_scopes.push(ArmScope::Arm(i));
            self.frames.push(Frame::ChainArm(arm));
            self.tasks.push(Task::Finish(i));
            self.tasks.push(Task::Visit(body_node));
            return Ok(());
        }
        self.open_region();
        self.note_mark(i);
        let (key, binders) = match body.kind[pattern] {
            Kind::PCtor => {
                if data.is_none() {
                    return Err(bug("a constructor arm in an integer match", String::new()));
                }
                let ctor = self.pattern_ctor(pattern)?;
                let subs = body.children(pattern);
                let fields = self.m.fields_of(ctor).len();
                if subs.len() != fields {
                    return Err(bug(
                        "a constructor pattern has the wrong arity",
                        String::new(),
                    ));
                }
                let mut binders = Vec::with_capacity(subs.len());
                for &sub in &subs {
                    // The route decided a switch only for variable sub-patterns.
                    if body.kind[sub] != Kind::PVar {
                        return Err(bug("a switch arm has a nested pattern", String::new()));
                    }
                    let core = body.payload[sub];
                    let ty = self.ty(body.ty[sub])?;
                    let roots = if self.m.is_ref(ty) {
                        match (mode, scrut_place) {
                            (MatchMode::Ref(_), Some(place)) => Roots::Inherit(place.local),
                            _ => self.roots_of(sub, ty)?.unwrap_or(Roots::None),
                        }
                    } else {
                        Roots::None
                    };
                    let name = self.core_local_name(core);
                    let region = self.binder_region(ty, self.cur());
                    let local = self.declare(region, name, ty, LocalKind::Binder, roots);
                    self.local_of[core as usize] = Some(local);
                    binders.push(local);
                }
                (ArmKey::Ctor(ctor), binders)
            }
            Kind::PLit => {
                if data.is_some() {
                    return Err(bug("a literal arm in a constructor match", String::new()));
                }
                let value = body.literals[body.payload[pattern] as usize];
                (ArmKey::Int(value), Vec::new())
            }
            Kind::PVar => {
                if data.is_some() {
                    // A constructor match with a catch-all is a chain, so the switch never sees one.
                    return Err(bug(
                        "a switch has a catch-all constructor arm",
                        String::new(),
                    ));
                }
                let core = body.payload[pattern];
                let name = self.core_local_name(core);
                let ty = self.ty(body.ty[pattern])?;
                if let Ty::Ref(r, _) = self.m.ty(ty) {
                    // Own holds the binder as a reference of the scrutinee's place, so it borrows
                    // that place, and its roots are the place's roots.
                    let place = int_place
                        .ok_or_else(|| bug("an integer binder has no place", String::new()))?;
                    let roots = self.roots_of(pattern, ty)?.unwrap_or(Roots::None);
                    let region = self.binder_region(ty, self.cur());
                    let local = self.declare(region, name, ty, LocalKind::Binder, roots);
                    self.local_of[core as usize] = Some(local);
                    self.emit(
                        Stmt::Assign {
                            dst: whole(local),
                            rv: Rvalue::Borrow(r, place),
                        },
                        i,
                    );
                } else {
                    let int = self.int_ty;
                    let region = self.binder_region(int, self.cur());
                    let local = self.declare(region, name, int, LocalKind::Binder, Roots::None);
                    self.local_of[core as usize] = Some(local);
                    let source = int_temp
                        .ok_or_else(|| bug("an integer match has no copy", String::new()))?;
                    self.emit(
                        Stmt::Assign {
                            dst: whole(local),
                            rv: Rvalue::Use(Operand::Copy(whole(source))),
                        },
                        i,
                    );
                }
                (ArmKey::Default, Vec::new())
            }
            _ => return Err(bug("an arm has an unexpected pattern", String::new())),
        };
        self.arm_scopes.push(ArmScope::Arm(i));
        self.frames.push(Frame::Arm { dst, key, binders });
        self.tasks.push(Task::Finish(i));
        self.tasks.push(Task::Visit(body_node));
        Ok(())
    }

    pub(super) fn finish_arm(&mut self, i: usize) -> Result<(), LowerError> {
        if let Some(Frame::ChainArm(_)) = self.frames.last() {
            let Some(Frame::ChainArm(arm)) = self.frames.pop() else {
                unreachable!("the frame is a chain arm");
            };
            self.arm_scopes.pop();
            return self.finish_chain_arm(i, arm);
        }
        self.arm_scopes.pop();
        let Some(Frame::Arm {
            dst, key, binders, ..
        }) = self.frames.pop()
        else {
            return Err(bug("an arm ends without its frame", String::new()));
        };
        let val = self.pop_val()?;
        self.assign_result(dst, val.op, i);
        self.release_scope(i as u32, i)?;
        let region = self.close_region();
        let arm = ArmDef {
            key,
            binders,
            body: RegionId(region as u32),
        };
        match self.frames.last_mut() {
            Some(Frame::Match(frame)) => frame.arms.push(arm),
            _ => return Err(bug("an arm ends outside its match", String::new())),
        }
        Ok(())
    }

    pub(super) fn finish_match(&mut self, i: usize) -> Result<(), LowerError> {
        let Some(Frame::Match(mut frame)) = self.frames.pop() else {
            return Err(bug("a match ends without its frame", String::new()));
        };
        self.arm_scopes.pop();
        if frame.chain {
            self.finish_chain_done(i, frame.done);
            return self.finish_match_releases(i, frame);
        }
        // An arm the match lacks is unreachable: a value nothing matches is a fault.
        let mut arms = std::mem::take(&mut frame.arms);
        if let Some(data) = frame.data {
            // The matched type, with its references taken off: a default arm binds its fields at it.
            let body = self.body();
            let mut core = body.ty[body.children(i)[0]];
            while let CoreTy::Ref(_, inner) = self.program.types.get(core) {
                core = inner;
            }
            let applied = self.ty(core)?;
            let range = self.m.datas[data.0 as usize].ctors;
            // Which of the type's constructors the arms name: one pass over the arms, then one
            // over the constructors, so the cost is linear in both.
            let mut covered = vec![false; range.len as usize];
            for a in &arms {
                if let ArmKey::Ctor(c) = a.key
                    && c.0 >= range.start
                    && c.0 < range.start + range.len
                {
                    covered[(c.0 - range.start) as usize] = true;
                }
            }
            for k in range.start..range.start + range.len {
                let cid = CtorId(k);
                if !covered[(k - range.start) as usize] {
                    let fields = self.m.ctors[k as usize].fields;
                    let region = self.new_region();
                    let mut binders = Vec::with_capacity(fields.len as usize);
                    for (k, _) in (fields.start..fields.start + fields.len).enumerate() {
                        let fty = self.m.field_ty(applied, cid, k).unwrap_or(applied);
                        let name = self.tmp;
                        binders.push(self.declare(
                            region,
                            name,
                            fty,
                            LocalKind::Binder,
                            Roots::None,
                        ));
                    }
                    self.bufs[region].stmts.push((Stmt::Unreachable, None));
                    arms.push(ArmDef {
                        key: ArmKey::Ctor(cid),
                        binders,
                        body: RegionId(region as u32),
                    });
                }
            }
        } else if !arms.iter().any(|a| a.key == ArmKey::Default) {
            let region = self.new_region();
            self.bufs[region].stmts.push((Stmt::Unreachable, None));
            arms.push(ArmDef {
                key: ArmKey::Default,
                binders: Vec::new(),
                body: RegionId(region as u32),
            });
        }
        // The default arm comes last, as the verifier requires.
        arms.sort_by_key(|a| a.key == ArmKey::Default);
        let start = self.arms.len() as u32;
        for arm in arms {
            let binders = self.list(&arm.binders);
            self.arms.push(Arm {
                key: arm.key,
                binders,
                body: arm.body,
            });
        }
        let range = Range {
            start,
            len: self.arms.len() as u32 - start,
        };
        let scrut = frame
            .scrut
            .ok_or_else(|| bug("a match has no scrutinee", String::new()))?;
        self.emit(
            Stmt::Match {
                scrut,
                mode: frame.mode,
                arms: range,
            },
            i,
        );
        self.finish_match_releases(i, frame)
    }

    /// The end of a match, after its statements: the locals Own releases after it, the integer
    /// temporary and the reference a by-reference match consumed. Its value is pushed.
    pub(super) fn finish_match_releases(
        &mut self,
        i: usize,
        frame: MatchFrame,
    ) -> Result<(), LowerError> {
        let body = self.body();
        // The released locals of Own's residue, and the integer temporary.
        let drops = &body.drops;
        let mut k = drops.partition_point(|d| (d.matched as usize) < i);
        while k < drops.len() && drops[k].matched as usize == i {
            let local = self.local_of[drops[k].local as usize]
                .ok_or_else(|| bug("a match releases an undeclared local", String::new()))?;
            self.emit(Stmt::Release(local), i);
            k += 1;
        }
        if let Some(s) = frame.int_temp {
            self.emit(Stmt::Release(s), i);
        }
        if let Some(local) = frame.consumed {
            self.emit(Stmt::Release(local), i);
        }
        if let Some(local) = frame.scrut_ref {
            self.emit(Stmt::Release(local), i);
        }
        let ty = self.locals[frame.dst.0 as usize].ty;
        self.vals.push(Val {
            op: Operand::Move(whole(frame.dst)),
            ty,
        });
        Ok(())
    }
}
