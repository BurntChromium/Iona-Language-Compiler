//! Chain-form matches: a match whose arms do not reduce to one switch on the tags of its
//! scrutinee (a nested pattern, a catch-all, a literal inside a constructor, or a constructor
//! named twice) is tried arm by arm.
//!
//! Each arm opens a block. Its pattern is walked twice. The **tests** walk it with views of the
//! scrutinee, copying each integer they read, and an arm that fails a test exits its block, which
//! starts the next arm. Nothing is moved or bound by a test, and a test creates no reference the
//! program can name. Once every test has passed, the **binds** walk the pattern again in the
//! match's mode (move, view or edit), binding the arm's binders, and the body runs in the
//! innermost region. Nothing is copied: a body is placed once, and each test is one match with
//! its selected constructor and a default arm, so the code is linear in the patterns' size.

use super::*;

/// Which walk of an arm's pattern is running.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Phase {
    /// A test, whose failing case exits the block of the arm (given by its index).
    Test(usize),
    Bind,
}

/// The block a test exits to, for a test walk.
fn block(phase: Phase) -> usize {
    match phase {
        Phase::Test(block) => block,
        Phase::Bind => unreachable!("only a test exits to its arm's block"),
    }
}

/// One match on a place, opened for an arm and finished when the arm's body is done. Its arms are
/// the selected constructor or literal and, when the type has others, a default arm.
pub(super) struct Level {
    /// The region the match statement goes into.
    parent: usize,
    /// The selected arm's region. It is open until the level is finished.
    selected: usize,
    /// The default arm's region: an exit to the arm's block in a test, unreachable in a bind.
    other: Option<usize>,
    scrut: Place,
    mode: MatchMode,
    key: ArmKey,
    binders: Vec<LocalId>,
}

/// An arm of a chain-form match while its body is lowered.
pub(super) struct ChainArm {
    dst: LocalId,
    /// The arm's block, which its tests exit to reach the next arm.
    block: usize,
    /// The done block of the match, which the arm's body exits to.
    done: usize,
    /// The levels opened by the arm's tests and binds, outermost first.
    levels: Vec<Level>,
}

/// Whether a match can be one switch. A match of constructors is flat when each names a constructor
/// once, with catch-alls for its fields only. An integer match is flat when its literals are
/// distinct and at most one catch-all comes last. Any other match is a chain.
pub(super) fn is_flat(body: &Body, kids: &[usize]) -> bool {
    let arms = &kids[1..];
    let Some(&first) = arms.first() else {
        return true;
    };
    let kind_of = |arm: usize| body.kind[children(body, arm)[1]];
    match kind_of(first) {
        Kind::PCtor => {
            let mut seen: Vec<u32> = Vec::with_capacity(arms.len());
            for &arm in arms {
                let pattern = children(body, arm)[1];
                if body.kind[pattern] != Kind::PCtor {
                    return false;
                }
                let subs = children(body, pattern);
                if subs.iter().any(|&s| body.kind[s] != Kind::PVar) {
                    return false;
                }
                let c = body.payload[pattern];
                if seen.contains(&c) {
                    return false;
                }
                seen.push(c);
            }
            true
        }
        Kind::PLit => {
            let mut seen: Vec<i64> = Vec::with_capacity(arms.len());
            for (k, &arm) in arms.iter().enumerate() {
                let pattern = children(body, arm)[1];
                match body.kind[pattern] {
                    Kind::PLit => {
                        let v = body.literals[body.payload[pattern] as usize];
                        if seen.contains(&v) {
                            return false;
                        }
                        seen.push(v);
                    }
                    Kind::PVar if k + 1 == arms.len() => {}
                    _ => return false,
                }
            }
            true
        }
        _ => false,
    }
}

impl<'a> Lowering<'a> {
    /// Opens the done block of a chain-form match, when its first arm starts. The block is
    /// declared in the match's region, so it runs after the match's scrutinee.
    pub(super) fn open_done(&mut self, node: usize) -> usize {
        let done = self.new_region();
        self.emit(Stmt::Block(RegionId(done as u32)), node);
        self.open.push(done);
        done
    }

    /// Starts an arm of a chain-form match: opens its block, runs the arm's tests, then its binds,
    /// and leaves the innermost region open for the body.
    pub(super) fn start_chain_arm(
        &mut self,
        i: usize,
        pattern: usize,
        done: usize,
        scrut: Place,
        mode: MatchMode,
        dst: LocalId,
    ) -> Result<ChainArm, LowerError> {
        let body = self.body();
        let block = self.new_region();
        self.emit(Stmt::Block(RegionId(block as u32)), i);
        self.open.push(block);
        let mut arm = ChainArm {
            dst,
            block,
            done,
            levels: Vec::new(),
        };
        if body.kind[pattern] == Kind::PVar {
            self.bind_catch_all(pattern, scrut, mode)?;
        } else {
            let levels = &mut arm.levels;
            self.pattern(
                pattern,
                scrut,
                MatchMode::Ref(RefMode::View),
                Phase::Test(block),
                mode,
                levels,
            )?;
            self.pattern(pattern, scrut, mode, Phase::Bind, mode, levels)?;
        }
        Ok(arm)
    }

    /// Walks a pattern at a place. A test (`Phase::Test`) matches the place by view, and an
    /// integer is copied and matched. A bind matches by `mode`, and binds the constructor's fields.
    /// `outer` is the mode of the match; a nested place is a view of its parent's field in a test,
    /// and a reference in a by-reference match.
    fn pattern(
        &mut self,
        p: usize,
        place: Place,
        mode: MatchMode,
        phase: Phase,
        outer: MatchMode,
        levels: &mut Vec<Level>,
    ) -> Result<(), LowerError> {
        let body = self.body();
        match body.kind[p] {
            Kind::PLit => {
                if phase == Phase::Bind {
                    // An integer binds nothing: its test already selected the arm.
                    return Ok(());
                }
                let value = body.literals[body.payload[p] as usize];
                let int = self.int_ty;
                let t = self.temp(int, None);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Use(Operand::Copy(place)),
                    },
                    p,
                );
                let parent = self.cur();
                let selected = self.new_region();
                let other = self.new_region();
                self.bufs[other]
                    .stmts
                    .push((Stmt::Exit(RegionId(block(phase) as u32)), None));
                levels.push(Level {
                    parent,
                    selected,
                    other: Some(other),
                    scrut: whole(t),
                    mode: MatchMode::Move,
                    key: ArmKey::Int(value),
                    binders: Vec::new(),
                });
                self.open.push(selected);
                Ok(())
            }
            Kind::PCtor => self.ctor_level(p, place, mode, phase, outer, levels),
            Kind::PVar => Ok(()),
            _ => Err(bug("a pattern has an unexpected kind", String::new())),
        }
    }

    /// One constructor level: a match on `place` whose selected arm binds the fields, then the
    /// nested patterns of the fields, inside the selected arm.
    fn ctor_level(
        &mut self,
        p: usize,
        place: Place,
        mode: MatchMode,
        phase: Phase,
        outer: MatchMode,
        levels: &mut Vec<Level>,
    ) -> Result<(), LowerError> {
        let body = self.body();
        let ctor = self.ctor_of[body.payload[p] as usize]
            .ok_or_else(|| bug("a pattern names a non-constructor", String::new()))?;
        let fields: Vec<Field> = self.m.fields_of(ctor).to_vec();
        let data = self.m.ctors[ctor.ix()].data;
        let subs = children(body, p);
        if subs.len() != fields.len() {
            return Err(bug(
                "a constructor pattern has the wrong arity",
                String::new(),
            ));
        }
        // A test matches by view, whatever the match's mode; a bind matches by the mode.
        let level_mode = match phase {
            Phase::Test(_) => MatchMode::Ref(RefMode::View),
            Phase::Bind => mode,
        };
        let parent = self.cur();
        let selected = self.new_region();
        let other = if self.m.ctors_of(data).len() > 1 {
            let region = self.new_region();
            let stmt = match phase {
                Phase::Test(block) => Stmt::Exit(RegionId(block as u32)),
                Phase::Bind => Stmt::Unreachable,
            };
            self.bufs[region].stmts.push((stmt, None));
            Some(region)
        } else {
            None
        };
        levels.push(Level {
            parent,
            selected,
            other,
            scrut: place,
            mode: level_mode,
            key: ArmKey::Ctor(ctor),
            binders: Vec::new(),
        });
        let level = levels.len() - 1;
        self.open.push(selected);

        // The binders of the selected arm: one per field. A nested pattern's field is bound to a
        // temporary, which the nested walk then matches.
        let mut binders = Vec::with_capacity(fields.len());
        let mut nested = Vec::new();
        for (&sub, field) in subs.iter().zip(&fields) {
            let sub_kind = body.kind[sub];
            match (phase, sub_kind) {
                (Phase::Test(_), _) => {
                    let ty = self.m.intern(Ty::Ref(RefMode::View, field.ty));
                    let t = self.declare(
                        selected,
                        self.tmp,
                        ty,
                        LocalKind::Binder,
                        Roots::Inherit(place.local),
                    );
                    binders.push(t);
                    if sub_kind != Kind::PVar {
                        nested.push((sub, t, true));
                    }
                }
                (Phase::Bind, Kind::PVar) => {
                    let core = body.payload[sub];
                    let ty = self.ty(body.ty[sub])?;
                    let roots = if self.is_ref(ty) {
                        match mode {
                            MatchMode::Ref(_) => Roots::Inherit(place.local),
                            MatchMode::Move => self.roots_of(sub, ty)?.unwrap_or(Roots::None),
                        }
                    } else {
                        Roots::None
                    };
                    let name = self.core_local_name(core);
                    let local = self.declare(selected, name, ty, LocalKind::Binder, roots);
                    self.local_of[core as usize] = Some(local);
                    binders.push(local);
                }
                (Phase::Bind, _) => {
                    let by_ref = matches!(mode, MatchMode::Ref(_));
                    let ty = match mode {
                        MatchMode::Move => field.ty,
                        MatchMode::Ref(r) => self.m.intern(Ty::Ref(r, field.ty)),
                    };
                    let roots = if by_ref {
                        Roots::Inherit(place.local)
                    } else {
                        Roots::None
                    };
                    let t = self.declare(selected, self.tmp, ty, LocalKind::Binder, roots);
                    binders.push(t);
                    nested.push((sub, t, by_ref));
                }
            }
        }
        levels[level].binders = binders;

        for (sub, t, by_ref) in nested {
            // A test looks through the view it bound; a bind looks through a reference, or moves
            // an owned field into the nested match.
            let (sub_place, sub_mode) = match (phase, by_ref) {
                (Phase::Test(_), _) => (deref_of(t), MatchMode::Ref(RefMode::View)),
                (Phase::Bind, true) => (deref_of(t), mode),
                (Phase::Bind, false) => (whole(t), MatchMode::Move),
            };
            self.pattern(sub, sub_place, sub_mode, phase, outer, levels)?;
        }
        Ok(())
    }

    /// A catch-all arm binds the whole scrutinee: a view or edit of it by a by-reference match, a
    /// move out of it, or a copy of an integer.
    fn bind_catch_all(
        &mut self,
        p: usize,
        scrut: Place,
        mode: MatchMode,
    ) -> Result<(), LowerError> {
        let body = self.body();
        let core = body.payload[p];
        let ty = self.ty(body.ty[p])?;
        let roots = self.roots_of(p, ty)?.unwrap_or(Roots::None);
        let name = self.core_local_name(core);
        let local = self.declare(self.cur(), name, ty, LocalKind::Binder, roots);
        self.local_of[core as usize] = Some(local);
        let rv = match self.m.ty(ty) {
            Ty::Ref(r, _) => Rvalue::Borrow(r, scrut),
            Ty::Int => Rvalue::Use(Operand::Copy(scrut)),
            Ty::Data(_) => {
                debug_assert_eq!(mode, MatchMode::Move, "an owned catch-all is by move");
                Rvalue::Use(Operand::Move(scrut))
            }
        };
        self.emit(
            Stmt::Assign {
                dst: whole(local),
                rv,
            },
            p,
        );
        Ok(())
    }

    /// Finishes an arm of a chain-form match, after its body: the body's value, the arm's scope
    /// ends, the exit to the done block, then the arm's levels and its block.
    pub(super) fn finish_chain_arm(&mut self, i: usize, arm: ChainArm) -> Result<(), LowerError> {
        let val = self.pop_val()?;
        self.assign_result(arm.dst, val.op, i);
        self.release_scope(i as u32, i)?;
        self.emit(Stmt::Exit(RegionId(arm.done as u32)), i);
        self.finish_levels(arm.levels, i)?;
        if self.open.pop() != Some(arm.block) {
            return Err(bug("an arm's block is closed out of order", String::new()));
        }
        Ok(())
    }

    /// Finishes pattern levels, innermost first: each selected region closes, and its match goes
    /// into the region it was opened in.
    pub(super) fn finish_levels(
        &mut self,
        levels: Vec<Level>,
        node: usize,
    ) -> Result<(), LowerError> {
        let span = self.lower_span(self.body().origin[node]);
        for level in levels.into_iter().rev() {
            if self.open.pop() != Some(level.selected) {
                return Err(bug("a pattern level is closed out of order", String::new()));
            }
            let mut defs = vec![ArmDef {
                key: level.key,
                binders: level.binders,
                body: RegionId(level.selected as u32),
            }];
            if let Some(other) = level.other {
                defs.push(ArmDef {
                    key: ArmKey::Default,
                    binders: Vec::new(),
                    body: RegionId(other as u32),
                });
            }
            let start = self.arms.len() as u32;
            for def in defs {
                let binders = self.list(&def.binders);
                self.arms.push(Arm {
                    key: def.key,
                    binders,
                    body: def.body,
                });
            }
            let range = Range {
                start,
                len: self.arms.len() as u32 - start,
            };
            self.bufs[level.parent].stmts.push((
                Stmt::Match {
                    scrut: level.scrut,
                    mode: level.mode,
                    arms: range,
                },
                Some(span),
            ));
        }
        Ok(())
    }

    /// Binds a destructuring `let`'s pattern to the value in `place`: owned, or a reference that
    /// the pattern looks through. The levels it opens are returned to the let, which keeps them
    /// open for its body.
    pub(super) fn bind_destructure(
        &mut self,
        p: usize,
        place: Place,
        mode: MatchMode,
        levels: &mut Vec<Level>,
    ) -> Result<(), LowerError> {
        self.pattern(p, place, mode, Phase::Bind, mode, levels)
    }

    /// Finishes a chain-form match's done block: unreachable when no arm matched, and it is
    /// placed in the match's region if no arm started it.
    pub(super) fn finish_chain_done(&mut self, node: usize, done: Option<usize>) {
        match done {
            Some(done) => {
                self.bufs[done].stmts.push((Stmt::Unreachable, None));
                if self.open.pop() != Some(done) {
                    unreachable!("the done block is the innermost open region");
                }
            }
            None => {
                let done = self.new_region();
                self.bufs[done].stmts.push((Stmt::Unreachable, None));
                self.emit(Stmt::Block(RegionId(done as u32)), node);
            }
        }
    }
}

/// A deref of a reference local, as a place.
pub(super) fn deref_of(local: LocalId) -> Place {
    Place {
        deref: true,
        local,
        path: Range::default(),
    }
}
