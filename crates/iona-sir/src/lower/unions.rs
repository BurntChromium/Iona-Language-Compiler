//! Error unions. A union is declared as a data type whose constructors are its members' constructors,
//! and a value is widened to a union where inference widened the node that leaves it. Lowering decides
//! each widening once, from the core, and this module builds its code: the widening of a value, and the
//! function that moves a value from one union to another.

use iona_core::Ty as CoreTy;

use super::*;

impl<'a> Lowering<'a> {
    /// Widens the value a node leaves on the stack, when inference widened the node to an error union:
    /// a constructor written where the union is expected, or the error of a `?`. The value becomes a
    /// temporary of the union, by a [`Rvalue::Widen`] of a member or a call of the pair's widening
    /// function for a union. Every node that leaves a value passes through here, so every operand
    /// and every arm is widened where it is produced.
    pub(super) fn widen_node(&mut self, i: usize) -> Result<(), LowerError> {
        let body = self.body();
        let Some(union) = body.widened_to(i) else {
            return Ok(());
        };
        let CoreTy::Union(index) = self.program.types.get(union) else {
            return Err(bug(
                "a widening's target is not an error union",
                String::new(),
            ));
        };
        let to = self.union_data(index)?;
        let ty = self.m.intern(Ty::Data(to));
        let val = self.pop_val()?;
        let roots = self.roots_of(i, ty)?;
        let t = self.temp(ty, roots);
        let union_source = match self.program.types.get(body.ty[i]) {
            CoreTy::Union(from) if body.kind[i] != Kind::Construct => Some(from),
            _ => None,
        };
        let rv = if let Some(from) = union_source {
            if let Some(base) = self.contiguous_union_offset(from, index) {
                let from_data = self.union_data(from)?;
                Rvalue::Widen(Widening {
                    src: val.op,
                    from: from_data,
                    to,
                    base,
                })
            } else {
                let widener = self.union_widener(from, index)?;
                let args = self.operand_range(&[val.op]);
                Rvalue::Call(widener, Range::default(), args, Range::default())
            }
        } else {
            // A constructor's value is of its member's type, whatever type the node has.
            let member = if body.kind[i] == Kind::Construct {
                self.ctor_member(body.payload[i] as usize)?
            } else {
                match self.program.types.get(body.ty[i]) {
                    CoreTy::Data(member) => member,
                    _ => return Err(bug("a widened value is not a data type", String::new())),
                }
            };
            let from = self.data_of[member.index()]
                .ok_or_else(|| bug("a widened value has no data type", String::new()))?;
            let base = self
                .program
                .types
                .union_offset(index, member)
                .ok_or_else(|| {
                    bug(
                        "a widened value is not a member of its union",
                        String::new(),
                    )
                })?;
            Rvalue::Widen(Widening {
                src: val.op,
                from,
                to,
                base,
            })
        };
        self.emit(Stmt::Assign { dst: whole(t), rv }, i);
        self.vals.push(Val {
            op: Operand::Move(whole(t)),
            ty,
        });
        Ok(())
    }

    /// Returns `Some(delta)` when every member of error union `from` sits at `from_base + delta`
    /// in error union `to`, allowing an inline [`Rvalue::Widen`] without emitting a helper function.
    fn contiguous_union_offset(&self, from: u32, to: u32) -> Option<u32> {
        let mut delta: Option<u32> = None;
        for &member in self.program.types.union_members(from) {
            let from_base = self.program.types.union_offset(from, member)?;
            let to_base = self.program.types.union_offset(to, member)?;
            let d = to_base.checked_sub(from_base)?;
            match delta {
                None => delta = Some(d),
                Some(prev) if prev == d => {}
                Some(_) => return None,
            }
        }
        delta
    }

    /// The function that widens a value of the error union `from` to the union `to`, which has all
    /// of `from`'s members. It matches each constructor of `from` and builds the constructor of `to`
    /// for the same member constructor, so one function serves every widening of the pair. Its code
    /// is one arm per constructor of `from`, and each widening is one call.
    pub(super) fn union_widener(&mut self, from: u32, to: u32) -> Result<GlobalId, LowerError> {
        if let Some(&global) = self.wideners.get(&(from, to)) {
            return Ok(global);
        }
        let program = self.program;
        let from_data = self.union_data(from)?;
        let to_data = self.union_data(to)?;
        let from_ty = self.m.intern(Ty::Data(from_data));
        let to_ty = self.m.intern(Ty::Data(to_data));
        let text = format!("widen_union_{from}_{to}");
        let name = self.m.sym(&text);
        let mut f = Function::new(name, to_ty, self.result);
        let value = self.m.sym("value");
        let x = LocalId(f.locals.len() as u32);
        f.locals.push(Local {
            name: value,
            ty: from_ty,
            kind: LocalKind::Param,
            region: RegionId(0),
            roots: Roots::None,
        });
        f.params.push(x);
        // Region 0 holds the match; each arm's body is a region after it.
        f.regions.push(Region {
            locals: Range::default(),
            stmts: Range::default(),
        });
        let mut arms: Vec<Arm> = Vec::new();
        for &member in program.types.union_members(from) {
            let data = self.data_of[member.index()]
                .ok_or_else(|| bug("an error union member has no data type", String::new()))?;
            let count = self.m.datas[data.ix()].ctors.len;
            let from_base = program
                .types
                .union_offset(from, member)
                .ok_or_else(|| bug("an error union member is not in its union", String::new()))?;
            let to_base = program
                .types
                .union_offset(to, member)
                .ok_or_else(|| bug("an error union member is not in its union", String::new()))?;
            for j in 0..count {
                let from_ctor = CtorId(self.m.datas[from_data.ix()].ctors.start + from_base + j);
                let to_ctor = CtorId(self.m.datas[to_data.ix()].ctors.start + to_base + j);
                let region = RegionId(f.regions.len() as u32);
                f.regions.push(Region {
                    locals: Range::default(),
                    stmts: Range::default(),
                });
                let fields = self.m.fields_of(from_ctor).len() as u32;
                let binders_start = f.lists.len() as u32;
                let mut binder_ops = Vec::with_capacity(fields as usize);
                for k in 0..fields {
                    let ty = self
                        .m
                        .field_ty(from_ty, from_ctor, k as usize)
                        .ok_or_else(|| {
                            bug("a widened constructor's field has no type", String::new())
                        })?;
                    let local = LocalId(f.locals.len() as u32);
                    let field_name = self.m.sym(&format!("f{k}"));
                    f.locals.push(Local {
                        name: field_name,
                        ty,
                        kind: LocalKind::Binder,
                        region,
                        roots: Roots::None,
                    });
                    f.lists.push(local);
                    binder_ops.push(Operand::Move(whole(local)));
                }
                let binders = Range {
                    start: binders_start,
                    len: fields,
                };
                let args = Range {
                    start: f.operands.len() as u32,
                    len: fields,
                };
                f.operands.extend(binder_ops);
                let stmts_start = f.stmts.len() as u32;
                f.stmts.push(Stmt::Assign {
                    dst: whole(LocalId(0)),
                    rv: Rvalue::Construct(to_ctor, Range::default(), args),
                });
                f.spans.push(None);
                f.tail.push(false);
                f.regions[region.ix()] = Region {
                    locals: binders,
                    stmts: Range {
                        start: stmts_start,
                        len: 1,
                    },
                };
                arms.push(Arm {
                    key: ArmKey::Ctor(from_ctor),
                    binders,
                    body: region,
                });
            }
        }
        let arms_start = f.arms.len() as u32;
        let arm_count = arms.len() as u32;
        f.arms.extend(arms);
        let stmts_start = f.stmts.len() as u32;
        f.stmts.push(Stmt::Match {
            scrut: whole(x),
            mode: MatchMode::Move,
            arms: Range {
                start: arms_start,
                len: arm_count,
            },
        });
        f.spans.push(None);
        f.tail.push(false);
        let lists_start = f.lists.len() as u32;
        f.lists.push(x);
        f.regions[0] = Region {
            locals: Range {
                start: lists_start,
                len: 1,
            },
            stmts: Range {
                start: stmts_start,
                len: 1,
            },
        };
        let fid = FnId(self.m.fns.len() as u32);
        self.m.fns.push(f);
        let global = self.push_global(name, GlobalDef::Fn(fid));
        self.wideners.insert((from, to), global);
        Ok(global)
    }
    /// The data type of an error union, which must have been declared.
    pub(super) fn union_data(&self, index: u32) -> Result<DataId, LowerError> {
        self.union_of
            .get(index as usize)
            .copied()
            .flatten()
            .ok_or_else(|| bug("an error union has no data type", String::new()))
    }

    /// Declares each error union as a data type whose constructors are its members' constructors, in
    /// the order the core numbers them, with the members' fields. A union is owned when a member is,
    /// and it is its own recursive group: its members are reached through its constructors' fields.
    pub(super) fn declare_unions(&mut self, program: &Program) -> Result<(), LowerError> {
        for index in 0..program.types.union_count() as u32 {
            let members: Vec<DefId> = program.types.union_members(index).to_vec();
            let id = DataId(self.m.datas.len() as u32);
            let mut text = format!("union_{index}");
            for member in &members {
                text.push('_');
                text.push_str(&program.defs[member.index()].name);
            }
            let name = self.m.sym(&text);
            // The union's capability is decided once, by core, over its members.
            let owned = program
                .types
                .lookup(&CoreTy::Union(index))
                .is_some_and(|ty| iona_core::cap_in(&program.cap_ty, ty).is_owned());
            let start = self.m.ctors.len() as u32;
            for member in members {
                let member_data = self.data_of[member.index()].ok_or_else(|| {
                    bug(
                        "an error union has a member with no data type",
                        String::new(),
                    )
                })?;
                for c in self.m.ctors_of(member_data).to_vec() {
                    let tag = self.m.ctors.len() as u32 - start;
                    self.m.ctors.push(Ctor {
                        name: c.name,
                        data: id,
                        tag,
                        fields: c.fields,
                    });
                }
            }
            self.m.datas.push(Data {
                name,
                owned,
                strict: false,
                group: id,
                tag: false,
                ctors: Range {
                    start,
                    len: self.m.ctors.len() as u32 - start,
                },
                lang: None,
                args: Vec::new(),
                param_names: Vec::new(),
            });
            self.m.seal_data(id);
            self.union_of[index as usize] = Some(id);
        }
        Ok(())
    }
}
