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
            let from_data = self.union_data(from)?;
            if let Some(base) = self.contiguous_union_offset(from, index) {
                Rvalue::Widen(Widening {
                    src: val.op,
                    from: from_data,
                    to,
                    base,
                    remap: Range::default(),
                })
            } else {
                let remap = self.union_tag_remap(from, index)?;
                Rvalue::Widen(Widening {
                    src: val.op,
                    from: from_data,
                    to,
                    base: 0,
                    remap,
                })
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
                remap: Range::default(),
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
    /// in error union `to`, allowing an inline [`Rvalue::Widen`] without a tag remap table.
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

    /// Builds a sorted run of `(from_base, count, to_base)` tag-remap entries in `self.m.tag_remaps`
    /// for a non-contiguous union-to-union widening, eliminating any helper function.
    fn union_tag_remap(&mut self, from: u32, to: u32) -> Result<Range, LowerError> {
        let program = self.program;
        let mut runs: Vec<(u32, u32, u32)> = Vec::new();
        for &member in program.types.union_members(from) {
            let data = self.data_of[member.index()]
                .ok_or_else(|| bug("an error union member has no data type", String::new()))?;
            let count = self.m.datas[data.ix()].ctors.len;
            if count == 0 {
                continue;
            }
            let from_base = program
                .types
                .union_offset(from, member)
                .ok_or_else(|| bug("an error union member is not in its union", String::new()))?;
            let to_base = program
                .types
                .union_offset(to, member)
                .ok_or_else(|| bug("an error union member is not in its union", String::new()))?;
            runs.push((from_base, count, to_base));
        }
        runs.sort_unstable_by_key(|&(from_base, _, _)| from_base);
        let start = self.m.tag_remaps.len() as u32;
        let len = runs.len() as u32;
        self.m.tag_remaps.extend(runs);
        Ok(Range { start, len })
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
