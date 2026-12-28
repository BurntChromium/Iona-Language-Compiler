//! scopes

use super::*;

impl<'a, 'e> Walker<'a, 'e> {
    /// The end of a `let`: its value is the body's result, which stays on the stack.
    pub(super) fn scope_end(&mut self, i: usize) {
        let body_top = i - 1;
        let offset = self.body.payload[i];
        let mut result = self.pop();
        self.check_escape(&mut result, body_top, offset_bound(self.body, offset));
        self.end_locals(i, offset_bound(self.body, offset), body_top);
        self.vals.push(result);
    }

    /// Ends the locals a scope bound. Owned ones are dropped, which kills the references into
    /// them; references simply end. Each local still holding a value is recorded as dropped at
    /// this scope, which is the residue lowering reads.
    // Escape checking makes this kill unobservable: no reference outlives its local's scope.
    // It is kept because the Lean rule has it.
    pub(super) fn end_locals(&mut self, scope: usize, bound: Vec<u32>, body_top: usize) {
        for id in bound {
            let Some(ty) = self.local_ty[id as usize] else {
                continue;
            };
            if self.report
                && matches!(
                    self.store.locals[id as usize],
                    Some(Entry::Owned | Entry::Ref { .. })
                )
            {
                self.scope_drops.push(ScopeDrop {
                    scope: scope as u32,
                    local: id,
                });
            }
            if self.env.deref(ty).is_none() {
                let time = self.store.tick();
                let node = self.root_origin(id, time).node;
                let span = self.body.origin[body_top];
                self.store.apply(Event::Consume {
                    node,
                    time,
                    span,
                    kind: CauseKind::Dropped,
                });
            }
            // The local is no longer bound. Recorded as a change, so an enclosing match's join
            // sees it leave the scope in the arm that bound it and does not drop it after.
            self.store.end_local(id);
        }
    }

    /// A result that refers to a local the scope binds has nothing to refer to once the scope
    /// ends. The result is replaced by an error so the same mistake is not reported again.
    pub(super) fn check_escape(&mut self, result: &mut Val, body_top: usize, bound: Vec<u32>) {
        let Val::Ref {
            origins,
            span: borrow,
            ..
        } = result.clone()
        else {
            return;
        };
        let owned: std::collections::HashSet<u32> = bound
            .into_iter()
            .filter(|id| self.local_ty[*id as usize].is_some_and(|ty| self.env.deref(ty).is_none()))
            .collect();
        let hit = origins
            .iter()
            .find(|o| o.node == ANY || owned.contains(&self.store.root_of(o.node)));
        if let Some(origin) = hit {
            let name = if origin.node == ANY {
                "a value".to_string()
            } else {
                let root = self.store.root_of(origin.node);
                self.shown_local(root)
            };
            let span = self.body.origin[body_top];
            self.error(diag::reference_escapes(&name, span, borrow));
            *result = Val::Error;
        }
    }

    /// The function's result: a reference must refer to a reference parameter, and must still
    /// be live. Its places become the contract's returns.
    pub(super) fn check_return(&mut self, result: Val) {
        let Val::Ref {
            origins,
            span: borrow,
            ..
        } = result
        else {
            return;
        };
        let root_span = self.body.origin[self.body.len().saturating_sub(1)];
        for origin in origins.iter() {
            if let Some(cause) = self.store.dead(*origin) {
                self.error(diag::use_after_kill(
                    "the result",
                    root_span,
                    cause,
                    borrow,
                    origin.summary,
                ));
                return;
            }
        }
        for origin in origins.iter() {
            if origin.node == ANY {
                self.error(diag::reference_escapes("a value", root_span, borrow));
                return;
            }
            // A slice is a header in the frame that took it, so a function cannot return one, even
            // of its own reference parameter: no slice is returned from an accessor.
            if self
                .store
                .steps_of(origin.node)
                .last()
                .is_some_and(|s| s.ctor == CONTENTS)
            {
                self.error(diag::reference_escapes("a slice", root_span, borrow));
                return;
            }
            match self.abstract_param_of(origin.node) {
                Some(param) => {
                    let steps = self.store.steps_of(origin.node);
                    self.contract.returns.push((param, steps, origin.summary));
                }
                None => {
                    let root = self.store.root_of(origin.node);
                    let name = self.shown_local(root);
                    self.error(diag::reference_escapes(&name, root_span, borrow));
                    return;
                }
            }
        }
        self.contract.writes.sort();
        self.contract.writes.dedup();
        self.contract.returns.sort();
        self.contract.returns.dedup();
        let ctx: Vec<Option<super::super::v2::VEntry>> = self
            .store
            .locals
            .iter()
            .enumerate()
            .map(|(i, e)| {
                if i < self.body.param_count as usize {
                    return None;
                }
                let ty = self.local_ty.get(i).copied().flatten()?;
                let cap = self.env.program.cap_of(ty);
                self.store.to_ventry(e.as_ref(), cap)
            })
            .collect();
        match super::super::v2::check_vdone(u32::MAX, &ctx) {
            Ok(()) => {}
            Err(super::super::v2::V2Error::BorrowEscape { local }) => {
                if !self
                    .diags
                    .iter()
                    .any(|d| d.code == iona_base::Code::ReferenceEscapes)
                {
                    let name = self.shown_local(local);
                    self.error(diag::reference_escapes(&name, root_span, root_span));
                }
            }
            Err(super::super::v2::V2Error::StrictLeak { local }) => {
                let name = self.shown_local(local);
                self.error(diag::strict_leak(&name, root_span));
            }
            Err(_) => {}
        }
    }
}

pub(super) fn offset_bound(body: &Body, offset: u32) -> Vec<u32> {
    body.list(offset).to_vec()
}

pub(super) fn body_top_bound(body: &Body, arm: usize) -> Vec<u32> {
    offset_bound(body, body.payload[arm])
}
