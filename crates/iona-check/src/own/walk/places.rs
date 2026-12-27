//! places

use super::*;

impl<'a, 'e> Walker<'a, 'e> {
    pub(super) fn chain(&self, top: usize) -> Chain {
        let body = self.body;
        let start = top + 1 - body.size[top] as usize;
        let fields = (start + 1..=top)
            .map(|j| (body.payload[j], body.ty[j], body.origin[j]))
            .collect();
        let origin = body.origin[start];
        let span = Span {
            file: origin.file,
            start: origin.start,
            end: body.origin[top].end,
        };
        Chain {
            root: body.payload[start],
            fields,
            span,
        }
    }

    /// The steps of a chain's fields, each with the field's declared type. A node's recorded
    /// type is the occurrence's result, which for a reference is a reference, so the declared
    /// type is the one an alias check can compare against. Records have one constructor, which
    /// is constructor 0.
    pub(super) fn chain_steps(&self, chain: &Chain) -> Vec<Step> {
        let mut parent = self.local_ty[chain.root as usize].map(|ty| match self.env.deref(ty) {
            Some((_, inner)) => inner,
            None => ty,
        });
        let mut out = Vec::with_capacity(chain.fields.len());
        for &(field, _, _) in &chain.fields {
            let ty = parent
                .and_then(|p| self.env.record_field(p, field))
                .expect("a checked field has a declared type");
            out.push(Step { ctor: 0, field, ty });
            parent = Some(ty);
        }
        out
    }

    /// The name of the type parameter a local's type is, when it is one (or a reference to one).
    pub(super) fn param_of(&self, root: u32) -> Option<&'a str> {
        let ty = self.local_ty[root as usize]?;
        let ty = match self.env.deref(ty) {
            Some((_, inner)) => inner,
            None => ty,
        };
        self.env.param_name(ty)
    }

    /// The path of a chain as the source writes it, such as `p.left.x`.
    pub(super) fn path_text(&self, chain: &Chain) -> String {
        let root = self.local_name(chain.root);
        let mut parent = self.local_ty[chain.root as usize];
        if let Some((_, inner)) = parent.and_then(|ty| self.env.deref(ty)) {
            parent = Some(inner);
        }
        let mut fields = String::new();
        for &(field, ty, _) in &chain.fields {
            let name = parent
                .and_then(|p| self.env.data_of(p))
                .and_then(|data| self.env.ctors(data).first().copied())
                .and_then(|ctor| self.env.ctor_fields(ctor).get(field as usize))
                .map_or_else(|| field.to_string(), |named| named.name.clone());
            fields.push('.');
            fields.push_str(&name);
            parent = Some(ty);
        }
        if !self.body.is_temporary(chain.root as usize) {
            return diag::local_subject(&format!("{root}{fields}"), false);
        }
        match fields.strip_prefix('.') {
            None => diag::local_subject("", true),
            Some(path) => format!("the field `{path}` of a temporary value"),
        }
    }

    /// Where a path's value is, when it is read from a local: the root's own node and the place.
    pub(super) fn root_origin(&mut self, root: u32, time: u32) -> Origin {
        let ty = self.local_ty[root as usize].expect("a bound local has a type");
        let node = self.store.root_node(root, ty);
        Origin {
            node,
            time,
            summary: false,
        }
    }

    pub(super) fn occurrence(&mut self, top: usize) {
        let chain = self.chain(top);
        let mode = self.body.mode[top].expect("an occurrence has a mode");
        let result = self.body.ty[top];
        match self.store.locals[chain.root as usize].clone() {
            None | Some(Entry::Dead(None)) => self.vals.push(Val::Error),
            Some(Entry::Dead(Some(cause))) => {
                let name = self.path_text(&chain);
                let local = self.shown_local(chain.root);
                let diagnostic = if cause.kind == CauseKind::Moved {
                    let reason = self.move_reason_text(cause.time);
                    let param = self.param_of(chain.root);
                    diag::use_after_move(&name, &local, chain.span, cause, reason, param)
                } else {
                    diag::use_after_kill(&name, chain.span, cause, cause.span, false)
                };
                self.error(diagnostic);
                self.store.set_local(chain.root, Entry::Dead(None));
                self.vals.push(Val::Error);
            }
            Some(Entry::Owned) => {
                let why = self.move_why(top);
                self.owned_use(&chain, mode, result, why)
            }
            Some(Entry::Ref {
                mode: borrow_mode,
                origins,
                span,
            }) => self.ref_use(&chain, mode, result, borrow_mode, &origins, span),
        }
    }

    pub(super) fn owned_use(
        &mut self,
        chain: &Chain,
        mode: UseMode,
        result: TypeId,
        why: Option<MoveWhy>,
    ) {
        let name = self.path_text(chain);
        match mode {
            UseMode::Move if !chain.fields.is_empty() => {
                self.error(diag::partial_move(&name, chain.span));
                self.store.set_local(chain.root, Entry::Dead(None));
                self.vals.push(Val::Error);
            }
            UseMode::Move => {
                let time = self.store.tick();
                self.note_move(time, why, result);
                let node = self.root_origin(chain.root, time).node;
                self.store.apply(Event::Consume {
                    node,
                    time,
                    span: chain.span,
                    kind: CauseKind::Moved,
                });
                let cause = Cause {
                    time,
                    span: chain.span,
                    kind: CauseKind::Moved,
                };
                self.store.set_local(chain.root, Entry::Dead(Some(cause)));
                self.vals.push(Val::Value);
            }
            UseMode::Copy => {
                if !self.env.copyable(result) {
                    let error = match self.env.param_name(result) {
                        Some(param) => diag::not_copyable_param(&name, param, chain.span),
                        None => diag::not_copyable(&name, chain.span),
                    };
                    self.error(error);
                }
                self.vals.push(Val::Value);
            }
            UseMode::View | UseMode::Edit => {
                let now = self.store.tick();
                let root = self.root_origin(chain.root, now);
                let steps = self.chain_steps(chain);
                let origins = self.derive(&[root], &steps, now);
                let mode = if mode == UseMode::View {
                    RefMode::View
                } else {
                    RefMode::Edit
                };
                self.vals.push(Val::Ref {
                    mode,
                    origins,
                    span: chain.span,
                    local: None,
                });
            }
        }
    }

    pub(super) fn ref_use(
        &mut self,
        chain: &Chain,
        mode: UseMode,
        result: TypeId,
        borrow_mode: RefMode,
        origins: &[Origin],
        borrow: Span,
    ) {
        let name = self.path_text(chain);
        if let Some((origin, cause)) = origins
            .iter()
            .find_map(|&o| self.store.dead(o).map(|c| (o, c)))
        {
            self.error(diag::use_after_kill(
                &name,
                chain.span,
                cause,
                borrow,
                origin.summary,
            ));
            self.store.set_local(chain.root, Entry::Dead(None));
            self.vals.push(Val::Error);
            return;
        }
        match mode {
            UseMode::Move if !chain.fields.is_empty() => {
                self.error(diag::move_out_of_reference(&name, chain.span, borrow));
                self.store.set_local(chain.root, Entry::Dead(None));
                self.vals.push(Val::Error);
            }
            UseMode::Move => {
                // Moving a reference moves the reference: its places stay as they were.
                let time = self.store.tick();
                self.store.set_local(
                    chain.root,
                    Entry::Dead(Some(Cause {
                        time,
                        span: chain.span,
                        kind: CauseKind::Moved,
                    })),
                );
                self.vals.push(Val::Ref {
                    mode: borrow_mode,
                    origins: Rc::from(origins),
                    span: borrow,
                    local: Some(chain.root),
                });
            }
            UseMode::Copy => {
                // Copying a reference reads its place.
                if !self.env.copyable(result) {
                    let error = match self.env.param_name(result) {
                        Some(param) => diag::not_copyable_param(&name, param, chain.span),
                        None => diag::not_copyable(&name, chain.span),
                    };
                    self.error(error);
                }
                let steps = self.chain_steps(chain);
                let reads: Vec<(u32, Vec<Step>)> = origins
                    .iter()
                    .filter(|o| o.node != ANY)
                    .filter_map(|o| self.abstract_param_of(o.node))
                    .map(|p| (p, steps.clone()))
                    .collect();
                self.contract.reads.extend(reads);
                self.vals.push(Val::Value);
            }
            UseMode::View | UseMode::Edit => {
                if mode == UseMode::Edit && borrow_mode == RefMode::View {
                    let view = self.shown_local(chain.root);
                    self.error(diag::edit_through_view(&name, &view, chain.span, borrow));
                    self.store.set_local(chain.root, Entry::Dead(None));
                    self.vals.push(Val::Error);
                    return;
                }
                let now = self.store.tick();
                let steps = self.chain_steps(chain);
                let derived = self.derive(origins, &steps, now);
                let new_mode = if mode == UseMode::View {
                    RefMode::View
                } else {
                    RefMode::Edit
                };
                self.vals.push(Val::Ref {
                    mode: new_mode,
                    origins: derived,
                    span: chain.span,
                    local: None,
                });
            }
        }
    }

    /// The parameter index of an abstract root, if `node` is under one.
    pub(super) fn abstract_param_of(&self, node: u32) -> Option<u32> {
        let root = self.store.root_of(node);
        self.store
            .is_abstract(root)
            .then(|| root - self.body.local_count)
    }

    /// The origins reached by `steps` from `origins`, at `now`. With no steps the origins are
    /// re-timed: a derived reference is created when it is derived.
    pub(super) fn derive(&mut self, origins: &[Origin], steps: &[Step], now: u32) -> Rc<[Origin]> {
        let env = self.env;
        let extended = self
            .store
            .extend_all(origins, steps, now, |p, s| env.step_ty(p, s));
        Rc::from(self.store.cap(extended))
    }

    /// Applies a write to each target, and records it in the contract when the target is under
    /// a parameter.
    pub(super) fn write_targets(&mut self, targets: &[Origin], span: Span, now: u32) {
        for &target in targets {
            let payloads = if target.node == ANY {
                None
            } else if self.store.is_abstract(self.store.root_of(target.node)) {
                let param = self.store.root_of(target.node) - self.body.local_count;
                let steps = self.store.steps_of(target.node);
                self.contract.writes.push((param, steps));
                Some(self.env.payloads(self.store.ty_of(target.node)))
            } else {
                None
            };
            self.store.apply(Event::Write {
                node: target.node,
                time: now,
                span,
                payloads,
            });
        }
    }

    pub(super) fn assign(&mut self, i: usize) {
        let value_top = i - 1;
        let target_top = value_top - self.body.size[value_top] as usize;
        let _value = self.pop();
        let chain = self.chain(target_top);
        let name = self.path_text(&chain);
        let now = self.store.tick();
        let steps = self.chain_steps(&chain);
        match self.store.locals[chain.root as usize].clone() {
            // `Dead(None)` is only set after a diagnostic has been reported for this local (the
            // error paths set it to stop cascades), so the program is already rejected here.
            None | Some(Entry::Dead(None)) => {}
            Some(Entry::Dead(Some(cause))) => {
                let local = self.shown_local(chain.root);
                let reason = self.move_reason_text(cause.time);
                let param = self.param_of(chain.root);
                self.error(diag::use_after_move(
                    &name, &local, chain.span, cause, reason, param,
                ));
                self.store.set_local(chain.root, Entry::Dead(None));
            }
            Some(Entry::Owned) => {
                if self.report {
                    self.assigns_full.push(i as u32);
                }
                let root = self.root_origin(chain.root, now);
                let targets = self.derive(&[root], &steps, now);
                self.write_targets(&targets, chain.span, now);
            }
            Some(Entry::Ref {
                mode,
                origins,
                span: borrow,
            }) => {
                if self.report {
                    // A place behind a reference is full: it is not moved out of.
                    self.assigns_full.push(i as u32);
                }
                if mode == RefMode::View {
                    let view = self.shown_local(chain.root);
                    self.error(diag::edit_through_view(&name, &view, chain.span, borrow));
                    self.store.set_local(chain.root, Entry::Dead(None));
                } else if let Some((_, cause)) = origins
                    .iter()
                    .find_map(|&o| self.store.dead(o).map(|c| (o, c)))
                {
                    self.error(diag::use_after_kill(
                        &name, chain.span, cause, borrow, false,
                    ));
                    self.store.set_local(chain.root, Entry::Dead(None));
                } else {
                    let targets = self.derive(&origins, &steps, now);
                    self.write_targets(&targets, chain.span, now);
                }
            }
        }
        self.vals.push(Val::Value);
    }
}
