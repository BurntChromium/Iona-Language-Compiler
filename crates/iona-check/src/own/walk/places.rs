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

    /// The `VStep`s of a chain's fields. Records have one constructor, which is constructor 0.
    pub(super) fn chain_steps(&self, chain: &Chain) -> Vec<VStep> {
        chain
            .fields
            .iter()
            .map(|&(field, _, _)| VStep::Field { ctor: 0, field })
            .collect()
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
                    diag::use_after_kill(&name, chain.span, cause, cause.span)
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
                paths,
                span,
            }) => self.ref_use(&chain, mode, result, borrow_mode, &paths, span),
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
                let cause = Cause {
                    time,
                    span: chain.span,
                    kind: CauseKind::Moved,
                };
                self.store.record_kill(&VPath::root(chain.root), cause);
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
            UseMode::View | UseMode::Mut => {
                let now = self.store.tick();
                let root = RefPath {
                    path: VPath::root(chain.root),
                    time: now,
                };
                let steps = self.chain_steps(chain);
                let paths = self.derive(&[root], &steps, now);
                let mode = if mode == UseMode::View {
                    RefMode::View
                } else {
                    RefMode::Mut
                };
                let _ = self.store.has_borrow_conflict(chain.root, &steps, mode);
                self.vals.push(Val::Ref {
                    mode,
                    paths,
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
        paths: &[RefPath],
        borrow: Span,
    ) {
        let name = self.path_text(chain);
        if let Some(cause) = paths
            .iter()
            .find_map(|rp| self.store.dead(&rp.path, rp.time))
        {
            self.error(diag::use_after_kill(&name, chain.span, cause, borrow));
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
                    paths: Rc::from(paths),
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
                self.vals.push(Val::Value);
            }
            UseMode::View | UseMode::Mut => {
                if mode == UseMode::Mut && borrow_mode == RefMode::View {
                    let view = self.shown_local(chain.root);
                    self.error(diag::edit_through_view(&name, &view, chain.span, borrow));
                    self.store.set_local(chain.root, Entry::Dead(None));
                    self.vals.push(Val::Error);
                    return;
                }
                let now = self.store.tick();
                let steps = self.chain_steps(chain);
                let derived = self.derive(paths, &steps, now);
                let new_mode = if mode == UseMode::View {
                    RefMode::View
                } else {
                    RefMode::Mut
                };
                self.vals.push(Val::Ref {
                    mode: new_mode,
                    paths: derived,
                    span: chain.span,
                    local: None,
                });
            }
        }
    }

    /// The parameter index of an abstract root, if `root` is an abstract parameter root.
    pub(super) fn abstract_param_of(&self, root: u32) -> Option<u32> {
        self.store
            .is_abstract(root)
            .then(|| root - self.body.local_count)
    }

    /// The paths reached by `steps` from `paths`, at `now`.
    pub(super) fn derive(&self, paths: &[RefPath], steps: &[VStep], now: u32) -> Rc<[RefPath]> {
        dedup_paths(self.store.extend_all(paths, steps, now))
    }

    /// Applies a write to each target, and records it in the contract when the target is under
    /// a parameter.
    pub(super) fn write_targets(&mut self, targets: &[RefPath], span: Span, now: u32) {
        let cause = Cause {
            time: now,
            span,
            kind: CauseKind::Written,
        };
        for target in targets {
            let root = target.path.root;
            if self.store.is_abstract(root) {
                let param = root - self.body.local_count;
                self.contract.record_write(param, target.path.steps.clone());
            } else {
                let _ = self
                    .store
                    .has_borrow_conflict(root, &target.path.steps, RefMode::Mut);
            }
            self.store.record_kill(&target.path, cause);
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
                let root = RefPath {
                    path: VPath::root(chain.root),
                    time: now,
                };
                let targets = self.derive(&[root], &steps, now);
                self.write_targets(&targets, chain.span, now);
            }
            Some(Entry::Ref {
                mode,
                paths,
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
                } else if let Some(cause) = paths
                    .iter()
                    .find_map(|rp| self.store.dead(&rp.path, rp.time))
                {
                    self.error(diag::use_after_kill(&name, chain.span, cause, borrow));
                    self.store.set_local(chain.root, Entry::Dead(None));
                } else {
                    let targets = self.derive(&paths, &steps, now);
                    self.write_targets(&targets, chain.span, now);
                }
            }
        }
        self.vals.push(Val::Value);
    }
}
