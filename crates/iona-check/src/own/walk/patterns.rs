//! patterns

use super::*;

impl<'a, 'e> Walker<'a, 'e> {
    /// Binds the pattern whose top node is `top` to `value`.
    pub(super) fn bind(&mut self, top: usize, value: Val) {
        let value = self.derive_val(&value, None);
        let mut work = vec![(top, value)];
        while let Some((n, v)) = work.pop() {
            match self.body.kind[n] {
                Kind::PVar => {
                    let local = self.body.payload[n];
                    let ty = self.body.ty[n];
                    self.local_ty[local as usize] = Some(ty);
                    if let (true, Val::Ref { origins, .. }) = (self.report, &v) {
                        let roots = self.roots_of(origins);
                        self.node_roots.push(NodeRoots {
                            node: n as u32,
                            roots,
                        });
                    }
                    let entry = match v {
                        Val::Value => Entry::Owned,
                        Val::Ref {
                            mode,
                            origins,
                            span,
                            ..
                        } => Entry::Ref {
                            mode,
                            origins,
                            span,
                        },
                        Val::Error => Entry::Dead(None),
                    };
                    self.store.bind_local(local, entry);
                }
                Kind::PCtor => {
                    let ctor = DefId::new(self.body.payload[n] as usize);
                    let index = self.env.ctor_index(ctor);
                    // The pattern's type is the scrutinee's, read through a reference the pattern
                    // matches by; the fields are those of the constructor at that type.
                    let scrutinee = match self.env.deref(self.body.ty[n]) {
                        Some((_, inner)) => inner,
                        None => self.body.ty[n],
                    };
                    for (field, child) in self.body.children(n).into_iter().enumerate() {
                        let ty = self
                            .env
                            .program
                            .field_type(scrutinee, ctor, field)
                            .expect("a checked constructor field has a declared type");
                        let step = Step {
                            ctor: index,
                            field: field as u32,
                            ty,
                        };
                        // In a sum holding references, a reference field is one of the references: it names
                        // the place they name, not a part of the sum, so it is not extended by the
                        // variant. A field that is not a reference is read from the sum, so the
                        // references it holds do not reach it.
                        let is_ref = matches!(self.env.ty(ty), iona_core::Ty::Ref(..));
                        let derived = if sums::holds_reference(&self.env.program.types, scrutinee) {
                            if is_ref {
                                self.derive_val(&v, None)
                            } else {
                                Val::Value
                            }
                        } else {
                            self.derive_val(&v, Some(step))
                        };
                        work.push((child, derived));
                    }
                }
                _ => {}
            }
        }
    }

    /// A value as a binder or part of one: a reference keeps its registrations, extended by
    /// `step` when there is one, and keeps their times.
    pub(super) fn derive_val(&mut self, value: &Val, step: Option<Step>) -> Val {
        match value {
            Val::Ref {
                mode,
                origins,
                span,
                ..
            } => {
                let steps: Vec<Step> = step.into_iter().collect();
                let env = self.env;
                let origins = self
                    .store
                    .extend_kept(origins, &steps, |p, s| env.step_ty(p, s));
                let origins = Rc::from(self.store.cap(origins));
                Val::Ref {
                    mode: *mode,
                    origins,
                    span: *span,
                    local: None,
                }
            }
            other => other.clone(),
        }
    }
}
