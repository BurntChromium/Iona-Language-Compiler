//! calls

use super::*;

impl<'a, 'e> Walker<'a, 'e> {
    /// The contract of a call to a definition: its own, and for a trait method, those of every
    /// implementation, since the call runs one of them.
    fn callee_contract(&self, def: usize) -> Contract {
        self.env
            .implementations(def)
            .iter()
            .fold(self.contracts[def].clone(), |acc, &imp| {
                acc.union(&self.contracts[imp])
            })
    }

    /// Records what a call says about the size of its arguments, for Terminate. A call within the
    /// component gets the matrix of its arguments against the caller's parameters. A trait method
    /// call also gets an unknown edge to each of its implementations in the component, which is
    /// what the call runs. A call that passes a reference for writing, to something whose writes
    /// are not known, makes the body's matrices relate nothing.
    pub(super) fn record_call(&mut self, i: usize) {
        let body = self.body;
        let callee = body.payload[i] as usize;
        let args = body.children(i);
        let passes_edit = args
            .iter()
            .any(|&a| matches!(self.env.deref(body.ty[a]), Some((RefMode::Edit, _))));
        if passes_edit {
            let writes_known = matches!(
                self.env.program.defs[callee].kind,
                DefKind::Fn {
                    body: Some(_),
                    ..
                }
            ) && self.callee_contract(callee).writes.is_empty();
            if !writes_known {
                self.mutated = true;
            }
        }
        if !self.report {
            return;
        }
        for &implementation in self.env.implementations(callee) {
            if self.scc[implementation] {
                self.calls.push((implementation, Matrix::Unknown));
            }
        }
        if self.scc[callee] {
            let matrix = self.call_matrix(callee, &args);
            self.calls.push((callee, matrix));
        }
    }

    /// The matrix of a call to a function of the component: each argument against each parameter
    /// of the caller, strict where the argument is a part of that parameter.
    fn call_matrix(&self, callee: usize, args: &[usize]) -> Matrix {
        let DefKind::Fn { params, .. } = &self.env.program.defs[callee].kind else {
            return Matrix::Unknown;
        };
        if params.len() != args.len() {
            return Matrix::Unknown;
        }
        let cols = self.body.param_count;
        let mut matrix = Matrix::unrelated(args.len() as u32, cols);
        for (row, &arg) in args.iter().enumerate() {
            if let Some(origin) = self.size_node[arg].filter(|o| o.param < cols) {
                let rel = if origin.strict { LT } else { LE };
                matrix.relate(row as u32, origin.param, rel);
            }
        }
        matrix
    }

    pub(super) fn call(&mut self, i: usize) {
        let body = self.body;
        let def_index = body.payload[i] as usize;
        let arg_tops = self.body.children(i);
        let args = self.pop_n(arg_tops.len());
        let spans: Vec<Span> = arg_tops.iter().map(|&t| body.origin[t]).collect();
        let call_span = body.origin[i];
        let def = &self.env.program.defs[def_index];
        let (name, ret, disjoint, contract) = match &def.kind {
            DefKind::Fn { ret, disjoint, .. } => (
                def.name.clone(),
                *ret,
                disjoint.clone(),
                self.callee_contract(def_index),
            ),
            DefKind::Intrinsic {
                prim, params, ret, ..
            } => {
                // The element is the one the buffer argument has here, not the declaration's type
                // parameter, so the references a read gives name the element of this call.
                let elem = arg_tops
                    .first()
                    .and_then(|&t| buffer_elem(self.env, body.ty[t]));
                let contract = intrinsic_contract(self.env, *prim, params, elem);
                let none: Rc<[iona_core::Disjoint]> = Rc::from(Vec::new());
                (def.name.clone(), *ret, none, contract)
            }
            _ => {
                self.vals.push(Val::Error);
                return;
            }
        };
        if args.iter().any(|a| matches!(a, Val::Error)) {
            self.vals.push(Val::Error);
            return;
        }
        // Every reference argument must be live once all the arguments are evaluated.
        for (j, arg) in args.iter().enumerate() {
            let Val::Ref {
                origins,
                span: borrow,
                local,
                ..
            } = arg
            else {
                continue;
            };
            let dead = origins
                .iter()
                .find_map(|&o| self.store.dead(o).map(|c| (o, c)));
            if let Some((origin, cause)) = dead {
                let shown =
                    local.map_or_else(|| "the argument".to_string(), |id| self.shown_local(id));
                self.error(diag::use_after_kill(
                    &shown,
                    spans[j],
                    cause,
                    *borrow,
                    origin.summary,
                ));
                if let Some(id) = local {
                    self.store.set_local(*id, Entry::Dead(None));
                }
                self.vals.push(Val::Error);
                return;
            }
        }
        // Arguments the callee requires to be disjoint must not overlap.
        for d in disjoint.iter() {
            let (a, b) = (d.first as usize, d.second as usize);
            if let (
                Some(Val::Ref {
                    origins: oa,
                    span: sa,
                    ..
                }),
                Some(Val::Ref { origins: ob, .. }),
            ) = (args.get(a), args.get(b))
            {
                let overlapping = oa
                    .iter()
                    .any(|&x| ob.iter().any(|&y| self.store.overlap(x, y)));
                if overlapping {
                    let callee = name.clone();
                    self.error(diag::not_disjoint(&callee, *sa, spans[b]));
                    self.vals.push(Val::Error);
                    return;
                }
            }
        }
        // The writes the callee makes, then the references it returns.
        let now = self.store.tick();
        for (p, steps) in contract.writes.iter() {
            if let Some(Val::Ref { origins, .. }) = args.get(*p as usize) {
                let env = self.env;
                let targets = self
                    .store
                    .extend_all(origins, steps, now, |p, s| env.step_ty(p, s));
                self.write_targets(&targets, call_span, now);
            }
        }
        let ret_now = self.store.tick();
        // A call that returns a reference, or a sum that holds references, gives the references its
        // parameters' arguments refer to, which the contract records.
        let mode = match ret {
            Some(t) => match self.env.ty(t) {
                Ty::Ref(mode, _) => Some(mode),
                _ if sums::holds_reference(&self.env.program.types, t) => {
                    Some(sums::sum_mode(&self.env.program.types, t))
                }
                _ => None,
            },
            None => None,
        };
        match mode {
            Some(mode) => {
                let mut origins = Vec::new();
                for (p, steps, summary) in contract.returns.iter() {
                    if let Some(Val::Ref { origins: from, .. }) = args.get(*p as usize) {
                        let env = self.env;
                        let extended = self
                            .store
                            .extend_all(from, steps, ret_now, |p, s| env.step_ty(p, s));
                        for mut o in extended {
                            if *summary {
                                o.summary = true;
                            }
                            origins.push(o);
                        }
                    }
                }
                // A reference with no origins refers to nothing. That is the value of a callee
                // whose contract is still empty, as in a recursive component's first iteration:
                // the component's contracts grow from there, so this is not an error.
                self.vals.push(Val::Ref {
                    mode,
                    origins: Rc::from(self.store.cap(origins)),
                    span: call_span,
                    local: None,
                });
            }
            _ => self.vals.push(Val::Value),
        }
    }
}

/// The contract of an intrinsic: it writes through each edit parameter at its root, and its
/// result, when it is a reference, refers to every reference parameter.
/// The element type of a buffer, or of a reference to one, when the type is one.
fn buffer_elem(env: &Env<'_>, ty: TypeId) -> Option<TypeId> {
    let inner = env.deref(ty).map_or(ty, |(_, inner)| inner);
    match env.ty(inner) {
        Ty::Apply(_, elem) => Some(elem),
        _ => None,
    }
}

pub(super) fn intrinsic_contract(
    env: &Env<'_>,
    prim: Option<Primitive>,
    params: &[Named],
    elem: Option<TypeId>,
) -> Contract {
    let mut contract = Contract::default();
    for (i, param) in params.iter().enumerate() {
        let Some(ty) = param.ty else { continue };
        if let Some((mode, _)) = env.deref(ty) {
            // Only a change of the buffer's shape writes it: a pop or a grow. A push adds an element
            // past the fill mark, and an edit reference to an element is a borrow of it.
            let shape = !matches!(
                prim,
                Some(Primitive::BufPush | Primitive::BufAt | Primitive::BufAtEdit)
            );
            if mode == RefMode::Edit && shape {
                contract.writes.push((i as u32, Vec::new()));
            }
            // A reference to a buffer's element refers into the buffer, one step below it.
            let element = match prim {
                Some(Primitive::BufAt | Primitive::BufAtEdit) if i == 0 => elem,
                _ => None,
            };
            match element {
                Some(ty) => contract.returns.push((
                    i as u32,
                    vec![Step {
                        ctor: ELEMENT,
                        field: 0,
                        ty,
                    }],
                    false,
                )),
                None => contract.returns.push((i as u32, Vec::new(), false)),
            }
        }
    }
    contract
}
