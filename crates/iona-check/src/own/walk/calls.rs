//! calls

use super::*;

impl<'a, 'e> Walker<'a, 'e> {
    /// The contract of a call to a definition, borrowed without cloning.
    fn callee_contract(&self, def: usize) -> &'e Contract {
        &self.contracts[def]
    }

    /// Records what a call says about the size of its arguments, for Terminate. A call within the
    /// component gets the matrix of its arguments against the caller's parameters, and a trait
    /// method call is noted once, so Terminate can route it through the method's vertex. The call
    /// then writes the places its callee may write, which the calls after it see.
    pub(super) fn record_call(&mut self, i: usize) {
        let body = self.body;
        let callee = body.payload[i] as usize;
        let args = body.children(i);
        if self.report {
            self.record_matrices(i, callee, &args);
        }
        let passes_edit = args
            .iter()
            .any(|&a| matches!(self.env.deref(body.ty[a]), Some((RefMode::Mut, _))));
        if !passes_edit {
            return;
        }
        match &self.env.program.defs[callee].kind {
            DefKind::Fn { body: Some(_), .. } => {
                let contract = self.callee_contract(callee);
                for (param, steps) in &contract.writes {
                    // A write of an `Int` changes no part of a data value, so it breaks no relation.
                    let int = !steps.is_empty()
                        && args
                            .get(*param as usize)
                            .and_then(|&a| self.env.path_ty(body.ty[a], steps))
                            .is_some_and(|ty| matches!(self.env.ty(ty), Ty::Int));
                    if int {
                        continue;
                    }
                    let origin = args
                        .get(*param as usize)
                        .and_then(|&a| self.size_node[a].clone())
                        .map(|o| {
                            steps.iter().fold(o, |o, step| match *step {
                                VStep::Field { field, .. } => o.part(field),
                                VStep::SplitL(_) | VStep::SplitR(_) => o,
                            })
                        });
                    self.write_at(origin);
                }
            }
            // An intrinsic's writes are not described per place, so they may write anywhere.
            _ => self.write_at(None),
        }
    }

    /// Records a write to the place with the given origin. A place with no origin may be any place.
    pub(super) fn write_at(&mut self, origin: Option<SizeOrigin>) {
        match origin {
            Some(origin) => self.writes.insert(origin.param, &origin.path),
            None => self.unknown_write = true,
        }
    }

    /// Whether a value with this origin may have changed since its parameter was entered.
    fn invalidated(&self, origin: &SizeOrigin) -> bool {
        self.unknown_write || self.writes.overlaps(origin.param, &origin.path)
    }

    /// Records the matrices of a call: the call's own, when the callee is in the component, and a
    /// note of a trait method call, whose implementations Terminate reaches through the method.
    fn record_matrices(&mut self, node: usize, raw_callee: usize, args: &[usize]) {
        let is_param_evid = matches!(
            self.body.evidence(node).first(),
            Some(iona_core::Evidence::Param(_))
        );
        let callee = crate::own::resolved_callee(self.env.program, self.body, node, raw_callee);
        if !is_param_evid && callee == raw_callee && !self.env.implementations(callee).is_empty() {
            self.method_calls.push(callee);
        }
        if self.scc[callee] {
            let matrix = self.call_matrix(callee, args);
            self.calls.push((callee, matrix));
        } else if self.env.program.defs[callee].partial {
            self.calls.push((callee, Matrix::Unknown));
        }
    }

    /// The matrix of a call to a function of the component: each argument against each parameter
    /// of the caller, strict where the argument is a part of that parameter. An argument whose
    /// origin a write has changed relates to nothing.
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
            let Some(origin) = self.size_node[arg].as_ref() else {
                continue;
            };
            if origin.param < cols && !self.invalidated(origin) {
                let rel = if origin.strict() { LT } else { LE };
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
        let (ret, contract) = match &def.kind {
            DefKind::Fn { ret, .. } => (
                *ret,
                std::borrow::Cow::Borrowed(self.callee_contract(def_index)),
            ),
            DefKind::Intrinsic {
                prim, params, ret, ..
            } => {
                // The element is the one the buffer argument has here, not the declaration's type
                // parameter, so the references a read gives name the element of this call.
                let elem = arg_tops
                    .first()
                    .and_then(|&t| self.env.buffer_element(body.ty[t]));
                // Copying a slice copies its elements' words, which is only a copy of plain values.
                if *prim == Some(Primitive::SliceCopy)
                    && elem
                        .is_some_and(|e| !iona_core::cap_in(&self.env.program.cap_ty, e).is_plain())
                {
                    self.error(diag::not_copyable("the elements of this slice", call_span));
                    self.vals.push(Val::Error);
                    return;
                }
                let contract = intrinsic_contract(self.env, *prim, params, elem);
                (*ret, std::borrow::Cow::Owned(contract))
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
                paths,
                span: borrow,
                local,
                ..
            } = arg
            else {
                continue;
            };
            if let Some(cause) = paths
                .iter()
                .find_map(|rp| self.store.dead(&rp.path, rp.time))
            {
                let shown =
                    local.map_or_else(|| "the argument".to_string(), |id| self.shown_local(id));
                self.error(diag::use_after_kill(&shown, spans[j], cause, *borrow));
                if let Some(id) = local {
                    self.store.set_local(*id, Entry::Dead(None));
                }
                self.vals.push(Val::Error);
                return;
            }
        }
        // The writes the callee makes, then the references it returns.
        let now = self.store.tick();
        for (p, steps) in contract.writes.iter() {
            if let Some(Val::Ref { paths, .. }) = args.get(*p as usize) {
                let targets = self.store.extend_all(paths, steps, now);
                self.write_targets(&targets, call_span, now);
            }
        }
        let ret_now = self.store.tick();
        let mode = match ret {
            Some(t) => match self.env.ty(t) {
                Ty::Ref(mode, _) => Some(mode),
                _ if self.env.holds_reference(t) => Some(self.env.sum_mode(t)),
                _ => None,
            },
            None => None,
        };
        match mode {
            Some(mode) => {
                let mut paths = Vec::new();
                for (p, steps) in contract.returns.iter() {
                    if let Some(Val::Ref { paths: from, .. }) = args.get(*p as usize) {
                        paths.extend(self.store.extend_all(from, steps, ret_now));
                    }
                }
                self.vals.push(Val::Ref {
                    mode,
                    paths: dedup_paths(paths),
                    span: call_span,
                    local: None,
                });
            }
            _ => self.vals.push(Val::Value),
        }
    }
}

/// The contract of an intrinsic: it writes through each edit parameter at its root, and its
/// result, when it is a reference, refers to every reference parameter. Buffer element references
/// are reached through [`CONTENTS`] then [`ELEMENT`], so a write of the buffer kills them while
/// an element write does not kill the buffer.
pub(super) fn intrinsic_contract(
    env: &Env<'_>,
    prim: Option<Primitive>,
    params: &[Named],
    elem: Option<TypeId>,
) -> Contract {
    let mut contract = Contract::default();
    let element = elem.map(|_| VStep::Field {
        ctor: ELEMENT,
        field: 0,
    });
    for (i, param) in params.iter().enumerate() {
        let Some(ty) = param.ty else { continue };
        let Some((mode, _buffer)) = env.deref(ty) else {
            continue;
        };
        let i = i as u32;
        // Only a change of the buffer's shape writes it: a pop or a grow. A push adds an element past
        // the fill mark, a borrow is a read, and an element write is written at the element below.
        let shape = !matches!(
            prim,
            Some(
                Primitive::BufPush
                    | Primitive::BufAt
                    | Primitive::BufAtEdit
                    | Primitive::BufSlice
                    | Primitive::BufSliceEdit
                    | Primitive::SliceLen
                    | Primitive::SliceAt
                    | Primitive::SliceAtEdit
                    | Primitive::SliceSwap
                    | Primitive::SliceCopy
                    | Primitive::SliceSplitMut
            )
        );
        if mode == RefMode::Mut && shape {
            contract.writes.push((i, Vec::new()));
        }
        let contents = VStep::Field {
            ctor: CONTENTS,
            field: 0,
        };
        let steps: Option<Vec<VStep>> = match (prim, i) {
            (Some(Primitive::BufAt | Primitive::BufAtEdit), 0) => {
                element.map(|e| vec![contents, e])
            }
            (Some(Primitive::SliceAt | Primitive::SliceAtEdit), 0) => element.map(|e| vec![e]),
            _ => None,
        };
        contract.returns.push((i, steps.unwrap_or_default()));
        match (prim, i) {
            (Some(Primitive::SliceSwap), 0) | (Some(Primitive::SliceCopy), 1) => {
                if let Some(e) = element {
                    contract.writes.push((i, vec![e]));
                }
            }
            _ => {}
        }
    }
    contract
}
