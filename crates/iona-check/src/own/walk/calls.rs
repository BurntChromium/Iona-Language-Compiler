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
    /// component gets the matrix of its arguments against the caller's parameters, and a trait
    /// method call also gets an unknown edge to each of its implementations in the component. The
    /// call then writes the places its callee may write, which the calls after it see.
    pub(super) fn record_call(&mut self, i: usize) {
        let body = self.body;
        let callee = body.payload[i] as usize;
        let args = body.children(i);
        if self.report {
            self.record_matrices(callee, &args);
        }
        let passes_edit = args
            .iter()
            .any(|&a| matches!(self.env.deref(body.ty[a]), Some((RefMode::Edit, _))));
        if !passes_edit {
            return;
        }
        match &self.env.program.defs[callee].kind {
            DefKind::Fn { body: Some(_), .. } => {
                let contract = self.callee_contract(callee);
                for (param, steps) in &contract.writes {
                    // A write of an `Int` changes no part of a data value, so it breaks no relation.
                    let int = steps
                        .last()
                        .is_some_and(|step| matches!(self.env.ty(step.ty), Ty::Int));
                    if int {
                        continue;
                    }
                    let origin = args
                        .get(*param as usize)
                        .and_then(|&a| self.size_node[a].clone())
                        .map(|o| steps.iter().fold(o, |o, step| o.part(step.field)));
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
            Some(origin) => self.writes.push((origin.param, origin.path)),
            None => self.unknown_write = true,
        }
    }

    /// Whether a value with this origin may have changed since its parameter was entered.
    fn invalidated(&self, origin: &SizeOrigin) -> bool {
        self.unknown_write
            || self
                .writes
                .iter()
                .any(|(param, path)| *param == origin.param && origin.overlaps(path))
    }

    /// Records the matrices of a call: the call's own, when the callee is in the component, and an
    /// unknown edge to each implementation of a trait method in the component.
    fn record_matrices(&mut self, callee: usize, args: &[usize]) {
        for &implementation in self.env.implementations(callee) {
            if self.scc[implementation] {
                self.calls.push((implementation, Matrix::Unknown));
            }
        }
        if self.scc[callee] {
            let matrix = self.call_matrix(callee, args);
            self.calls.push((callee, matrix));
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
        let (name, ret, disjoint, contract) = match &def.kind {
            DefKind::Fn { ret, disjoint, .. } => {
                // A trait method may run any of its implementations, and each may declare
                // disjointness the method does not: the caller must satisfy all of them.
                let mut pairs: Vec<Disjoint> = disjoint.to_vec();
                for &imp in self.env.implementations(def_index) {
                    if let DefKind::Fn { disjoint, .. } = &self.env.program.defs[imp].kind {
                        pairs.extend(disjoint.iter().cloned());
                    }
                }
                (
                    def.name.clone(),
                    *ret,
                    Rc::from(pairs),
                    self.callee_contract(def_index),
                )
            }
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
                    && elem.is_some_and(|e| !self.env.copyable(e))
                {
                    self.error(diag::not_copyable("the elements of this slice", call_span));
                    self.vals.push(Val::Error);
                    return;
                }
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
                _ if self.env.holds_reference(t) => Some(self.env.sum_mode(t)),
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
/// result, when it is a reference, refers to every reference parameter. Element references and
/// slices are steps below the buffer's contents: a buffer's element is reached through
/// [`CONTENTS`] then [`ELEMENT`], and a slice is the [`CONTENTS`] step alone, so a write of the
/// buffer kills both and an element write kills neither the buffer nor the slice.
pub(super) fn intrinsic_contract(
    env: &Env<'_>,
    prim: Option<Primitive>,
    params: &[Named],
    elem: Option<TypeId>,
) -> Contract {
    let mut contract = Contract::default();
    let element = |ty: Option<TypeId>| {
        ty.map(|ty| Step {
            ctor: ELEMENT,
            field: 0,
            ty,
        })
    };
    for (i, param) in params.iter().enumerate() {
        let Some(ty) = param.ty else { continue };
        let Some((mode, buffer)) = env.deref(ty) else {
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
            )
        );
        if mode == RefMode::Edit && shape {
            contract.writes.push((i, Vec::new()));
        }
        let contents = Step {
            ctor: CONTENTS,
            field: 0,
            ty: buffer,
        };
        let steps: Option<Vec<Step>> = match (prim, i) {
            (Some(Primitive::BufAt | Primitive::BufAtEdit), 0) => {
                element(elem).map(|e| vec![contents, e])
            }
            (Some(Primitive::BufSlice | Primitive::BufSliceEdit), 0) => Some(vec![contents]),
            (Some(Primitive::SliceAt | Primitive::SliceAtEdit), 0) => {
                element(elem).map(|e| vec![e])
            }
            _ => None,
        };
        contract.returns.push((i, steps.unwrap_or_default(), false));
        match (prim, i) {
            (Some(Primitive::SliceSwap), 0) | (Some(Primitive::SliceCopy), 1) => {
                if let Some(e) = element(elem) {
                    contract.writes.push((i, vec![e]));
                }
            }
            _ => {}
        }
    }
    contract
}
