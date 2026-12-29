//! Declared types as variables, and the write-back of inferred types into the core.
//!
//! A written type enters the table once, as a term per constructor, so the signature of each
//! definition is a set of variables. A result that is not written is a fresh variable, which the
//! body binds; the write-back then records what it bound.

use iona_base::{Code, Diagnostic, Span};
use iona_core::{DefId, DefKind, Evidence, Named, Program, Ty, TypeId};
use std::collections::HashMap;

use crate::check::call::CallState;
use crate::vars::{Frozen, Term, Var, Vars};
use crate::{BodyVars, Sig, State};

/// The signature of each definition, by index.
pub(crate) fn signatures(program: &Program, vars: &mut Vars) -> Vec<Option<Sig>> {
    let mut sigs = Vec::with_capacity(program.defs.len());
    for def in &program.defs {
        let sig = match &def.kind {
            iona_core::DefKind::Fn {
                params,
                ret,
                ret_span,
                ..
            }
            | iona_core::DefKind::Intrinsic {
                params,
                ret,
                ret_span,
                ..
            } => {
                let is_closure = matches!(def.owner, Some(iona_core::Owner::Closure { .. }));
                let (params, param_spans) = if is_closure {
                    let mut out = Vec::with_capacity(params.len());
                    let mut spans = Vec::with_capacity(params.len());
                    for slot in params.iter() {
                        vars.span_hint = Some(slot.span);
                        out.push(match slot.ty {
                            Some(ty) => var_of(program, vars, Some(ty)),
                            None => vars.new_var(),
                        });
                        vars.span_hint = None;
                        spans.push(slot.span);
                    }
                    (out, spans)
                } else {
                    named(program, vars, params)
                };
                let ret = match ret {
                    Some(ty) => {
                        vars.span_hint = Some(*ret_span);
                        let ret = var_of(program, vars, Some(*ty));
                        vars.span_hint = None;
                        ret
                    }
                    None => vars.new_var(),
                };
                Some(Sig {
                    params,
                    param_spans,
                    ret,
                    ret_span: *ret_span,
                })
            }
            iona_core::DefKind::Ctor { data, fields, .. } => {
                let (params, param_spans) = named(program, vars, fields);
                let ret = data_applied(program, vars, *data);
                Some(Sig {
                    params,
                    param_spans,
                    ret,
                    ret_span: def.span,
                })
            }
            iona_core::DefKind::Data { .. }
            | iona_core::DefKind::Trait { .. }
            | iona_core::DefKind::Impl { .. } => None,
        };
        sigs.push(sig);
    }
    sigs
}

/// The variables of a list of named slots, with the span of each one's declared type.
fn named(program: &Program, vars: &mut Vars, slots: &[Named]) -> (Vec<Var>, Vec<Span>) {
    let mut out = Vec::with_capacity(slots.len());
    let mut spans = Vec::with_capacity(slots.len());
    for slot in slots {
        vars.span_hint = Some(slot.span);
        out.push(var_of(program, vars, slot.ty));
        vars.span_hint = None;
        spans.push(slot.span);
    }
    (out, spans)
}

/// The variable of a data type applied to its own parameters, the type its constructors build: the
/// spine of the type over `Param` terms, one for each parameter of the data type.
pub(crate) fn data_applied(program: &Program, vars: &mut Vars, data: DefId) -> Var {
    let def = &program.defs[data.index()];
    let mut var = vars.with_term(Term::Data(data));
    for (index, &name) in def.params.iter().enumerate() {
        let param = vars.with_term(Term::Param {
            index: index as u32,
            name,
        });
        var = vars.with_term(Term::Apply(var, param));
    }
    var
}

/// The variable of a written type. A missing type is an error, which unifies with everything. A
/// reference chain is built from the inside out, by a loop; an application and a reference's
/// referent are built from their parts, whose nesting the front end has bounded.
pub(crate) fn var_of(program: &Program, vars: &mut Vars, ty: Option<TypeId>) -> Var {
    let Some(ty) = ty else {
        return vars.with_term(Term::Err);
    };
    // Each part is converted before the type that holds it, so a type of any depth converts
    // without recursion, and a part shared by several types converts once.
    let mut memo: HashMap<TypeId, Var> = HashMap::new();
    let mut stack = vec![(ty, false)];
    while let Some((t, ready)) = stack.pop() {
        if memo.contains_key(&t) {
            continue;
        }
        let var = match program.types.get(t) {
            Ty::Proj { of, .. } if !ready => {
                stack.push((t, true));
                stack.push((of, false));
                continue;
            }
            Ty::Proj {
                trait_def,
                slot,
                name,
                of,
            } => {
                // The projection's value is a variable of its own, resolved once `of` is known.
                let result = vars.new_var();
                let span = vars.span_hint;
                vars.project(result, trait_def, slot, name, memo[&of], span);
                result
            }
            Ty::Ref(mode, inner) if ready => vars.with_term(Term::Ref(mode, memo[&inner])),
            Ty::Ref(_, inner) => {
                stack.push((t, true));
                stack.push((inner, false));
                continue;
            }
            Ty::Apply(head, arg) if ready => vars.with_term(Term::Apply(memo[&head], memo[&arg])),
            Ty::Apply(head, arg) => {
                stack.push((t, true));
                stack.push((arg, false));
                stack.push((head, false));
                continue;
            }
            Ty::Int => vars.with_term(Term::Int),
            Ty::Data(def) => vars.with_term(Term::Data(def)),
            Ty::Union(index) => vars.with_term(Term::Union(index)),
            Ty::Param { index, name } => vars.with_term(Term::Param { index, name }),
            Ty::Fn(sig_id) if ready => {
                let sig = program.types.fn_sig(sig_id);
                let params = sig.params.iter().map(|p| memo[p]).collect();
                let ret = memo[&sig.ret];
                let row = vars.rows.intern_eff_row(program.types.row(sig.row));
                vars.fn_term(crate::vars::FnTerm {
                    params,
                    ret,
                    row,
                    once: sig.once,
                    partial: sig.partial,
                })
            }
            Ty::Fn(sig_id) => {
                let sig = program.types.fn_sig(sig_id);
                stack.push((t, true));
                stack.push((sig.ret, false));
                for &p in sig.params.iter().rev() {
                    stack.push((p, false));
                }
                continue;
            }
            Ty::Session(_) | Ty::Unknown => vars.with_term(Term::Err),
        };
        memo.insert(t, var);
    }
    memo[&ty]
}

/// Writes the inferred types into the bodies: the type of each node, each field read's index, the
/// instantiation of each use of a generic definition, and each missing result type. A node whose
/// type is still unknown is recorded as [`Ty::Unknown`], which only a program with errors keeps. A
/// type that is cyclic or nested too deeply is reported once per body, where it first occurs.
pub(crate) fn write_results(
    st: &mut State,
    program: &mut Program,
    bodies: &mut [(DefId, Box<iona_core::Body>)],
) {
    for member in &st.members {
        if let Some(field) = member.field {
            let body = &mut bodies[member.body as usize].1;
            body.kind[member.node as usize] = iona_core::Kind::Field;
            body.payload[member.node as usize] = field;
        }
    }
    // The resolved method calls and pipe stages of each body, by body.
    let mut calls_of: Vec<Vec<usize>> = vec![Vec::new(); bodies.len()];
    for (index, call) in st.calls.iter().enumerate() {
        if matches!(call.state, CallState::Resolved(_)) {
            calls_of[call.slot as usize].push(index);
        }
    }
    let unknown = program.types.intern(Ty::Unknown);
    let mut memo = crate::Memo::new();
    for (k, (def, body)) in bodies.iter_mut().enumerate() {
        let Some(vars) = st.bodies[k].take() else {
            continue;
        };
        let BodyVars {
            nodes,
            mut insts,
            widen,
        } = vars;
        // Each resolved call is a call of its callee, with the use's instantiation, as a direct
        // call is. A pipe into a function with no parameters is a call, or a sequence of its value
        // and the call; the `()` or the trailing call that a method takes the place of is removed.
        let mut removed = Vec::new();
        for &index in &calls_of[k] {
            let call = &st.calls[index];
            let CallState::Resolved(resolved) = &call.state else {
                continue;
            };
            if resolved.sequenced {
                body.kind[call.node as usize] = iona_core::Kind::Seq;
                body.payload[call.node as usize] = iona_core::PIPED_SEQ;
            } else {
                body.kind[call.node as usize] = iona_core::Kind::Call;
                body.payload[call.node as usize] = resolved.callee.raw();
            }
            if !resolved.inst.is_empty() {
                insts.push(crate::Instance {
                    node: call.node,
                    args: resolved.inst.clone(),
                    callee: resolved.callee,
                    span: call.name_span,
                });
            }
            if resolved.drop_receiver
                && let Some(unit) = call.unit_receiver
            {
                removed.push(unit as usize);
            }
            if resolved.remove_trailing
                && let Some((trailing, _)) = call.trailing
            {
                removed.push(trailing as usize);
            }
        }
        let mut reported = false;
        for (i, &var) in nodes.iter().enumerate() {
            body.ty[i] = match st.vars.freeze(var, &mut program.types, &mut memo) {
                Frozen::Ty(ty) => ty,
                Frozen::Unknown => unknown,
                failed @ (Frozen::Cycle | Frozen::TooDeep) => {
                    if !reported {
                        reported = true;
                        st.diags.push(unreadable(failed, body.origin[i]));
                    }
                    unknown
                }
            };
        }
        // Widened nodes are sorted by node: a parent's arguments are recorded when the parent is
        // reached, after nodes between them.
        for (node, var) in widen {
            if let Frozen::Ty(ty) = st.vars.freeze(var, &mut program.types, &mut memo) {
                body.widen.push((node, ty));
            }
        }
        body.widen.sort_unstable_by_key(|&(node, _)| node);
        for instance in insts {
            let mut args = Vec::with_capacity(instance.args.len());
            let mut tys = Vec::with_capacity(instance.args.len());
            for arg in instance.args {
                let ty = match st.vars.freeze(arg, &mut program.types, &mut memo) {
                    Frozen::Ty(ty) => ty,
                    _ => unknown,
                };
                tys.push(ty);
                args.push(ty.raw());
            }
            let offset = body.extra.len() as u32;
            body.extra.push(args.len() as u32);
            body.extra.extend(args);
            body.inst[instance.node as usize] = offset;
            match bound_evidence(program, *def, instance.callee, &tys, unknown) {
                Ok(terms) => body.set_evidence(instance.node as usize, &terms),
                Err(EvidenceFailure::Unknown) => {}
                Err(EvidenceFailure::Missing { trait_def, ty }) => {
                    st.diags
                        .push(not_implemented(program, trait_def, ty, instance.span));
                }
            }
            check_cap_bounds(
                program,
                *def,
                instance.callee,
                &tys,
                unknown,
                instance.span,
                &mut st.diags,
            );
        }
        removed.sort_unstable();
        if !removed.is_empty() {
            body.remove_leaves(&removed);
        }
        body.decide_routes();
        let sig_vars = st.sigs[def.index()].clone();
        if let Some(sig) = sig_vars
            && let iona_core::DefKind::Fn { params, ret, .. } = &mut program.defs[def.index()].kind
        {
            if params.iter().any(|p| p.ty.is_none()) {
                let mut updated: Vec<iona_core::Named> = params.to_vec();
                for (param, &pvar) in updated.iter_mut().zip(sig.params.iter()) {
                    if param.ty.is_none()
                        && let Frozen::Ty(ty) = st.vars.freeze(pvar, &mut program.types, &mut memo)
                    {
                        param.ty = Some(ty);
                    }
                }
                *params = updated.into();
            }
            if ret.is_none()
                && let Frozen::Ty(ty) = st.vars.freeze(sig.ret, &mut program.types, &mut memo)
            {
                *ret = Some(ty);
            }
        }
    }
}

/// The diagnostic for a type that cannot be read: a term that contains itself is an infinite type,
/// and one nested deeper than the front end allows is reported as such.
pub(crate) fn unreadable(failed: Frozen, span: Span) -> Diagnostic {
    match failed {
        Frozen::TooDeep => Diagnostic::new(
            Code::NestingTooDeep,
            "this type is nested too deeply to check",
        )
        .with_primary(span, "this type is nested too deeply"),
        _ => Diagnostic::new(Code::TypeMismatch, "this would be an infinite type")
            .with_primary(span, "this type would contain itself")
            .with_help("a value cannot be built from a part that contains the whole value"),
    }
}

/// Why a use has no evidence for one of its bounds.
enum EvidenceFailure {
    /// The type the bound is on is not known: the use already asks for an annotation.
    Unknown,
    /// The type does not implement the trait, and the caller has no bound that says it does.
    Missing { trait_def: DefId, ty: TypeId },
}

/// The evidence a use of `callee` takes, one term per bound, at the type arguments it is used at. A
/// bound on a type is solved by [`solve`]; a bound on a parameter of the caller is the caller's bound
/// on the same parameter and trait, and nothing else satisfies a bound.
fn bound_evidence(
    program: &Program,
    caller: DefId,
    callee: DefId,
    args: &[TypeId],
    unknown: TypeId,
) -> Result<Vec<Evidence>, EvidenceFailure> {
    let mut terms = Vec::new();
    for bound in &program.defs[callee.index()].bounds {
        let Some(&ty) = args.get(bound.param as usize) else {
            return Err(EvidenceFailure::Unknown);
        };
        terms.push(solve(program, caller, bound.trait_def, ty, unknown)?);
    }
    Ok(terms)
}

/// Checks capability bounds (`where T: Plain`, `Strict`, `Send`, `Wire`) at a generic call site.
fn check_cap_bounds(
    program: &mut Program,
    caller: DefId,
    callee: DefId,
    args: &[TypeId],
    unknown: TypeId,
    span: Span,
    diags: &mut Vec<Diagnostic>,
) {
    let cap_bounds = program.defs[callee.index()].cap_bounds.clone();
    if cap_bounds.is_empty() {
        return;
    }
    iona_core::capability::extend(program);
    for (param, bound, _) in cap_bounds {
        let Some(&ty) = args.get(param as usize) else {
            continue;
        };
        if ty == unknown {
            continue;
        }
        if let Ty::Param { index, .. } = program.types.get(ty) {
            let caller_has = program.defs[caller.index()]
                .cap_bounds
                .iter()
                .any(|&(p, b, _)| p == index && b == bound);
            if caller_has {
                continue;
            }
        }
        let cap = iona_core::cap_in(&program.cap_ty, ty);
        let satisfied = match bound.satisfied_by_cap(cap) {
            Some(ok) => ok,
            None => match bound {
                iona_core::CapBound::Send => iona_core::capability::is_send(program, ty),
                iona_core::CapBound::Wire => iona_core::capability::is_wire(program, ty),
                _ => true,
            },
        };
        if !satisfied {
            let shown = program.types.show(ty, &program.defs, &program.symbols);
            let bname = bound.name();
            diags.push(
                Diagnostic::new(
                    Code::TraitNotImplemented,
                    format!("`{shown}` does not satisfy capability bound `{bname}`"),
                )
                .with_primary(span, format!("`{shown}` is not `{bname}`")),
            );
        }
    }
}

/// The evidence each entered implementation takes for the supertraits of its trait: each bound of
/// the trait's default methods after the first (the trait itself), solved for the implementation's
/// head at its own parameters. An implementation whose head does not implement a supertrait is
/// reported where it is written.
pub(crate) fn impl_supers(program: &mut Program, diags: &mut Vec<Diagnostic>) {
    let unknown = program.types.intern(Ty::Unknown);
    for index in 0..program.defs.len() {
        let implementation = DefId::new(index);
        let DefKind::Impl {
            trait_def,
            head,
            self_ty,
            ..
        } = program.defs[index].kind.clone()
        else {
            continue;
        };
        if program.impls.get(&(trait_def, head)) != Some(&implementation) {
            continue;
        }
        let first_method = match &program.defs[trait_def.index()].kind {
            DefKind::Trait { methods } => methods.first().copied(),
            _ => None,
        };
        let mut supers = Vec::new();
        if let Some(method) = first_method {
            let head_ty = self_ty;
            let bounds: Vec<DefId> = program.defs[method.index()]
                .bounds
                .iter()
                .skip(1)
                .map(|bound| bound.trait_def)
                .collect();
            for sup in bounds {
                match solve(program, implementation, sup, head_ty, unknown) {
                    Ok(evidence) => supers.push(evidence),
                    Err(EvidenceFailure::Missing { trait_def, ty }) => {
                        let span = program.defs[index].span;
                        diags.push(not_implemented(program, trait_def, ty, span));
                    }
                    Err(EvidenceFailure::Unknown) => {}
                }
            }
        }
        if let DefKind::Impl { supers: slot, .. } = &mut program.defs[index].kind {
            *slot = supers;
        }
    }
}

/// The evidence that `ty` implements `trait_def`, for a use in `caller`. An implementation for the
/// type's head applies to the head's arguments, which are the implementation's parameters, and its
/// own bounds are solved at those arguments. Each such sub-goal is a part of the goal, so the solver
/// terminates: the head's parameters are the parts the bounds are on (desugaring checks it).
fn solve(
    program: &Program,
    caller: DefId,
    trait_def: DefId,
    ty: TypeId,
    unknown: TypeId,
) -> Result<Evidence, EvidenceFailure> {
    if mentions(program, ty, unknown) {
        return Err(EvidenceFailure::Unknown);
    }
    let missing = EvidenceFailure::Missing { trait_def, ty };
    if let Ty::Param { index, .. } = program.types.get(ty) {
        return program.defs[caller.index()]
            .bounds
            .iter()
            .position(|own| own.param == index && own.trait_def == trait_def)
            .map(|k| Evidence::Param(k as u32))
            .ok_or(missing);
    }
    let Some((data, args)) = program.applied_head(ty) else {
        return Err(missing);
    };
    let Some(&implementation) = program.impls.get(&(trait_def, data)) else {
        return Err(missing);
    };
    let DefKind::Impl { head_params, .. } = &program.defs[implementation.index()].kind else {
        return Err(missing);
    };
    let mut impl_args: Vec<Option<TypeId>> =
        vec![None; program.defs[implementation.index()].params.len()];
    for (&index, &arg) in head_params.iter().zip(args.iter()) {
        impl_args[index as usize] = Some(arg);
    }
    let Some(impl_args) = impl_args.into_iter().collect::<Option<Vec<TypeId>>>() else {
        return Err(EvidenceFailure::Unknown);
    };
    let mut subs = Vec::new();
    for bound in &program.defs[implementation.index()].bounds {
        let sub = impl_args[bound.param as usize];
        subs.push(solve(program, caller, bound.trait_def, sub, unknown)?);
    }
    Ok(Evidence::Impl {
        implementation,
        args: impl_args,
        subs,
    })
}

/// Whether a type contains the unknown type anywhere, so that its evidence is not yet known.
fn mentions(program: &Program, ty: TypeId, unknown: TypeId) -> bool {
    if ty == unknown {
        return true;
    }
    match program.types.get(ty) {
        Ty::Apply(head, arg) => mentions(program, head, unknown) || mentions(program, arg, unknown),
        Ty::Ref(_, inner) => mentions(program, inner, unknown),
        _ => false,
    }
}

/// The diagnostic of a use whose type does not implement a bound's trait.
fn not_implemented(program: &Program, trait_def: DefId, ty: TypeId, span: Span) -> Diagnostic {
    let trait_name = program.defs[trait_def.index()].name.clone();
    let shown = program.types.show(ty, &program.defs, &program.symbols);
    let help = match program.types.get(ty) {
        Ty::Param { .. } => {
            format!("add the bound `{shown} : {trait_name}` to the function's `where` clause")
        }
        _ => format!(
            "write `impl {trait_name} for {shown}`, or call the function at a type that implements `{trait_name}`"
        ),
    };
    Diagnostic::new(
        Code::TraitNotImplemented,
        format!("`{shown}` does not implement `{trait_name}`"),
    )
    .with_primary(
        span,
        format!("`{shown}` is used here, and needs `{trait_name}`"),
    )
    .with_help(help)
}
