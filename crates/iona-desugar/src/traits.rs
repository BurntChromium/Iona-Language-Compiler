//! Traits and implementations. A trait declares methods over its own `Self` parameter, and an
//! implementation gives one data type each method of one trait. Declaration takes three steps: the
//! first pass creates each trait and implementation with its methods; [`impl_heads`] reads each
//! implementation's trait and type, and enters it in the program's tables; and [`check_impls`],
//! after the signatures, compares each implementation's methods with the trait's.
//!
//! Slice one has methods only: no associated types, supertraits, trait type parameters, default
//! methods, methods with their own type parameters, or implementations for generic types. Each is
//! reported where it is written.

use iona_base::{Code, Diagnostic, Span};
use iona_core::{Bound, DefId, DefKind, Owner, Ty, TypeId};
use iona_resolve::{DefKind as RKind, ModId, Res};
use iona_syntax::NodeKind;

use crate::decls::{has_self_parameter, name_def};
use crate::types::translate;
use crate::{Ds, FnJob};

/// An implementation, from declaration until its trait and type are read.
pub(crate) struct ImplJob {
    pub module: ModId,
    /// The `Impl` node.
    pub decl: usize,
    /// The implementation's core definition, which is a [`DefKind::Impl`].
    pub def: DefId,
    /// The method definitions the implementation declares, with the spans of their names.
    pub methods: Vec<(DefId, Span)>,
}

/// Pass 1: declares a trait, and its required methods, each with its own bound on `Self`.
pub(crate) fn declare_trait(ds: &mut Ds<'_>, decl: usize) {
    let Some(rdef) = name_def(ds, decl) else {
        return;
    };
    let Some(name) = ds.child(decl, NodeKind::Name) else {
        return;
    };
    let text = ds.text(name);
    let span = ds.span(name);
    if ds.has_child(decl, NodeKind::Generics) {
        ds.unsupported(span, "a trait with type parameters", "15");
        return;
    }
    if ds.has_child(decl, NodeKind::Where) {
        ds.unsupported(
            span,
            "a where clause on a trait, such as a supertrait",
            "15",
        );
        return;
    }
    let self_sym = ds.symbol("Self");
    let trait_def = ds.new_def(
        text,
        span,
        DefKind::Trait {
            methods: Vec::new(),
        },
    );
    ds.program.defs[trait_def.index()].params = vec![self_sym];
    ds.core[rdef.0 as usize] = Some(trait_def);
    let mut methods = Vec::new();
    for function in ds.kids(decl) {
        if ds.kind(function) != NodeKind::Fn {
            continue;
        }
        let slot = methods.len() as u32;
        if let Some(method) = declare_required(ds, function, trait_def, slot) {
            methods.push(method);
        }
    }
    ds.program.defs[trait_def.index()].kind = DefKind::Trait { methods };
}

/// Declares one required method of a trait: a function with no body, bounded by its trait at `Self`.
fn declare_required(
    ds: &mut Ds<'_>,
    function: usize,
    trait_def: DefId,
    slot: u32,
) -> Option<DefId> {
    let rdef = name_def(ds, function)?;
    let name = ds.child(function, NodeKind::Name)?;
    let text = ds.text(name);
    let span = ds.span(name);
    if ds.has_child(function, NodeKind::Generics) {
        ds.unsupported(span, "a trait method with type parameters of its own", "15");
        return None;
    }
    if ds.has_child(function, NodeKind::Body) {
        ds.unsupported(span, "a default method body", "15");
        return None;
    }
    if !has_self_parameter(ds, function) {
        ds.unsupported(span, "a trait function that takes no `self`", "15");
        return None;
    }
    let def = ds.new_def(
        text,
        span,
        DefKind::Fn {
            params: Vec::new().into(),
            ret: None,
            ret_span: span,
            disjoint: Vec::new().into(),
            body: None,
        },
    );
    let self_sym = ds.symbol("Self");
    let method_sym = ds.symbol(text);
    let module = ds.module;
    let definition = &mut ds.program.defs[def.index()];
    definition.params = vec![self_sym];
    definition.owner = Some(Owner::Trait {
        of: trait_def,
        slot,
    });
    definition.bounds = vec![Bound {
        param: 0,
        trait_def,
        span,
    }];
    ds.core[rdef.0 as usize] = Some(def);
    ds.program
        .trait_methods
        .insert((trait_def, method_sym), def);
    ds.fns.push(FnJob {
        module,
        decl: function,
        def,
    });
    Some(def)
}

/// Pass 1: declares an implementation and its methods. The methods are declared like functions; the
/// implementation is entered in the tables by [`impl_heads`].
pub(crate) fn declare_impl(ds: &mut Ds<'_>, decl: usize) {
    let span = ds.span(decl);
    let Some(rdef) = ds.res.states[ds.module.index()]
        .node_defs
        .get(&(decl as u32))
        .copied()
    else {
        return;
    };
    let Some(params) = crate::decls::register_generics(ds, decl) else {
        return;
    };
    let def = ds.new_def(
        "impl",
        span,
        DefKind::Impl {
            trait_def: DefId::new(0),
            head: DefId::new(0),
            head_params: Vec::new(),
            methods: Vec::new(),
        },
    );
    ds.program.defs[def.index()].params = params.clone();
    ds.core[rdef.0 as usize] = Some(def);
    // The implementation's bounds: each method has them first, before its own.
    if let Some(where_node) = ds.child(decl, NodeKind::Where) {
        for constraint in ds.kids(where_node) {
            match ds.kind(constraint) {
                NodeKind::ConstraintBound => add_bounds(ds, constraint, def),
                _ => {
                    let span = ds.span(constraint);
                    ds.unsupported(
                        span,
                        "a constraint other than a trait bound on an implementation",
                        "14",
                    );
                }
            }
        }
    }
    let bounds = ds.program.defs[def.index()].bounds.clone();
    let mut methods = Vec::new();
    for function in ds.kids(decl) {
        if ds.kind(function) != NodeKind::Fn {
            continue;
        }
        let Some(name) = ds.child(function, NodeKind::Name) else {
            continue;
        };
        let name_span = ds.span(name);
        if !ds.has_child(function, NodeKind::Body) {
            ds.diags.push(
                Diagnostic::new(
                    Code::MissingBody,
                    "a method of an implementation needs a body",
                )
                .with_primary(name_span, "this method has no body"),
            );
            continue;
        }
        crate::decls::declare_method(ds, function, def, &params);
        if let Some(rdef) = name_def(ds, function)
            && let Some(method) = ds.core_of(rdef)
        {
            ds.program.defs[method.index()].bounds = bounds.clone();
            methods.push((method, name_span));
        }
    }
    let module = ds.module;
    ds.impls.push(ImplJob {
        module,
        decl,
        def,
        methods,
    });
}

/// Pass 1.5: reads each implementation's trait and type, enters it in the program's tables, and
/// checks that it defines each of the trait's methods once and no other. Runs once every trait and
/// type is declared.
pub(crate) fn impl_heads(ds: &mut Ds<'_>) {
    let jobs = std::mem::take(&mut ds.impls);
    for job in &jobs {
        ds.module = job.module;
        let Some(&rdef) = ds.res.states[job.module.index()]
            .node_defs
            .get(&(job.decl as u32))
        else {
            continue;
        };
        let Some(trait_def) = trait_of(ds, job.decl) else {
            continue;
        };
        let Some(head_node) = head_of(ds, job.decl) else {
            continue;
        };
        let Some(head_ty) = translate(ds, head_node) else {
            continue;
        };
        let Some((head, args)) = applied_head(ds, head_ty) else {
            let span = ds.span(head_node);
            ds.unsupported(
                span,
                "an implementation for a type that is not a declared data type",
                "15",
            );
            continue;
        };
        let impl_span = ds.span(job.decl);
        let Some(head_params) = head_parameters(ds, &args) else {
            let span = ds.span(head_node);
            ds.unsupported(
                span,
                "an implementation for a type whose argument is not a distinct parameter of the implementation",
                "15",
            );
            continue;
        };
        if let Some(bound) = ds.program.defs[job.def.index()]
            .bounds
            .iter()
            .find(|bound| !head_params.contains(&bound.param))
            .copied()
        {
            let name = ds.program.defs[job.def.index()].params[bound.param as usize];
            let shown = ds.program.symbols[name.index()].clone();
            let trait_name = ds.program.defs[bound.trait_def.index()].name.clone();
            ds.diags.push(
                Diagnostic::new(
                    Code::PatersonCondition,
                    format!("`{shown}` is bounded by `{trait_name}`, but the implementation's type does not mention `{shown}`"),
                )
                .with_primary(bound.span, "this bound"),
            );
            continue;
        }
        let params_count = ds.program.defs[job.def.index()].params.len();
        if (0..params_count).any(|p| !head_params.contains(&(p as u32))) {
            ds.unsupported(
                impl_span,
                "an implementation with a type parameter that its type does not mention",
                "15",
            );
            continue;
        }
        // The orphan rule: the implementation is in the module of its trait or of its type.
        let file = impl_span.file;
        let trait_file = ds.program.defs[trait_def.index()].span.file;
        if trait_file != file && ds.program.defs[head.index()].span.file != file {
            ds.diags.push(
                Diagnostic::new(
                    Code::OrphanImpl,
                    format!(
                        "this implementation is for `{}` of `{}`, but neither is declared in this module",
                        ds.program.defs[head.index()].name,
                        ds.program.defs[trait_def.index()].name,
                    ),
                )
                .with_primary(impl_span, "an implementation of another module's trait for its type"),
            );
            continue;
        }
        if let Some(&first) = ds.program.impls.get(&(trait_def, head)) {
            let first_span = ds.program.defs[first.index()].span;
            ds.diags.push(
                Diagnostic::new(
                    Code::DuplicateImpl,
                    format!(
                        "`{}` is already implemented for `{}`",
                        ds.program.defs[trait_def.index()].name,
                        ds.program.defs[head.index()].name,
                    ),
                )
                .with_primary(impl_span, "a second implementation")
                .with_secondary(first_span, "the first is here"),
            );
            continue;
        }
        let methods = match_methods(ds, job, trait_def, impl_span);
        ds.program.defs[job.def.index()].kind = DefKind::Impl {
            trait_def,
            head,
            head_params,
            methods,
        };
        ds.impl_heads.insert(rdef, head);
        ds.program.impls.insert((trait_def, head), job.def);
        ds.program.impls_of.entry(head).or_default().push(job.def);
    }
    ds.impls = jobs;
}

/// The trait an implementation names, and the span of its name, when it names one.
fn trait_of(ds: &mut Ds<'_>, decl: usize) -> Option<DefId> {
    let trait_ref = ds.child(decl, NodeKind::TraitRef)?;
    let name = last_name(ds, trait_ref)?;
    let span = ds.span(name);
    let text = ds.text(name).to_string();
    match ds.res_of(name) {
        Res::Def(def) if ds.rdef_kind(def) == RKind::Trait => ds.core_of(def),
        _ => {
            ds.diags.push(
                Diagnostic::new(Code::UnknownTrait, format!("`{text}` is not a trait"))
                    .with_primary(span, "no trait of this name is in scope"),
            );
            None
        }
    }
}

/// The type an implementation is for: the node after its trait reference.
fn head_of(ds: &Ds<'_>, decl: usize) -> Option<usize> {
    let kids = ds.kids(decl);
    let at = kids
        .iter()
        .position(|&k| ds.kind(k) == NodeKind::TraitRef)?;
    kids.get(at + 1).copied()
}

/// The data type at the head of an applied type, and its arguments in order: `Box[A]` is `Box` at `A`.
fn applied_head(ds: &Ds<'_>, ty: TypeId) -> Option<(DefId, Vec<TypeId>)> {
    let mut args = Vec::new();
    let mut at = ty;
    loop {
        match ds.program.types.get(at) {
            Ty::Apply(head, arg) => {
                args.push(arg);
                at = head;
            }
            Ty::Data(data) => {
                args.reverse();
                return Some((data, args));
            }
            _ => return None,
        }
    }
}

/// The parameter index of each argument of an implementation's head, when each argument is a
/// distinct parameter of the implementation.
fn head_parameters(ds: &Ds<'_>, args: &[TypeId]) -> Option<Vec<u32>> {
    let mut out: Vec<u32> = Vec::with_capacity(args.len());
    for &arg in args {
        let Ty::Param { index, .. } = ds.program.types.get(arg) else {
            return None;
        };
        if out.contains(&index) {
            return None;
        }
        out.push(index);
    }
    Some(out)
}

/// The type an implementation is for, with its head's arguments as the implementation's parameters.
fn head_type(ds: &mut Ds<'_>, job: DefId, head: DefId, head_params: &[u32]) -> TypeId {
    let names = ds.program.defs[job.index()].params.clone();
    let mut ty = ds.program.types.intern(Ty::Data(head));
    for &index in head_params {
        let name = names[index as usize];
        let arg = ds.program.types.intern(Ty::Param { index, name });
        ty = ds.program.types.intern(Ty::Apply(ty, arg));
    }
    ty
}

/// The last name in a node's subtree, which is the one a path resolves through.
fn last_name(ds: &Ds<'_>, node: usize) -> Option<usize> {
    let mut last = None;
    let mut stack = vec![node];
    while let Some(next) = stack.pop() {
        if ds.kind(next) == NodeKind::Name {
            last = Some(next);
        }
        stack.extend(ds.kids(next));
    }
    last
}

/// Matches an implementation's methods with the trait's. A method the trait does not declare, and
/// a trait method the implementation lacks, are reported; the result has the implementation of each
/// trait method by its position in the trait, and `None` where it is missing.
fn match_methods(
    ds: &mut Ds<'_>,
    job: &ImplJob,
    trait_def: DefId,
    impl_span: Span,
) -> Vec<Option<DefId>> {
    let required = match &ds.program.defs[trait_def.index()].kind {
        DefKind::Trait { methods } => methods.clone(),
        _ => Vec::new(),
    };
    let mut slots: Vec<Option<DefId>> = vec![None; required.len()];
    for &(method, span) in &job.methods {
        let name = ds.program.defs[method.index()].name.clone();
        let symbol = ds.symbol(&name);
        let Some(&declared) = ds.program.trait_methods.get(&(trait_def, symbol)) else {
            ds.diags.push(
                Diagnostic::new(
                    Code::ExtraMethod,
                    format!(
                        "`{name}` is not a method of `{}`",
                        ds.program.defs[trait_def.index()].name
                    ),
                )
                .with_primary(span, "this method is not declared by the trait"),
            );
            continue;
        };
        let Some(Owner::Trait { slot, .. }) = ds.program.defs[declared.index()].owner else {
            continue;
        };
        if slots[slot as usize].is_some() {
            ds.diags.push(
                Diagnostic::new(Code::DuplicateName, format!("`{name}` is defined twice"))
                    .with_primary(span, "defined again here"),
            );
            continue;
        }
        slots[slot as usize] = Some(method);
        ds.program.defs[method.index()].owner = Some(Owner::Impl(job.def));
    }
    for (slot, &method) in required.iter().enumerate() {
        if slots[slot].is_none() {
            let name = ds.program.defs[method.index()].name.clone();
            ds.diags.push(
                Diagnostic::new(
                    Code::MissingMethod,
                    format!("this implementation does not define `{name}`"),
                )
                .with_primary(impl_span, "the trait's method is missing here"),
            );
        }
    }
    slots
}

/// Checks each implementation's methods against the trait's signatures, with `Self` replaced by the
/// type the implementation is for. Runs after the signatures are read.
pub(crate) fn check_impls(ds: &mut Ds<'_>) {
    let jobs = std::mem::take(&mut ds.impls);
    for job in &jobs {
        let DefKind::Impl {
            trait_def,
            head,
            head_params,
            methods,
        } = ds.program.defs[job.def.index()].kind.clone()
        else {
            continue;
        };
        let required = match &ds.program.defs[trait_def.index()].kind {
            DefKind::Trait { methods } => methods.clone(),
            _ => continue,
        };
        let head_ty = head_type(ds, job.def, head, &head_params);
        for (slot, method) in methods.iter().enumerate() {
            let Some(method) = *method else { continue };
            let declared = required[slot];
            if let Some(diagnostic) = signature_mismatch(ds, declared, method, head_ty) {
                ds.diags.push(diagnostic);
            }
        }
    }
    ds.impls = jobs;
}

/// The mismatch between a trait method's signature, at `Self` replaced by `self_ty`, and an
/// implementation's, if there is one.
fn signature_mismatch(
    ds: &mut Ds<'_>,
    declared: DefId,
    method: DefId,
    self_ty: TypeId,
) -> Option<Diagnostic> {
    let (
        DefKind::Fn {
            params: want,
            ret: want_ret,
            ..
        },
        DefKind::Fn {
            params: got,
            ret: got_ret,
            ..
        },
    ) = (
        ds.program.defs[declared.index()].kind.clone(),
        ds.program.defs[method.index()].kind.clone(),
    )
    else {
        return None;
    };
    let span = ds.program.defs[method.index()].span;
    let name = ds.program.defs[method.index()].name.clone();
    let mismatch = |what: &str| {
        Diagnostic::new(
            Code::SignatureMismatch,
            format!("`{name}` does not have the signature its trait declares: {what}"),
        )
        .with_primary(span, "this signature")
    };
    if want.len() != got.len() {
        return Some(mismatch(&format!(
            "the trait's takes {} parameters, and this takes {}",
            want.len(),
            got.len()
        )));
    }
    for (w, g) in want.iter().zip(got.iter()) {
        let expected = w.ty.map(|t| substitute_self(ds, t, self_ty));
        if expected != g.ty {
            return Some(mismatch("a parameter has a different type"));
        }
    }
    let expected_ret = want_ret.map(|t| substitute_self(ds, t, self_ty));
    if expected_ret != got_ret {
        return Some(mismatch("the result has a different type"));
    }
    None
}

/// The type with `Self`, the trait's parameter 0, replaced by `self_ty`.
fn substitute_self(ds: &mut Ds<'_>, ty: TypeId, self_ty: TypeId) -> TypeId {
    match ds.program.types.get(ty) {
        Ty::Param { index: 0, .. } => self_ty,
        Ty::Apply(f, a) => {
            let f = substitute_self(ds, f, self_ty);
            let a = substitute_self(ds, a, self_ty);
            ds.program.types.intern(Ty::Apply(f, a))
        }
        Ty::Ref(mode, inner) => {
            let inner = substitute_self(ds, inner, self_ty);
            ds.program.types.intern(Ty::Ref(mode, inner))
        }
        _ => ty,
    }
}

/// Adds one bound of a `where` constraint, `T : Trait + Other`, to the definition it constrains.
pub(crate) fn add_bounds(ds: &mut Ds<'_>, constraint: usize, def: DefId) {
    let kids = ds.kids(constraint);
    let Some((&subject, bounds)) = kids.split_first() else {
        return;
    };
    let subject_def = match ds.res_of(subject_name(ds, subject)) {
        Res::Def(def) => Some(def),
        _ => None,
    };
    let param = subject_def.and_then(|d| ds.tparams.get(&d).copied());
    let Some(param) = param else {
        ds.diags.push(
            Diagnostic::new(
                Code::TypeMismatch,
                "only a type parameter can be bounded by a trait",
            )
            .with_primary(ds.span(subject), "this is not a type parameter"),
        );
        return;
    };
    for bound in bounds {
        let Some(name) = last_name(ds, *bound) else {
            continue;
        };
        let text = ds.text(name).to_string();
        let name_span = ds.span(name);
        match ds.res_of(name) {
            Res::Def(rdef) if ds.rdef_kind(rdef) == RKind::Trait => {
                if let Some(trait_def) = ds.core_of(rdef) {
                    ds.program.defs[def.index()].bounds.push(Bound {
                        param,
                        trait_def,
                        span: name_span,
                    });
                }
            }
            _ => {
                ds.diags.push(
                    Diagnostic::new(Code::UnknownTrait, format!("`{text}` is not a trait"))
                        .with_primary(name_span, "no trait of this name is in scope"),
                );
            }
        }
    }
}

/// The name a type node is written with, which is its last name.
fn subject_name(ds: &Ds<'_>, node: usize) -> usize {
    last_name(ds, node).unwrap_or(node)
}
