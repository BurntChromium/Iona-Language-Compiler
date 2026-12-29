//! Traits and implementations. A trait declares methods over its own `Self` parameter, and an
//! implementation gives one data type each method of one trait. Declaration takes three steps: the
//! first pass creates each trait and implementation with its methods; [`impl_heads`] reads each
//! implementation's trait and type, and enters it in the program's tables; and [`check_impls`],
//! after the signatures, compares each implementation's methods with the trait's.
//!
//! Slice one has methods only: no associated types, supertraits, trait type parameters, default
//! methods, methods with their own type parameters, or implementations for generic types. Each is
//! reported where it is written.

use std::collections::HashSet;

use iona_base::{Code, Diagnostic, Span};
use iona_core::{Bound, DefId, DefKind, Owner, SymbolId, Ty, TypeId};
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
    /// The `AssocType` nodes the implementation declares, which [`impl_assoc`] reads.
    pub assoc: Vec<usize>,
}

/// A trait, from declaration until its supertraits are read.
pub(crate) struct TraitJob {
    pub module: ModId,
    /// The `Trait` node.
    pub decl: usize,
    pub def: DefId,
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
    let module = ds.module;
    ds.trait_jobs.push(TraitJob {
        module,
        decl,
        def: trait_def,
    });
    let mut assoc: Vec<SymbolId> = Vec::new();
    for member in ds.kids(decl) {
        if ds.kind(member) != NodeKind::AssocType {
            continue;
        }
        let Some(sym) = assoc_type_name(ds, member) else {
            continue;
        };
        if assoc.contains(&sym) {
            let name = ds.child(member, NodeKind::Name).unwrap_or(member);
            let span = ds.span(name);
            let text = ds.text(name).to_string();
            ds.diags.push(
                Diagnostic::new(Code::DuplicateName, format!("`{text}` is declared twice"))
                    .with_primary(span, "declared again here"),
            );
        } else {
            assoc.push(sym);
        }
    }
    ds.program.trait_assoc.insert(trait_def, assoc);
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

/// The name of an associated type declared in a trait, when it is one this slice supports: a name with
/// no parameters, of kind `Type`. Anything else is reported where it is written.
fn assoc_type_name(ds: &mut Ds<'_>, node: usize) -> Option<SymbolId> {
    let name = ds.child(node, NodeKind::Name)?;
    let span = ds.span(name);
    if ds.has_child(node, NodeKind::Generics) {
        ds.unsupported(span, "an associated type with type parameters", "15");
        return None;
    }
    for kind in ds.kids(node) {
        let is_kind = match ds.kind(kind) {
            NodeKind::KindArrow => true,
            NodeKind::Name => kind != name,
            _ => false,
        };
        if is_kind && !(ds.kind(kind) == NodeKind::Name && ds.text(kind) == "Type") {
            ds.unsupported(span, "an associated type of a kind other than `Type`", "15");
            return None;
        }
    }
    let text = ds.text(name);
    Some(ds.symbol(text))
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
    let has_default = ds.has_child(function, NodeKind::Body);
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
            body: None,
        },
    );
    if has_default {
        ds.defaults.insert(def);
    }
    let self_sym = ds.symbol("Self");
    let method_sym = ds.symbol(text);
    let partial = crate::decls::is_partial_fn(ds, function);
    let module = ds.module;
    let definition = &mut ds.program.defs[def.index()];
    definition.params = vec![self_sym];
    definition.partial = partial;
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
    let placeholder = ds.program.types.intern(Ty::Int);
    let def = ds.new_def(
        "impl",
        span,
        DefKind::Impl {
            trait_def: DefId::new(0),
            head: DefId::new(0),
            head_params: Vec::new(),
            self_ty: placeholder,
            methods: Vec::new(),
            supers: Vec::new(),
        },
    );
    ds.program.defs[def.index()].params = params.clone();
    ds.core[rdef.0 as usize] = Some(def);
    let assoc: Vec<usize> = ds
        .kids(decl)
        .into_iter()
        .filter(|&k| ds.kind(k) == NodeKind::AssocType)
        .collect();
    let mut methods = Vec::new();
    for function in ds.kids(decl) {
        if ds.kind(function) != NodeKind::Fn {
            continue;
        }
        let Some(name) = ds.child(function, NodeKind::Name) else {
            continue;
        };
        let name_span = ds.span(name);
        // A body-less method is an intrinsic, which only the standard library may declare: its name
        // is the runtime's, and its signature is checked against the table like any intrinsic's.
        if !ds.has_child(function, NodeKind::Body) && !ds.info().std {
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
            methods.push((method, name_span));
        }
    }
    let module = ds.module;
    ds.impls.push(ImplJob {
        module,
        decl,
        def,
        methods,
        assoc,
    });
}

/// Reads each implementation's `where` clause, once the traits' supertraits are known, so that a
/// bound implies its supertraits. Each method of the implementation has the bounds first, before its
/// own.
pub(crate) fn impl_bounds(ds: &mut Ds<'_>) {
    let jobs = std::mem::take(&mut ds.impls);
    for job in &jobs {
        ds.module = job.module;
        if let Some(where_node) = ds.child(job.decl, NodeKind::Where) {
            for constraint in ds.kids(where_node) {
                match ds.kind(constraint) {
                    NodeKind::ConstraintBound => add_bounds(ds, constraint, job.def),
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
        let bounds = ds.program.defs[job.def.index()].bounds.clone();
        for &(method, _) in &job.methods {
            ds.program.defs[method.index()].bounds = bounds.clone();
        }
    }
    ds.impls = jobs;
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
        if matches!(ds.program.types.get(head_ty), Ty::Int) {
            ensure_int_head(ds, ds.span(head_node));
        }
        let Some((head, args)) = ds.program.applied_head(head_ty) else {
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
        let self_ty = head_type(ds, job.def, head, &head_params);
        let methods = match_methods(ds, job, trait_def, impl_span);
        ds.program.defs[job.def.index()].kind = DefKind::Impl {
            trait_def,
            head,
            head_params,
            self_ty,
            methods,
            supers: Vec::new(),
        };
        ds.impl_heads.insert(rdef, self_ty);
        ds.program.impls.insert((trait_def, head), job.def);
        ds.program.impls_of.entry(head).or_default().push(job.def);
        let t_methods: Vec<DefId> = match &ds.program.defs[trait_def.index()].kind {
            DefKind::Trait { methods, .. } => methods.clone(),
            _ => Vec::new(),
        };
        for method in t_methods {
            let name = ds.program.defs[method.index()].name.clone();
            let sym = ds.program.symbol(&name);
            ds.program
                .type_trait_methods
                .entry((head, sym))
                .and_modify(|hit| {
                    if *hit != Ok(method) {
                        *hit = Err(());
                    }
                })
                .or_insert(Ok(method));
        }
    }
    ds.impls = jobs;
}

/// Pass 1.6: reads each implementation's associated types, `type Name = Type`, each once, with the
/// trait's names. A name the trait does not declare, a name given twice, a type with parameters and a
/// reference type are reported where they are written, and so is a trait's name left unset. Runs once
/// every implementation's head is entered, so a projection in one can read another's type.
pub(crate) fn impl_assoc(ds: &mut Ds<'_>) {
    let jobs = std::mem::take(&mut ds.impls);
    for job in &jobs {
        ds.module = job.module;
        // An implementation whose head was refused is not entered, and has no associated types to read.
        let entered = ds.res.states[job.module.index()]
            .node_defs
            .get(&(job.decl as u32))
            .is_some_and(|rdef| ds.impl_heads.contains_key(rdef));
        if !entered {
            continue;
        }
        let DefKind::Impl { trait_def, .. } = ds.program.defs[job.def.index()].kind.clone() else {
            continue;
        };
        let names = ds
            .program
            .trait_assoc
            .get(&trait_def)
            .cloned()
            .unwrap_or_default();
        let mut values: Vec<Option<TypeId>> = vec![None; names.len()];
        for &node in &job.assoc {
            let Some(name) = ds.child(node, NodeKind::Name) else {
                continue;
            };
            let span = ds.span(name);
            let text = ds.text(name);
            let sym = ds.symbol(text);
            let trait_name = ds.program.defs[trait_def.index()].name.clone();
            let Some(slot) = names.iter().position(|&n| n == sym) else {
                ds.diags.push(
                    Diagnostic::new(
                        Code::ExtraAssocType,
                        format!("`{text}` is not an associated type of `{trait_name}`"),
                    )
                    .with_primary(span, "the trait does not declare this"),
                );
                continue;
            };
            if values[slot].is_some() {
                ds.diags.push(
                    Diagnostic::new(Code::DuplicateName, format!("`{text}` is defined twice"))
                        .with_primary(span, "defined again here"),
                );
                continue;
            }
            if ds.has_child(node, NodeKind::Generics) {
                ds.unsupported(span, "an associated type with type parameters", "15");
                continue;
            }
            let Some(value) = ds.kids(node).into_iter().rev().find(|&k| {
                !matches!(
                    ds.kind(k),
                    NodeKind::Kw | NodeKind::Name | NodeKind::Generics
                )
            }) else {
                continue;
            };
            // A type that does not translate, or a reference, is reported where it is written. The
            // associated type is then unknown, which unifies with everything, so that one mistake
            // gives one diagnostic.
            let ty = match translate(ds, value) {
                Some(ty) if matches!(ds.program.types.get(ty), Ty::Ref(..)) => {
                    ds.diags.push(
                        Diagnostic::new(
                            Code::AssocTypeReference,
                            format!("`{text}` is given a reference type"),
                        )
                        .with_primary(ds.span(value), "a reference cannot be an associated type"),
                    );
                    ds.program.types.intern(Ty::Unknown)
                }
                Some(ty) => ty,
                None => ds.program.types.intern(Ty::Unknown),
            };
            values[slot] = Some(ty);
        }
        let impl_span = ds.span(job.decl);
        for (slot, value) in values.iter().enumerate() {
            if value.is_none() {
                let name = ds.program.symbols[names[slot].index()].clone();
                let trait_name = ds.program.defs[trait_def.index()].name.clone();
                ds.diags.push(
                    Diagnostic::new(
                        Code::MissingAssocType,
                        format!("this implementation does not give `{name}`, which `{trait_name}` declares"),
                    )
                    .with_primary(impl_span, "the trait's associated type is missing here"),
                );
            }
        }
        ds.program.impl_assoc.insert(job.def, values);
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

/// Creates the head of the implementations for `Int`, once: a data definition with no constructors,
/// which implementations are keyed by, as [`iona_core::Program::int_head`] describes.
fn ensure_int_head(ds: &mut Ds<'_>, span: Span) {
    if ds.program.int_head.is_none() {
        let head = ds.new_def("Int", span, DefKind::Data { ctors: Vec::new() });
        ds.program.int_head = Some(head);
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
    let mut ty = if ds.program.is_int_head(head) {
        ds.program.types.intern(Ty::Int)
    } else {
        ds.program.types.intern(Ty::Data(head))
    };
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
        if slots[slot].is_none() && !ds.defaults.contains(&method) {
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
            self_ty,
            methods,
            ..
        } = ds.program.defs[job.def.index()].kind.clone()
        else {
            continue;
        };
        let required = match &ds.program.defs[trait_def.index()].kind {
            DefKind::Trait { methods } => methods.clone(),
            _ => continue,
        };
        let head_ty = self_ty;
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
    let (Some((want, want_ret)), Some((got, got_ret))) = (
        signature_of(&ds.program.defs[declared.index()].kind),
        signature_of(&ds.program.defs[method.index()].kind),
    ) else {
        return None;
    };
    let (want, got) = (want.to_vec(), got.to_vec());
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
    // A projection with no type is reported where it is declared: the signatures are not compared.
    for (w, g) in want.iter().zip(got.iter()) {
        let expected =
            w.ty.map_or(Some(None), |t| normal_at(ds, t, self_ty).map(Some))?;
        let actual = g.ty.map_or(Some(None), |t| normalized(ds, t).map(Some))?;
        if expected != actual {
            return Some(mismatch("a parameter has a different type"));
        }
    }
    let expected_ret = want_ret.map_or(Some(None), |t| normal_at(ds, t, self_ty).map(Some))?;
    let actual_ret = got_ret.map_or(Some(None), |t| normalized(ds, t).map(Some))?;
    if expected_ret != actual_ret {
        return Some(mismatch("the result has a different type"));
    }
    None
}

/// The trait's type with `Self` replaced by `self_ty`, and its projections read where the
/// implementations give them. A projection that does not normalize has an error reported where it is
/// written, so it is left as it is.
fn normal_at(ds: &mut Ds<'_>, ty: TypeId, self_ty: TypeId) -> Option<TypeId> {
    let substituted = substitute_self(ds, ty, self_ty);
    normalized(ds, substituted)
}

/// The type with its projections of known heads read through the implementations. `None` when a
/// projection has no type, which is reported where it is declared, so no mismatch is.
fn normalized(ds: &mut Ds<'_>, ty: TypeId) -> Option<TypeId> {
    let ty = ds.program.normalize(ty).ok()?;
    if matches!(ds.program.types.get(ty), Ty::Unknown) {
        return None;
    }
    Some(ty)
}

/// The parameters and result of a function or an intrinsic, which both have a signature.
fn signature_of(kind: &DefKind) -> Option<(&[iona_core::Named], Option<TypeId>)> {
    match kind {
        DefKind::Fn { params, ret, .. } | DefKind::Intrinsic { params, ret, .. } => {
            Some((params, *ret))
        }
        _ => None,
    }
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
        Ty::Proj {
            trait_def,
            slot,
            name,
            of,
        } => {
            let of = substitute_self(ds, of, self_ty);
            ds.program.types.intern(Ty::Proj {
                trait_def,
                slot,
                name,
                of,
            })
        }
        _ => ty,
    }
}

/// Reads each trait's supertraits: the `where Self : Trait` constraints on it. A supertrait is a bound
/// of the trait's `Self`, so each of the trait's methods has it too. A bound on a parameter also
/// implies the trait's supertraits, which [`push_bound`] adds once, when the bound is read. A cycle
/// of supertraits is reported where its trait is named, and the edges that close it are dropped.
pub(crate) fn supertraits(ds: &mut Ds<'_>) {
    let jobs = std::mem::take(&mut ds.trait_jobs);
    for job in &jobs {
        ds.module = job.module;
        let Some(where_node) = ds.child(job.decl, NodeKind::Where) else {
            continue;
        };
        for constraint in ds.kids(where_node) {
            if ds.kind(constraint) != NodeKind::ConstraintBound {
                let span = ds.span(constraint);
                ds.unsupported(
                    span,
                    "a where clause on a trait other than a supertrait",
                    "15",
                );
                continue;
            }
            let kids = ds.kids(constraint);
            let Some((&subject, bounds)) = kids.split_first() else {
                continue;
            };
            if ds.text(subject_name(ds, subject)) != "Self" {
                let span = ds.span(subject);
                ds.unsupported(span, "a bound on a type other than `Self` in a trait", "15");
                continue;
            }
            for bound in bounds {
                let Some(name) = last_name(ds, *bound) else {
                    continue;
                };
                let name_span = ds.span(name);
                let text = ds.text(name).to_string();
                match ds.res_of(name) {
                    Res::Def(rdef) if ds.rdef_kind(rdef) == RKind::Trait => {
                        if let Some(super_def) = ds.core_of(rdef) {
                            ds.program.defs[job.def.index()].bounds.push(Bound {
                                param: 0,
                                trait_def: super_def,
                                span: name_span,
                            });
                        }
                    }
                    _ => ds.diags.push(
                        Diagnostic::new(Code::UnknownTrait, format!("`{text}` is not a trait"))
                            .with_primary(name_span, "no trait of this name is in scope"),
                    ),
                }
            }
        }
    }
    break_cycles(ds, &jobs);
    for job in &jobs {
        let supers: Vec<Bound> = ds.program.defs[job.def.index()].bounds.clone();
        let methods = match &ds.program.defs[job.def.index()].kind {
            DefKind::Trait { methods } => methods.clone(),
            _ => continue,
        };
        for method in methods {
            for sup in &supers {
                push_bound(ds, method, 0, sup.trait_def, sup.span);
            }
        }
    }
    ds.trait_jobs = jobs;
}

/// Drops each supertrait edge that closes a cycle: one between two traits of the same strongly
/// connected component, including a trait that is its own supertrait. Each trait on a cycle is
/// reported once, where it is declared.
fn break_cycles(ds: &mut Ds<'_>, jobs: &[TraitJob]) {
    let count = ds.program.defs.len();
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); count];
    for job in jobs {
        for bound in &ds.program.defs[job.def.index()].bounds {
            edges[job.def.index()].push(bound.trait_def.index());
        }
    }
    let component = iona_base::scc::components(&edges);
    for job in jobs {
        let def = job.def.index();
        let on_cycle = |other: DefId| {
            component[other.index()] == component[def]
                && (other.index() != def || edges[def].contains(&def))
        };
        let supers = ds.program.defs[def].bounds.clone();
        if !supers.iter().any(|b| on_cycle(b.trait_def)) {
            continue;
        }
        let name = ds.program.defs[def].name.clone();
        let span = ds.program.defs[def].span;
        ds.diags.push(
            Diagnostic::new(
                Code::SupertraitCycle,
                format!("`{name}` is its own supertrait, through a chain of supertraits"),
            )
            .with_primary(span, "this trait"),
        );
        ds.program.defs[def]
            .bounds
            .retain(|b| !on_cycle(b.trait_def));
    }
}

/// Adds the bound `param : trait_def`, and the bounds that the trait's supertraits imply, to a
/// definition, each once. Supertraits are followed transitively, so the bounds are the trait's
/// closure under its supertraits.
fn push_bound(ds: &mut Ds<'_>, def: DefId, param: u32, trait_def: DefId, span: Span) {
    // The bounds already held on the parameter are looked up in a set, so that each supertrait is
    // visited once, and the work is linear in the size of the closure. A search of the list for
    // each visit made a chain of supertraits cubic.
    let mut held: HashSet<DefId> = ds.program.defs[def.index()]
        .bounds
        .iter()
        .filter(|b| b.param == param)
        .map(|b| b.trait_def)
        .collect();
    let mut todo = vec![trait_def];
    while let Some(next) = todo.pop() {
        if !held.insert(next) {
            continue;
        }
        ds.program.defs[def.index()].bounds.push(Bound {
            param,
            trait_def: next,
            span,
        });
        todo.extend(
            ds.program.defs[next.index()]
                .bounds
                .iter()
                .filter(|b| b.param == 0)
                .map(|b| b.trait_def),
        );
    }
}

/// Adds one bound of a `where` constraint, `T : Trait + Other`, to the definition it constrains.
pub(crate) fn add_bounds(ds: &mut Ds<'_>, constraint: usize, def: DefId) {
    let kids = ds.kids(constraint);
    let Some((&subject, bounds)) = kids.split_first() else {
        return;
    };
    // A projection is not a parameter, so a bound on one is not supported yet: it would be an
    // ordinary goal on the projected type.
    if names_in(ds, subject) > 1 {
        let span = ds.span(subject);
        ds.unsupported(span, "a bound on an associated type", "15");
        return;
    }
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
                    if let Some(subject) = subject_def {
                        ds.param_bounds.entry(subject).or_default().push(trait_def);
                    }
                    push_bound(ds, def, param, trait_def, name_span);
                }
            }
            _ if iona_core::CapBound::from_name(&text).is_some() => {
                let bound = iona_core::CapBound::from_name(&text).expect("checked is_some");
                ds.program.defs[def.index()]
                    .cap_bounds
                    .push((param, bound, name_span));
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

/// The number of names in a node's subtree.
fn names_in(ds: &Ds<'_>, node: usize) -> usize {
    let mut count = 0;
    let mut stack = vec![node];
    while let Some(next) = stack.pop() {
        if ds.kind(next) == NodeKind::Name {
            count += 1;
        }
        stack.extend(ds.kids(next));
    }
    count
}

/// The name a type node is written with, which is its last name.
fn subject_name(ds: &Ds<'_>, node: usize) -> usize {
    last_name(ds, node).unwrap_or(node)
}
