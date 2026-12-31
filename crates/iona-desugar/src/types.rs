//! Written types: `Int`, data types, `view T`, `edit T`, `Self`, `()`, and the aliases of these.
//! Anything else is a construct the compiler does not implement yet.

use std::collections::HashSet;

use iona_base::{Code, Diagnostic};
use iona_core::{DefId, DefKind, Lang, RefMode, Ty, TypeId};
use iona_resolve::{DefId as RDefId, DefKind as RKind, Res};
use iona_syntax::{NodeKind, TokenKind};

use crate::Ds;

/// Translates the type written at `node` of the current module. `None` means the type has an
/// error, which is already reported, or is a construct that is not supported yet.
///
/// The loop follows aliases and the `view` and `edit` wrappers without recursion, so a long chain
/// of aliases costs heap, not stack. A cycle of aliases is reported where it closes.
pub(crate) fn translate(ds: &mut Ds<'_>, node: usize) -> Option<TypeId> {
    // Following an alias switches the module, which is restored for the caller.
    let saved = ds.module;
    let result = translate_in(ds, node);
    ds.module = saved;
    result
}

/// The type a type parameter's name stands for: a parameter, or in a trait `Self` (its parameter 0), and
/// in an implementation `Self` (its head at its own parameters).
fn param_type(ds: &mut Ds<'_>, def: RDefId, last: usize) -> Option<TypeId> {
    // A trait's `Self` is its parameter 0; an implementation's `Self` is its head type.
    if let Some(parent) = ds.res.def(def).parent {
        match ds.rdef_kind(parent) {
            RKind::Trait => {
                let name = ds.symbol("Self");
                return Some(ds.program.types.intern(Ty::Param { index: 0, name }));
            }
            // An implementation's `Self` is its head at its own parameters, whole.
            RKind::Impl => return ds.impl_heads.get(&parent).copied(),
            _ => {}
        }
    }
    let &index = ds.tparams.get(&def)?;
    let text = ds.text(last);
    let name = ds.symbol(text);
    Some(ds.program.types.intern(Ty::Param { index, name }))
}

/// Whether a name at the head of a path names a module, whose members are the rest of the path.
fn is_module(ds: &Ds<'_>, name: usize) -> bool {
    matches!(ds.res_of(name), Res::Def(def) if ds.rdef_kind(def) == RKind::Module)
}

/// A projection `S.Item` in a type: the associated type `Item` of a trait that bounds `S`, or of a
/// trait `S`'s data type is implemented for. A trait's `Self` is bounded by the trait itself, and an
/// implementation's `Self` by the implementation's trait. The bounds are those written, with their
/// supertraits. A projection with arguments, or of a more-than-two-name path, is not supported yet.
fn projection(ds: &mut Ds<'_>, names: &[usize], has_args: bool) -> Option<TypeId> {
    let (&head, &last) = (names.first()?, names.last()?);
    if names.len() != 2 || has_args {
        let span = ds.span(last);
        ds.unsupported(
            span,
            "a projection of a path of more than one associated type",
            "15",
        );
        return None;
    }
    let text = ds.text(last);
    let name = ds.symbol(text);
    let (of, direct): (TypeId, Vec<DefId>) = match ds.res_of(head) {
        Res::Def(def) if ds.rdef_kind(def) == RKind::TypeParam => {
            let of = param_type(ds, def, head)?;
            let parent = ds.res.def(def).parent;
            let direct = match parent.map(|p| ds.rdef_kind(p)) {
                Some(RKind::Trait) => ds.core_of(parent?).into_iter().collect(),
                Some(RKind::Impl) => match ds
                    .core_of(parent?)
                    .map(|i| &ds.program.defs[i.index()].kind)
                {
                    Some(DefKind::Impl { trait_def, .. }) => vec![*trait_def],
                    _ => Vec::new(),
                },
                _ => ds.param_bounds.get(&def).cloned().unwrap_or_default(),
            };
            (of, direct)
        }
        Res::Def(def) if matches!(ds.rdef_kind(def), RKind::Type | RKind::DistinctType) => {
            let data = ds.core_of(def)?;
            if !ds.program.defs[data.index()].params.is_empty() {
                let span = ds.span(head);
                ds.unsupported(span, "a projection of a generic data type", "15");
                return None;
            }
            let of = ds.program.types.intern(Ty::Data(data));
            let direct = ds
                .program
                .impls_of
                .get(&data)
                .into_iter()
                .flatten()
                .filter_map(|&i| match &ds.program.defs[i.index()].kind {
                    DefKind::Impl { trait_def, .. } => Some(*trait_def),
                    _ => None,
                })
                .collect();
            (of, direct)
        }
        _ => {
            let span = ds.span(head);
            ds.unsupported(span, "a projection of this name", "15");
            return None;
        }
    };
    // The traits to search: the direct ones and their supertraits, each once.
    let mut seen: HashSet<DefId> = HashSet::new();
    let mut todo = direct;
    let mut found: Vec<(DefId, u32)> = Vec::new();
    while let Some(trait_def) = todo.pop() {
        if !seen.insert(trait_def) {
            continue;
        }
        if let Some(slot) = ds.program.assoc_slot(trait_def, name) {
            found.push((trait_def, slot));
        }
        todo.extend(
            ds.program.defs[trait_def.index()]
                .bounds
                .iter()
                .filter(|b| b.param == 0)
                .map(|b| b.trait_def),
        );
    }
    let span = ds.span(last);
    match found[..] {
        [(trait_def, slot)] => Some(ds.program.types.intern(Ty::Proj {
            trait_def,
            slot,
            name,
            of,
        })),
        [] => {
            ds.diags.push(
                Diagnostic::new(
                    Code::UnknownAssocType,
                    format!("no trait that bounds `{text}`'s type declares `{text}`"),
                )
                .with_primary(span, "no associated type of this name"),
            );
            None
        }
        _ => {
            ds.diags.push(
                Diagnostic::new(
                    Code::UnknownAssocType,
                    format!("two traits that bound this type both declare `{text}`"),
                )
                .with_primary(span, "this projection is ambiguous"),
            );
            None
        }
    }
}

fn translate_in(ds: &mut Ds<'_>, node: usize) -> Option<TypeId> {
    let mut modes: Vec<RefMode> = Vec::new();
    let mut node = node;
    let mut steps = 0usize;
    // An error union is written only in the error position of `Result`; an alias that names one
    // keeps the position it is written in.
    let error_position = std::mem::take(&mut ds.union_here);
    // A reference is a sum's argument only in a return type, and only in the type named at its top.
    let ret_sum = std::mem::take(&mut ds.ret_sum);
    let base = loop {
        match ds.kind(node) {
            NodeKind::TyRef => {
                let mode = match ds.token_kind(node) {
                    TokenKind::View => RefMode::View,
                    _ => RefMode::Mut,
                };
                modes.push(mode);
                node = *ds.kids(node).last()?;
            }
            NodeKind::Unit => break ds.k().unit,
            NodeKind::Path => {
                let names = named_children(ds, node);
                let &last = names.last()?;
                // A projection `S.Item` names a type of its type's bound, and a module's member is a
                // path of names too, which the resolver has already resolved.
                if names.len() > 1 && !is_module(ds, names[0]) {
                    break projection(ds, &names, ds.child(node, NodeKind::TypeArgs).is_some())?;
                }
                let def = match ds.res_of(last) {
                    Res::Def(def) => def,
                    _ => return None,
                };
                let args = ds.child(node, NodeKind::TypeArgs);
                if Some(def) == ds.res.int {
                    if args.is_some() {
                        let span = ds.span(last);
                        ds.unsupported(span, "a type argument of `Int`", "14");
                        return None;
                    }
                    break ds.k().int;
                }
                match ds.rdef_kind(def) {
                    RKind::Type | RKind::DistinctType => match ds.core_of(def) {
                        // `Self` in a type body is the type itself, applied to its own parameters.
                        Some(data) if args.is_none() && ds.text(last) == "Self" => {
                            break self_applied(ds, data);
                        }
                        Some(data) => {
                            ds.ret_sum = ret_sum && modes.is_empty();
                            break applied(ds, data, last, args)?;
                        }
                        None => {
                            let span = ds.span(last);
                            ds.unsupported(span, "a generic type", "14");
                            return None;
                        }
                    },
                    RKind::TypeParam => {
                        if args.is_some() {
                            let span = ds.span(last);
                            ds.unsupported(span, "a type argument of a type parameter", "15");
                            return None;
                        }
                        break param_type(ds, def, last)?;
                    }
                    RKind::Alias => {
                        if args.is_some() {
                            let span = ds.span(last);
                            ds.unsupported(span, "a generic type alias", "14");
                            return None;
                        }
                        steps += 1;
                        if steps > ds.res.defs.len() {
                            let span = ds.span(last);
                            ds.diags.push(
                                Diagnostic::new(
                                    Code::TypeMismatch,
                                    "a type alias refers to itself",
                                )
                                .with_primary(span, "this alias is part of a cycle"),
                            );
                            return None;
                        }
                        let &(module, decl) = ds.aliases.get(&def)?;
                        ds.module = module;
                        node = alias_body(ds, decl)?;
                        // Preserves the caller's `error_position` so error-union aliases compose.
                    }
                    RKind::Trait => {
                        let span = ds.span(last);
                        ds.unsupported(span, "a trait used as a type", "15");
                        return None;
                    }
                    RKind::Session => {
                        let sid = crate::sessions::resolve_session(ds, def)?;
                        break ds.program.types.intern(Ty::Session(sid));
                    }
                    RKind::Error => return None,
                    _ => {
                        let span = ds.span(last);
                        ds.diags.push(
                            Diagnostic::new(Code::TypeMismatch, "this name is not a type")
                                .with_primary(span, "a type is expected here"),
                        );
                        return None;
                    }
                }
            }
            NodeKind::TyUnion => {
                if !error_position {
                    let span = ds.span(node);
                    ds.diags.push(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            "an error union is written where no union is allowed",
                        )
                        .with_primary(span, "this union is not allowed here")
                        .with_help(
                            "an error union `A | B` may be the second argument of `Result`, as in `Result[T, A | B]`, a parameter type or a result type; a field, a type argument and an alias may not name one",
                        ),
                    );
                    return None;
                }
                break union(ds, node)?;
            }
            NodeKind::TyFn => {
                let mut once = false;
                let mut type_kids = Vec::new();
                let mut row_node = None;
                for child in ds.kids(node) {
                    match ds.kind(child) {
                        NodeKind::Kw if ds.text(child) == "once" => once = true,
                        NodeKind::Kw => {}
                        NodeKind::Effects => {
                            if let Some(row) = ds.child(child, NodeKind::Row) {
                                row_node = Some(row);
                            }
                        }
                        _ => type_kids.push(child),
                    }
                }
                let (&ret_node, param_nodes) = type_kids.split_last()?;
                let mut params = Vec::with_capacity(param_nodes.len());
                for &p in param_nodes {
                    params.push(translate(ds, p)?);
                }
                let ret = translate(ds, ret_node)?;
                let (atoms, tail) = match row_node {
                    Some(row) if ds.token_kind(row) == iona_syntax::TokenKind::LBrace => {
                        crate::effects::row_of(ds, row)
                    }
                    Some(row) => {
                        let span = ds.span(row);
                        ds.unsupported(span, "a row alias", "16");
                        (Vec::new(), iona_core::RowTail::Closed)
                    }
                    None => (Vec::new(), iona_core::RowTail::Closed),
                };
                let row = ds.program.types.intern_row(atoms, tail);
                break ds.program.types.intern_fn(iona_core::FnSig {
                    params: params.into_boxed_slice(),
                    ret,
                    row,
                    once,
                    partial: false,
                });
            }
            NodeKind::TyTuple => {
                let kids = ds.kids(node);
                let span = ds.span(node);
                let (data, _) = ds.tuple_def(kids.len(), span);
                let mut ty = ds.program.types.intern(Ty::Data(data));
                for kid in kids {
                    let arg = translate(ds, kid)?;
                    ty = ds.program.types.intern(Ty::Apply(ty, arg));
                }
                break ty;
            }
            NodeKind::TyDual => {
                break crate::sessions::lower_dual_type(ds, node)?;
            }
            _ => return None,
        }
    };
    // The modes wrap the base type from the innermost outwards.
    let mut ty = base;
    while let Some(mode) = modes.pop() {
        ty = ds.program.types.intern(Ty::Ref(mode, ty));
    }
    Some(ty)
}

/// The application of a declared data type to the arguments written in `args`, as a spine. The
/// number of arguments must be the type's arity. A reference is not a type argument yet.
/// `Self` inside a type body: the data type applied to its own parameters, so that a method of a
/// generic type sees `Box[A]` where it writes `Self`.
fn self_applied(ds: &mut Ds<'_>, data: iona_core::DefId) -> TypeId {
    let params = ds.program.defs[data.index()].params.clone();
    let mut ty = ds.program.types.intern(Ty::Data(data));
    for (index, name) in params.into_iter().enumerate() {
        let param = ds.program.types.intern(Ty::Param {
            index: index as u32,
            name,
        });
        ty = ds.program.types.intern(Ty::Apply(ty, param));
    }
    ty
}

fn applied(
    ds: &mut Ds<'_>,
    data: iona_core::DefId,
    name: usize,
    args: Option<usize>,
) -> Option<TypeId> {
    let allow_refs = std::mem::take(&mut ds.ret_sum);
    let arity = ds.program.defs[data.index()].arity();
    let written: Vec<usize> = args.map(|a| ds.kids(a)).unwrap_or_default();
    if written.len() != arity {
        let span = ds.span(name);
        let text = ds.text(name);
        let plural = if arity == 1 { "" } else { "s" };
        ds.diags.push(
            Diagnostic::new(
                Code::WrongArgumentCount,
                format!(
                    "`{text}` takes {arity} type argument{plural}, but {} {} written",
                    written.len(),
                    if written.len() == 1 { "is" } else { "are" }
                ),
            )
            .with_primary(span, format!("`{text}` is applied here")),
        );
        return None;
    }
    let mut ty = ds.program.types.intern(Ty::Data(data));
    let result = ds.program.lang.get(Lang::Result);
    for (position, arg) in written.into_iter().enumerate() {
        if ds.kind(arg) == NodeKind::Row {
            let span = ds.span(arg);
            ds.unsupported(span, "a row as a type argument", "16");
            return None;
        }
        // The error argument of `Result` is the one position an error union may occupy.
        ds.union_here = Some(data) == result && position == 1;
        let value = translate(ds, arg)?;
        if !allow_refs && matches!(ds.program.types.get(value), Ty::Ref(..)) {
            let span = ds.span(arg);
            ds.unsupported(span, "a reference as a type argument", "14");
            return None;
        }
        ty = ds.program.types.intern(Ty::Apply(ty, value));
    }
    Some(ty)
}

/// The name nodes among the children of a node, in order.
fn named_children(ds: &Ds<'_>, node: usize) -> Vec<usize> {
    ds.kids(node)
        .into_iter()
        .filter(|&k| ds.kind(k) == NodeKind::Name)
        .collect()
}

/// The type node of an alias declaration, or `None` when it is not a type. An alias with
/// parameters is generic, which is not supported yet.
fn alias_body(ds: &mut Ds<'_>, decl: usize) -> Option<usize> {
    let kids = ds.kids(decl);
    if ds.has_child(decl, NodeKind::Generics) {
        let span = ds.span(decl);
        ds.unsupported(span, "a generic type alias", "14");
        None
    } else {
        let body = kids.iter().copied().find(|&k| {
            !matches!(
                ds.kind(k),
                NodeKind::Kw | NodeKind::Name | NodeKind::Generics
            )
        });
        match body {
            Some(k) if ds.kind(k) != NodeKind::Row => Some(k),
            _ => {
                let span = ds.span(decl);
                ds.diags.push(
                    Diagnostic::new(Code::TypeMismatch, "an effect row is not a type")
                        .with_primary(span, "this alias names a row"),
                );
                None
            }
        }
    }
}

/// The error union written at `node`: its members are data types (or aliases to error unions, which
/// are flattened), and the union is their canonical set (see [`iona_core::Types::union`]).
fn union(ds: &mut Ds<'_>, node: usize) -> Option<TypeId> {
    let mut members: Vec<DefId> = Vec::new();
    for member in ds.kids(node) {
        let span = ds.span(member);
        ds.union_here = true;
        let ty = translate(ds, member)?;
        match ds.program.types.get(ty) {
            Ty::Data(def) if ds.program.defs[def.index()].arity() == 0 => members.push(def),
            Ty::Union(index) => {
                members.extend_from_slice(ds.program.types.union_members(index));
            }
            Ty::Data(_) | Ty::Apply(..) => {
                ds.unsupported(span, "a generic error union member", "14");
                return None;
            }
            _ => {
                ds.diags.push(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        "an error union's member is not a data type",
                    )
                    .with_primary(span, "this member must be a data type")
                    .with_help("a member of `A | B` is a declared data type such as `IoError`"),
                );
                return None;
            }
        }
    }
    Some(ds.program.types.union(&mut members))
}
