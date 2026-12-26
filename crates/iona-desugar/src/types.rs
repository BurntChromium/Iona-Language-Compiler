//! Written types: `Int`, data types, `view T`, `edit T`, `Self`, `()`, and the aliases of these.
//! Anything else is a construct the compiler does not implement yet.

use iona_base::{Code, Diagnostic};
use iona_core::{RefMode, Ty, TypeId};
use iona_resolve::{DefKind as RKind, Res};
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

fn translate_in(ds: &mut Ds<'_>, node: usize) -> Option<TypeId> {
    let mut modes: Vec<RefMode> = Vec::new();
    let mut node = node;
    let mut steps = 0usize;
    let base = loop {
        match ds.kind(node) {
            NodeKind::TyRef => {
                let mode = match ds.token_kind(node) {
                    TokenKind::View => RefMode::View,
                    _ => RefMode::Edit,
                };
                modes.push(mode);
                node = *ds.kids(node).last()?;
            }
            NodeKind::Unit => break ds.k().unit,
            NodeKind::Path => {
                let names = named_children(ds, node);
                if ds.has_child(node, NodeKind::TypeArgs) {
                    let span = ds.span(node);
                    ds.unsupported(span, "a generic type", "14");
                    return None;
                }
                let &last = names.last()?;
                let def = match ds.res_of(last) {
                    Res::Def(def) => def,
                    _ => return None,
                };
                if Some(def) == ds.res.int {
                    break ds.k().int;
                }
                match ds.rdef_kind(def) {
                    RKind::Type | RKind::DistinctType => match ds.core_of(def) {
                        Some(data) => break ds.program.types.intern(Ty::Data(data)),
                        None => {
                            // A generic declaration: it has no core definition.
                            let span = ds.span(last);
                            ds.unsupported(span, "a generic type", "14");
                            return None;
                        }
                    },
                    RKind::Alias => {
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
                    }
                    RKind::TypeParam => {
                        let span = ds.span(last);
                        ds.unsupported(span, "a type parameter", "14");
                        return None;
                    }
                    RKind::Trait => {
                        let span = ds.span(last);
                        ds.unsupported(span, "a trait used as a type", "15");
                        return None;
                    }
                    RKind::Session => {
                        let span = ds.span(last);
                        ds.unsupported(span, "a session type", "18");
                        return None;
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
                let span = ds.span(node);
                ds.unsupported(span, "an error union", "14");
                return None;
            }
            NodeKind::TyFn => {
                let span = ds.span(node);
                ds.unsupported(span, "a function type", "10f");
                return None;
            }
            NodeKind::TyTuple => {
                let span = ds.span(node);
                ds.unsupported(span, "a tuple type", "14");
                return None;
            }
            NodeKind::TyDual => {
                let span = ds.span(node);
                ds.unsupported(span, "a session type", "18");
                return None;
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
