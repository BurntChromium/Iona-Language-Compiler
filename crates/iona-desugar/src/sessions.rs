//! Session declarations and session-type lowering (`session Name = ...`, `send`/`recv`/`choose`/`offer`/`dual`/`end`).
//!
//! Lowers parsed `stype` trees into interned [`SessionId`]s on `ds.program.types`, using de Bruijn
//! indices for recursive self-references so `dual(S)` and equality are O(1) structural operations.

use std::collections::{HashMap, HashSet};

use iona_base::{Code, Diagnostic};
use iona_core::{DefKind, SessionId, SessionTy, Ty};
use iona_resolve::{DefId as RDefId, Res};
use iona_syntax::NodeKind;

use crate::{Ds, decls, types};

/// Records a `session Name = stype` declaration so type references can lower it lazily.
pub(crate) fn declare_session(ds: &mut Ds<'_>, decl: usize) {
    let Some(def) = decls::name_def(ds, decl) else {
        return;
    };
    ds.sessions.insert(def, (ds.module, decl));
}

/// Lowers a declared `session` definition to its interned [`SessionId`], memoized in
/// `ds.session_ids` with a cycle guard emitting de Bruijn `SessionTy::Var(depth)`.
pub(crate) fn resolve_session(ds: &mut Ds<'_>, def: RDefId) -> Option<SessionId> {
    if let Some(&cached) = ds.session_ids.get(&def) {
        return Some(cached);
    }
    if let Some(pos) = ds.session_stack.iter().rposition(|&d| d == def) {
        let depth = (ds.session_stack.len() - 1 - pos) as u32;
        return Some(ds.program.types.intern_session(SessionTy::Var(depth)));
    }
    let &(module, decl) = ds.sessions.get(&def)?;
    let prev_mod = ds.module;
    ds.module = module;
    let body = ds.kids(decl).last().copied();
    let lowered = match body {
        Some(body) => {
            ds.session_stack.push(def);
            let out = lower_stype(ds, body);
            ds.session_stack.pop();
            out
        }
        None => None,
    };
    ds.module = prev_mod;

    let mut sid = lowered?;
    // If the body referenced this session recursively, wrap it in `SessionTy::Rec`.
    if contains_var(ds, sid, 0) {
        sid = ds.program.types.intern_session(SessionTy::Rec(sid));
    }
    ds.session_ids.insert(def, sid);
    Some(sid)
}

/// Lowers a surface `stype` node into an interned [`SessionId`].
pub(crate) fn lower_stype(ds: &mut Ds<'_>, node: usize) -> Option<SessionId> {
    let span = ds.span(node);
    match ds.kind(node) {
        NodeKind::Kw if ds.text(node) == "end" => {
            Some(ds.program.types.intern_session(SessionTy::End))
        }
        NodeKind::SStep => {
            let kids = ds.kids(node);
            let kw = *kids.first()?;
            let msg_node = *kids.get(1)?;
            let next_node = *kids.get(2)?;
            let is_send = ds.text(kw) == "send";
            let msg_ty = types::translate(ds, msg_node)?;
            let next = lower_stype(ds, next_node)?;
            let st = if is_send {
                SessionTy::Send(msg_ty, next)
            } else {
                SessionTy::Recv(msg_ty, next)
            };
            Some(ds.program.types.intern_session(st))
        }
        NodeKind::SDual => {
            let kids = ds.kids(node);
            let inner_node = kids.last().copied()?;
            let inner = lower_stype(ds, inner_node)?;
            Some(ds.program.types.dual(inner))
        }
        NodeKind::SChoice => {
            let kids = ds.kids(node);
            let kw = *kids.first()?;
            let is_choose = ds.text(kw) == "choose";
            let enum_path = *kids.get(1)?;
            let enum_last = ds.kids(enum_path).last().copied()?;
            let Res::Def(enum_rdef) = ds.res_of(enum_last) else {
                ds.diags.push(
                    Diagnostic::new(
                        Code::UnknownName,
                        "expected an enum type for session choice",
                    )
                    .with_primary(ds.span(enum_last), "not a declared enum"),
                );
                return None;
            };
            let enum_def = ds.core_of(enum_rdef)?;
            let ctors = match &ds.program.defs[enum_def.index()].kind {
                DefKind::Data { ctors } => ctors.clone(),
                _ => {
                    ds.diags.push(
                        Diagnostic::new(Code::TypeMismatch, "session choice requires an enum type")
                            .with_primary(ds.span(enum_last), "expected a data type"),
                    );
                    return None;
                }
            };
            let ctor_tags: HashMap<String, usize> = ctors
                .iter()
                .enumerate()
                .map(|(idx, c)| (ds.program.defs[c.index()].name.clone(), idx))
                .collect();
            let mut arms = Vec::new();
            let mut seen = vec![false; ctors.len()];
            for &arm in &kids[2..] {
                if ds.kind(arm) != NodeKind::SArm {
                    continue;
                }
                let akids = ds.kids(arm);
                let Some(&label_node) = akids.get(1) else {
                    continue;
                };
                let Some(&next_node) = akids.get(2) else {
                    continue;
                };
                let label_name = ds.text(label_node);
                let Some(&tag) = ctor_tags.get(label_name) else {
                    let label_name = label_name.to_owned();
                    ds.diags.push(
                        Diagnostic::new(
                            Code::UnknownName,
                            format!("unknown session choice label `{label_name}`"),
                        )
                        .with_primary(ds.span(label_node), "not a constructor of this enum"),
                    );
                    return None;
                };
                if seen[tag] {
                    ds.diags.push(
                        Diagnostic::new(
                            Code::DuplicateName,
                            format!("duplicate session choice label `{label_name}`"),
                        )
                        .with_primary(ds.span(label_node), "already handled"),
                    );
                    return None;
                }
                seen[tag] = true;
                let next = lower_stype(ds, next_node)?;
                arms.push((tag as u32, next));
            }
            if !seen.iter().all(|&s| s) {
                ds.diags.push(
                    Diagnostic::new(
                        Code::NonExhaustiveMatch,
                        "session choice does not cover every constructor",
                    )
                    .with_primary(span, "missing label arm"),
                );
                return None;
            }
            let st = if is_choose {
                SessionTy::Choose(enum_def, arms.into_boxed_slice())
            } else {
                SessionTy::Offer(enum_def, arms.into_boxed_slice())
            };
            Some(ds.program.types.intern_session(st))
        }
        NodeKind::Path => {
            let last = ds.kids(node).last().copied()?;
            match ds.res_of(last) {
                Res::Def(rdef) if ds.sessions.contains_key(&rdef) => resolve_session(ds, rdef),
                _ => {
                    ds.diags.push(
                        Diagnostic::new(Code::UnknownName, "expected a session type name")
                            .with_primary(span, "not a declared session"),
                    );
                    None
                }
            }
        }
        _ => {
            ds.diags.push(
                Diagnostic::new(Code::TypeMismatch, "expected a session type")
                    .with_primary(span, "invalid session type"),
            );
            None
        }
    }
}

/// Lowers `dual T` in ordinary type position (`TyDual`).
pub(crate) fn lower_dual_type(ds: &mut Ds<'_>, node: usize) -> Option<iona_core::TypeId> {
    let kids = ds.kids(node);
    let inner_node = kids.last().copied()?;
    let inner_ty = types::translate(ds, inner_node)?;
    match ds.program.types.get(inner_ty) {
        Ty::Session(sid) => {
            let dual_sid = ds.program.types.dual(sid);
            Some(ds.program.types.intern(Ty::Session(dual_sid)))
        }
        _ => {
            ds.diags.push(
                Diagnostic::new(Code::TypeMismatch, "`dual` requires a session type")
                    .with_primary(ds.span(inner_node), "expected a type of kind Session"),
            );
            None
        }
    }
}

fn contains_var(ds: &Ds<'_>, root: SessionId, target: u32) -> bool {
    let mut visited = HashSet::new();
    let mut stack = vec![(root, target)];
    while let Some((sid, depth)) = stack.pop() {
        if !visited.insert((sid, depth)) {
            continue;
        }
        match ds.program.types.session(sid) {
            SessionTy::Var(idx) if *idx == depth => return true,
            SessionTy::Var(_) | SessionTy::End => {}
            SessionTy::Rec(body) => stack.push((*body, depth + 1)),
            SessionTy::Send(_, next) | SessionTy::Recv(_, next) => stack.push((*next, depth)),
            SessionTy::Choose(_, arms) | SessionTy::Offer(_, arms) => {
                for &(_, next) in arms.iter() {
                    stack.push((next, depth));
                }
            }
        }
    }
    false
}
