//! Imports. `import a.b` binds the qualifier `b` (or `as q`) to the module, in the value namespace.
//! `with x, T as U` binds each name the module exports under that name (or the new one), in the
//! namespace it is exported in. A name bound by `pub import` is also exported, so a module that
//! imports this one sees it. The exports of a module are computed once its scope is complete.
//!
//! Decided here: qualifiers and renames; a `with` name the module does not export (a private one
//! is a `private-access`, a missing one an `unknown-name`); `pub import` without a list; and the
//! duplicate bindings a second import or declaration of a name would make. A missing module binds
//! its names to an `Error` definition, so their uses are not reported again.

use std::collections::HashMap;

use iona_base::{Code, Diagnostic};
use iona_syntax::{NodeKind as N, TokenKind};

use crate::collect::insert_binding;
use crate::ids::{Bound, DefId, DefKind, ModId, Ns, Res, Slots, Sym, closest};
use crate::{ModState, Mx, New};

/// Binds the qualifiers and names of every import of the module.
pub(crate) fn process(mx: &mut Mx<'_, '_>) {
    let info = mx.info;
    let tree = &info.parsed.tree;
    let Some(root) = tree.root() else { return };
    for node in tree.children(root) {
        if tree.kinds[node] == N::Import {
            import_one(mx, node);
        }
    }
}

fn import_one(mx: &mut Mx<'_, '_>, node: usize) {
    let is_pub = mx.has_kw(node, TokenKind::Pub);
    let kids = mx.kids(node);
    let Some(path) = kids.iter().copied().find(|&k| mx.kind(k) == N::Path) else {
        return;
    };
    let segments: Vec<usize> = mx
        .kids(path)
        .into_iter()
        .filter(|&k| mx.kind(k) == N::Name)
        .collect();
    let Some(&last) = segments.last() else { return };
    let qualifier = mx
        .child(node, N::ImportAs)
        .and_then(|alias| mx.child(alias, N::Name))
        .unwrap_or(last);
    let target = mx.st.imports.get(&(node as u32)).copied().flatten();
    let qualifier_sym = mx.intern(mx.text(qualifier));
    let qualifier_span = mx.span(qualifier);
    let qualifier_def = match target {
        Some(t) => mx.cx.mods[t.index()].def,
        None => error_def(mx, qualifier_sym, qualifier_span),
    };
    mx.set(qualifier, Res::Def(qualifier_def));
    let with = mx.child(node, N::ImportWith);
    if is_pub && with.is_none() {
        mx.cx.diags.push(
            Diagnostic::new(
                Code::PubImportNeedsList,
                "a `pub import` must say which names it re-exports",
            )
            .with_primary(mx.span(node), "re-exported without a `with` list")
            .with_help("write `pub import a.b with name, Other`"),
        );
    }
    insert_binding(
        mx,
        None,
        Ns::Value,
        qualifier_sym,
        Bound {
            def: qualifier_def,
            span: qualifier_span,
            exported: false,
        },
    );
    if let Some(list) = with {
        for renamed in mx.kids(list) {
            if mx.kind(renamed) == N::Renamed {
                bind_renamed(mx, renamed, target, is_pub);
            }
        }
    }
}

/// Binds one `name [as new]` of a `with` list.
fn bind_renamed(mx: &mut Mx<'_, '_>, renamed: usize, target: Option<ModId>, is_pub: bool) {
    let names: Vec<usize> = mx
        .kids(renamed)
        .into_iter()
        .filter(|&k| mx.kind(k) == N::Name)
        .collect();
    let Some(&source) = names.first() else { return };
    let bind_node = names.get(1).copied().unwrap_or(source);
    let source_text = mx.text(source);
    let source_sym = mx.intern(source_text);
    let source_span = mx.span(source);
    let bind_sym = mx.intern(mx.text(bind_node));
    let bind_span = mx.span(bind_node);
    let ns = if source_text.starts_with(|c: char| c.is_ascii_uppercase()) {
        Ns::Type
    } else {
        Ns::Value
    };
    let Some(target) = target else {
        let def = error_def(mx, bind_sym, bind_span);
        mx.set(source, Res::Def(def));
        mx.set(bind_node, Res::Def(def));
        insert_binding(
            mx,
            None,
            ns,
            bind_sym,
            Bound {
                def,
                span: bind_span,
                exported: false,
            },
        );
        return;
    };
    let (value, ty) = exported_pair(mx, target, source_sym);
    let ctors = exported_ctors(mx, target, source_sym);
    if value.is_none() && ty.is_none() {
        let private = private_def(mx, target, source_sym);
        let qualifier = mx.module_name_of(target).to_string();
        match private {
            Some(def) => {
                let text = mx.text(source).to_string();
                mx.private(source_span, &text, def);
            }
            None => {
                let text = mx.text(source).to_string();
                let suggestion = suggest_export(mx, target, &text, ns);
                let mut diagnostic = Diagnostic::new(
                    Code::UnknownName,
                    format!("module `{qualifier}` has no name `{text}`"),
                )
                .with_primary(source_span, "not exported by this module");
                if let Some(s) = suggestion {
                    diagnostic = diagnostic
                        .with_help(format!("did you mean `{s}`?"))
                        .with_fix(
                            iona_base::Fix::new(
                                format!("change to `{s}`"),
                                iona_base::Applicability::Unsure,
                            )
                            .with_edit(source_span, s),
                        );
                }
                mx.cx.diags.push(diagnostic);
            }
        }
        let def = error_def(mx, bind_sym, bind_span);
        mx.set(source, Res::Def(def));
        mx.set(bind_node, Res::Def(def));
        insert_binding(
            mx,
            None,
            ns,
            bind_sym,
            Bound {
                def,
                span: bind_span,
                exported: false,
            },
        );
        return;
    }
    let first = value.or(ty).map(|b| b.def);
    // Every exported constructor of the name comes with it, when constructors share the name.
    let values: Vec<Bound> = if ctors.is_empty() {
        value.into_iter().collect()
    } else {
        ctors
    };
    for b in values {
        insert_binding(
            mx,
            None,
            Ns::Value,
            bind_sym,
            Bound {
                def: b.def,
                span: bind_span,
                exported: is_pub,
            },
        );
    }
    if let Some(b) = ty {
        insert_binding(
            mx,
            None,
            Ns::Type,
            bind_sym,
            Bound {
                def: b.def,
                span: bind_span,
                exported: is_pub,
            },
        );
    }
    if let Some(first) = first {
        mx.set(source, Res::Def(first));
        mx.set(bind_node, Res::Def(first));
    }
}

/// The public bindings of a name in a module, by namespace.
fn exported_pair(mx: &Mx<'_, '_>, target: ModId, name: Sym) -> (Option<Bound>, Option<Bound>) {
    match mx.cx.states[target.index()].exports.get(&name) {
        Some(slots) => (slots.value, slots.ty),
        None => (None, None),
    }
}

/// The exported constructors of a name in a module, when two or more of them share it.
fn exported_ctors(mx: &Mx<'_, '_>, target: ModId, name: Sym) -> Vec<Bound> {
    match mx.cx.states[target.index()].exports.get(&name) {
        Some(slots) if slots.ctors.len() >= 2 => slots.ctors.clone(),
        _ => Vec::new(),
    }
}

/// The definition of a name the module declares but does not export, if it has one.
fn private_def(mx: &Mx<'_, '_>, target: ModId, name: Sym) -> Option<DefId> {
    let slots = mx.cx.states[target.index()].scope.get(&name)?;
    slots.value.or(slots.ty).map(|b| b.def)
}

/// The exported name closest to `text` in the namespace, if one is close enough. Computed only
/// while the suggestion budget lasts.
fn suggest_export(mx: &mut Mx<'_, '_>, target: ModId, text: &str, ns: Ns) -> Option<String> {
    if mx.cx.budget == 0 {
        return None;
    }
    mx.cx.budget -= 1;
    let exports: &HashMap<Sym, Slots> = &mx.cx.states[target.index()].exports;
    let candidates: Vec<&str> = exports
        .iter()
        .filter(|(_, slots)| match ns {
            Ns::Value => slots.value.is_some(),
            Ns::Type => slots.ty.is_some(),
        })
        .map(|(sym, _)| mx.cx.names.get(*sym))
        .collect();
    closest(text, candidates.into_iter()).map(str::to_string)
}

/// The definition an unreadable or missing import binds its names to.
fn error_def(mx: &mut Mx<'_, '_>, name: Sym, span: iona_base::Span) -> DefId {
    mx.add_def(New {
        kind: DefKind::Error,
        name,
        span,
        public: false,
        opaque: false,
        parent: None,
    })
}

/// Computes the module's exports: the bindings of its scope that are public.
pub(crate) fn exports(st: &mut ModState) {
    let mut table: HashMap<Sym, Slots> = HashMap::new();
    for (&sym, slots) in &st.scope {
        let ctors: Vec<Bound> = slots.ctors.iter().copied().filter(|b| b.exported).collect();
        let value = match ctors.first() {
            Some(first) => Some(*first),
            None => slots.value.filter(|b| b.exported),
        };
        let ty = slots.ty.filter(|b| b.exported);
        if value.is_some() || ty.is_some() {
            table.insert(sym, Slots { value, ty, ctors });
        }
    }
    st.exports = table;
}
