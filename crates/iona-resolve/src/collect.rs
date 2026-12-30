//! Declarations. Every declaration of a module becomes a definition: a function, a type (with its
//! constructors and fields), an alias, a session, a trait, a resource, or an impl (whose members
//! are definitions owned by it). A module-level name goes into the module's scope, with the
//! namespace its kind decides. Members go into the member table, keyed by their owner, so that
//! `Type.name` is one lookup.
//!
//! Decided here, as rules a declaration meets on its own:
//! - a `pub` function writes its result type;
//! - a function has no body only in the standard library, or as a trait's required method;
//! - a method may not have the name of a field of its type;
//! - a `lang` marker is only in the standard library, names a known role once, and marks a
//!   declaration of the shape the role needs.
//!
//! A constructor of a sum type shares no name with another type's constructor in the same module
//! unless both are declared in it; a second declaration of a name in one namespace is a
//! `duplicate-name`. Items inside `tests` go into the block's own scope.

use std::collections::HashMap;

use iona_base::{Code, Diagnostic, Span};
use iona_syntax::{NodeKind as N, TokenKind};

use crate::ids::{Bound, DefId, DefKind, Lang, Ns, Res, Sym};
use crate::{Mx, New};

/// Declares every item of the module.
pub(crate) fn collect_module(mx: &mut Mx<'_, '_>) {
    let info = mx.info;
    let tree = &info.parsed.tree;
    let Some(root) = tree.root() else { return };
    for item in tree.children(root) {
        if tree.kinds[item] == N::Item {
            collect_item(mx, item, None);
        }
    }
}

/// Declares one item. `tests` is the `tests` block the item is in, if any.
fn collect_item(mx: &mut Mx<'_, '_>, item: usize, tests: Option<usize>) {
    let info = mx.info;
    let tree = &info.parsed.tree;
    let mut public = false;
    let mut opaque = false;
    let mut lang = None;
    let mut decl = None;
    for k in tree.children(item) {
        match tree.kinds[k] {
            N::LangItem => lang = Some(k),
            N::Kw => match mx.tok_kind(k) {
                TokenKind::Pub => public = true,
                TokenKind::Opaque => opaque = true,
                _ => {}
            },
            _ => decl = Some(k),
        }
    }
    let Some(decl) = decl else { return };
    if tree.kinds[decl] == N::Tests {
        let index = mx.st.tests.len();
        mx.st.tests.push(HashMap::new());
        mx.st.tests_of.insert(decl as u32, index);
        for k in tree.children(decl) {
            if tree.kinds[k] == N::Item {
                collect_item(mx, k, Some(index));
            }
        }
        return;
    }

    let role = match lang {
        None => None,
        Some(lang_node) => lang_role(mx, lang_node),
    };
    let def = match tree.kinds[decl] {
        N::Fn => {
            let def = make_fn(mx, decl, None, public, !info.std);
            if let Some(def) = def {
                declare(mx, tests, def);
            }
            def
        }
        N::TypeDecl | N::Newtype => {
            // The `Never` role has no constructors, so none is declared for it.
            let bare = role == Some(Lang::Never);
            collect_type(mx, decl, public, opaque, tests, bare)
        }
        N::Alias | N::Session => {
            let kind = if tree.kinds[decl] == N::Alias {
                DefKind::Alias
            } else {
                DefKind::Session
            };
            simple_type(mx, decl, kind, public, tests)
        }
        N::Trait => collect_trait(mx, decl, public, tests),
        N::Resource => collect_resource(mx, decl, public, tests),
        N::Impl => collect_impl(mx, decl),
        _ => None,
    };
    if let (Some(role), Some(def)) = (role, def) {
        record_lang(mx, role, def, decl);
    }
}

/// The role a `lang` marker names, if it is valid here. A marker outside the standard library, an
/// unknown role, or one the compiler cannot use, is reported.
fn lang_role(mx: &mut Mx<'_, '_>, lang_node: usize) -> Option<Lang> {
    if !mx.info.std {
        let span = mx.span(lang_node);
        mx.cx.diags.push(
            Diagnostic::new(
                Code::LangOutsideStd,
                "a `lang` marker is written outside the standard library",
            )
            .with_primary(span, "only standard library declarations may be marked"),
        );
        return None;
    }
    let text_node = mx.child(lang_node, N::Str)?;
    let word = mx.text(text_node).trim_matches('"');
    match Lang::from_word(word) {
        Some(role) => Some(role),
        None => {
            let span = mx.span(text_node);
            mx.cx.diags.push(
                Diagnostic::new(
                    Code::LangRoleUnknown,
                    format!("`{word}` is not a lang role the compiler knows"),
                )
                .with_primary(span, "unknown role"),
            );
            None
        }
    }
}

/// Whether the constructors are exactly these, in this order, each positional (not a record
/// constructor) with this number of fields.
fn ctor_shape(mx: &Mx<'_, '_>, ctors: &[usize], expected: &[(&str, usize)]) -> bool {
    let tree = &mx.info.parsed.tree;
    ctors.len() == expected.len()
        && ctors.iter().zip(expected).all(|(&c, &(name, fields))| {
            let names_it = tree.kinds[c] == N::Ctor
                && mx.child(c, N::Name).is_some_and(|n| mx.text(n) == name);
            let arity = tree
                .children(c)
                .into_iter()
                .filter(|&k| !matches!(tree.kinds[k], N::Kw | N::Name))
                .count();
            names_it && arity == fields
        })
}

/// Records the declaration a role marks, once per role, and checks its shape.
fn record_lang(mx: &mut Mx<'_, '_>, role: Lang, def: DefId, decl: usize) {
    let name_span = mx.cx.defs[def.0 as usize].span;
    if let Some(first) = mx.cx.lang[role as usize] {
        let first_span = mx.cx.defs[first.0 as usize].span;
        mx.cx.diags.push(
            Diagnostic::new(
                Code::LangRoleDuplicate,
                format!("two declarations are marked `lang \"{}\"`", role.word()),
            )
            .with_primary(name_span, "marked again here")
            .with_secondary(first_span, "first marked here"),
        );
        return;
    }
    mx.cx.lang[role as usize] = Some(def);
    let tree = &mx.info.parsed.tree;
    let is_type = tree.kinds[decl] == N::TypeDecl;
    let ctors: Vec<usize> = tree
        .children(decl)
        .into_iter()
        .filter(|&k| matches!(tree.kinds[k], N::Ctor | N::CtorRecord))
        .collect();
    let has_fields = tree
        .children(decl)
        .into_iter()
        .any(|k| tree.kinds[k] == N::Field);
    // An operator's family is a trait; the other roles are types of their own shape.
    let shape_ok = match role {
        Lang::Eq
        | Lang::Ord
        | Lang::Add
        | Lang::Sub
        | Lang::Mul
        | Lang::Div
        | Lang::Rem
        | Lang::Neg
        | Lang::Index => tree.kinds[decl] == N::Trait,
        // A literal's buffer is built by these three functions, which are declarations of their own.
        Lang::StringNew | Lang::StringPush | Lang::StringFinish => tree.kinds[decl] == N::Fn,
        _ => {
            is_type
                && match role {
                    Lang::Bool => {
                        let names: Vec<&str> = ctors
                            .iter()
                            .filter_map(|&c| mx.child(c, N::Name))
                            .map(|n| mx.text(n))
                            .collect();
                        names == ["False", "True"] && !has_fields
                    }
                    Lang::Unit => {
                        ctors.is_empty() && !has_fields
                            || (ctors.len() == 1
                                && tree
                                    .children(ctors[0])
                                    .iter()
                                    .all(|&k| matches!(tree.kinds[k], N::Kw | N::Name)))
                    }
                    Lang::Option => {
                        ctor_shape(mx, &ctors, &[("Some", 1), ("None", 0)]) && !has_fields
                    }
                    Lang::Result => ctor_shape(mx, &ctors, &[("Ok", 1), ("Err", 1)]) && !has_fields,
                    Lang::Never | Lang::Buf | Lang::Slice | Lang::Byte | Lang::U64 | Lang::Chan => {
                        ctors.is_empty() && !has_fields
                    }
                    // A string is one record: the bytes it is made of.
                    Lang::String => ctors.is_empty() && has_fields,
                    // A non-zero int wraps one Int field.
                    Lang::NonZeroInt => ctors.is_empty() && has_fields,
                    // A split is one record holding two disjoint slices.
                    Lang::Split => ctors.is_empty() && has_fields,
                    _ => false,
                }
        }
    };
    if !shape_ok {
        mx.cx.diags.push(
            Diagnostic::new(
                Code::LangRoleShape,
                format!(
                    "the declaration marked `lang \"{}\"` does not have the shape its role needs",
                    role.word()
                ),
            )
            .with_primary(name_span, "wrong shape for this role"),
        );
    }
}

/// A function: its definition, its node's res, and its signature rules. `public` is the
/// function's own `pub`. A body is required unless `body_required` is false, and never in the
/// standard library.
pub(crate) fn make_fn(
    mx: &mut Mx<'_, '_>,
    decl: usize,
    parent: Option<DefId>,
    public: bool,
    body_required: bool,
) -> Option<DefId> {
    let name = mx.child(decl, N::Name)?;
    let sym = mx.intern(mx.text(name));
    let span = mx.span(name);
    let def = mx.add_def(New {
        kind: DefKind::Function,
        name: sym,
        span,
        public,
        opaque: false,
        parent,
    });
    mx.set(name, Res::Def(def));
    mx.st.node_defs.insert(decl as u32, def);
    if public && mx.child(decl, N::Result).is_none() {
        mx.cx.diags.push(
            Diagnostic::new(
                Code::MissingResultType,
                format!(
                    "the public function `{}` does not write its result type",
                    mx.text(name)
                ),
            )
            .with_primary(span, "public, with no result type")
            .with_help("write the result after the parameters: `-> Type`"),
        );
    }
    if body_required && !mx.info.std && mx.child(decl, N::Body).is_none() {
        mx.cx.diags.push(
            Diagnostic::new(
                Code::MissingBody,
                format!("the function `{}` has no body", mx.text(name)),
            )
            .with_primary(span, "no body")
            .with_help("write the body after `=`, or leave the function out"),
        );
    }
    Some(def)
}

/// A record, a sum or a distinct type, with its constructors, fields and functions.
fn collect_type(
    mx: &mut Mx<'_, '_>,
    decl: usize,
    public: bool,
    opaque: bool,
    tests: Option<usize>,
    bare: bool,
) -> Option<DefId> {
    let name = mx.child(decl, N::Name)?;
    let sym = mx.intern(mx.text(name));
    let span = mx.span(name);
    let newtype = mx.kind(decl) == N::Newtype;
    let def = mx.add_def(New {
        kind: if newtype {
            DefKind::DistinctType
        } else {
            DefKind::Type
        },
        name: sym,
        span,
        public,
        opaque,
        parent: None,
    });
    mx.set(name, Res::Def(def));
    mx.st.node_defs.insert(decl as u32, def);
    declare(mx, tests, def);

    let ctor_public = public && !opaque;
    let kids = mx.kids(decl);
    if bare {
        // A bare type has no constructor and no field: its shape check reports any member.
    } else if newtype {
        constructor(mx, def, sym, span, ctor_public, opaque, false, tests);
        let value = mx.intern("value");
        field_def(mx, def, value, span, ctor_public, opaque);
    } else if kids
        .iter()
        .any(|&k| matches!(mx.kind(k), N::Ctor | N::CtorRecord))
    {
        for &k in &kids {
            match mx.kind(k) {
                N::Ctor => ctor_node(mx, def, k, ctor_public, opaque, tests),
                N::CtorRecord => ctor_node(mx, def, k, ctor_public, opaque, tests),
                _ => {}
            }
        }
    } else {
        constructor(mx, def, sym, span, ctor_public, opaque, false, tests);
        for &k in &kids {
            if mx.kind(k) == N::Field {
                field_node(mx, def, k, ctor_public, opaque);
            }
        }
    }
    for &k in &kids {
        if mx.kind(k) == N::Member {
            let member_public = mx.has_kw(k, TokenKind::Pub);
            if let Some(fn_node) = mx.child(k, N::Fn)
                && let Some(f) = make_fn(mx, fn_node, Some(def), member_public, !mx.info.std)
            {
                add_member(mx, def, f);
            }
        }
    }
    Some(def)
}

/// A constructor named `sym`, owned by `owner`, that is a member of it. `sum` marks a constructor
/// of a sum type, which is set before the name is declared, since that decides whether it may
/// share the name.
#[allow(clippy::too_many_arguments)]
fn constructor(
    mx: &mut Mx<'_, '_>,
    owner: DefId,
    sym: Sym,
    span: Span,
    public: bool,
    opaque: bool,
    sum: bool,
    tests: Option<usize>,
) -> DefId {
    let def = mx.add_def(New {
        kind: DefKind::Constructor,
        name: sym,
        span,
        public,
        opaque,
        parent: Some(owner),
    });
    mx.cx.defs[def.0 as usize].sum_ctor = sum;
    declare(mx, tests, def);
    add_member(mx, owner, def);
    def
}

/// A constructor node: `| Name types` or `| Name { fields }`.
fn ctor_node(
    mx: &mut Mx<'_, '_>,
    owner: DefId,
    node: usize,
    public: bool,
    opaque: bool,
    tests: Option<usize>,
) {
    let Some(name) = mx.child(node, N::Name) else {
        return;
    };
    let sym = mx.intern(mx.text(name));
    let span = mx.span(name);
    let def = constructor(mx, owner, sym, span, public, opaque, true, tests);
    mx.set(name, Res::Def(def));
    if mx.kind(node) == N::CtorRecord {
        for k in mx.kids(node) {
            if mx.kind(k) == N::Field {
                field_node(mx, def, k, public, opaque);
            }
        }
    }
}

/// A field node: `name : type`.
fn field_node(mx: &mut Mx<'_, '_>, owner: DefId, node: usize, public: bool, opaque: bool) {
    let Some(name) = mx.child(node, N::Name) else {
        return;
    };
    let sym = mx.intern(mx.text(name));
    let span = mx.span(name);
    let def = field_def(mx, owner, sym, span, public, opaque);
    mx.set(name, Res::Def(def));
}

/// A field definition, added as a member of `owner`.
fn field_def(
    mx: &mut Mx<'_, '_>,
    owner: DefId,
    sym: Sym,
    span: Span,
    public: bool,
    opaque: bool,
) -> DefId {
    let def = mx.add_def(New {
        kind: DefKind::Field,
        name: sym,
        span,
        public,
        opaque,
        parent: Some(owner),
    });
    add_member(mx, owner, def);
    def
}

/// A declaration with only a name: an alias or a session.
fn simple_type(
    mx: &mut Mx<'_, '_>,
    decl: usize,
    kind: DefKind,
    public: bool,
    tests: Option<usize>,
) -> Option<DefId> {
    let name = mx.child(decl, N::Name)?;
    let sym = mx.intern(mx.text(name));
    let def = mx.add_def(New {
        kind,
        name: sym,
        span: mx.span(name),
        public,
        opaque: false,
        parent: None,
    });
    mx.set(name, Res::Def(def));
    mx.st.node_defs.insert(decl as u32, def);
    declare(mx, tests, def);
    Some(def)
}

/// A trait: its `Self` parameter, and its required or default methods and associated types.
fn collect_trait(
    mx: &mut Mx<'_, '_>,
    decl: usize,
    public: bool,
    tests: Option<usize>,
) -> Option<DefId> {
    let def = simple_type(mx, decl, DefKind::Trait, public, tests)?;
    let self_sym = mx.cx.self_sym;
    let span = mx.span(decl);
    let self_param = mx.add_def(New {
        kind: DefKind::TypeParam,
        name: self_sym,
        span,
        public: false,
        opaque: false,
        parent: Some(def),
    });
    add_member(mx, def, self_param);
    for k in mx.kids(decl) {
        match mx.kind(k) {
            N::Fn => {
                if let Some(f) = make_fn(mx, k, Some(def), public, false) {
                    add_member(mx, def, f);
                }
            }
            N::AssocType => assoc_type(mx, k, def, public),
            _ => {}
        }
    }
    Some(def)
}

/// An associated type, a member of a trait or an impl.
fn assoc_type(mx: &mut Mx<'_, '_>, node: usize, owner: DefId, public: bool) {
    let Some(name) = mx.child(node, N::Name) else {
        return;
    };
    let sym = mx.intern(mx.text(name));
    let def = mx.add_def(New {
        kind: DefKind::AssocType,
        name: sym,
        span: mx.span(name),
        public,
        opaque: false,
        parent: Some(owner),
    });
    mx.set(name, Res::Def(def));
    add_member(mx, owner, def);
}

/// A resource: its operations, which are members of it.
fn collect_resource(
    mx: &mut Mx<'_, '_>,
    decl: usize,
    public: bool,
    tests: Option<usize>,
) -> Option<DefId> {
    let def = simple_type(mx, decl, DefKind::Resource, public, tests)?;
    for k in mx.kids(decl) {
        if mx.kind(k) != N::ResOp {
            continue;
        }
        let Some(name) = mx.child(k, N::Name) else {
            continue;
        };
        let sym = mx.intern(mx.text(name));
        let op = mx.add_def(New {
            kind: DefKind::ResourceOp,
            name: sym,
            span: mx.span(name),
            public,
            opaque: false,
            parent: Some(def),
        });
        mx.set(name, Res::Def(op));
        add_member(mx, def, op);
    }
    Some(def)
}

/// An impl: it declares no name, and its functions and associated types are members of it.
fn collect_impl(mx: &mut Mx<'_, '_>, decl: usize) -> Option<DefId> {
    let span = mx.span(decl);
    let impl_sym = mx.intern("impl");
    let def = mx.add_def(New {
        kind: DefKind::Impl,
        name: impl_sym,
        span,
        public: false,
        opaque: false,
        parent: None,
    });
    mx.st.node_defs.insert(decl as u32, def);
    // The implementation's `Self` is its head type, which desugaring gives it once the head is read.
    let self_sym = mx.cx.self_sym;
    let self_param = mx.add_def(New {
        kind: DefKind::TypeParam,
        name: self_sym,
        span,
        public: false,
        opaque: false,
        parent: Some(def),
    });
    add_member(mx, def, self_param);
    for k in mx.kids(decl) {
        match mx.kind(k) {
            N::Fn => {
                if let Some(f) = make_fn(mx, k, Some(def), false, true) {
                    add_member(mx, def, f);
                }
            }
            N::AssocType => assoc_type(mx, k, def, false),
            _ => {}
        }
    }
    Some(def)
}

/// Adds a definition to the scope of its namespace, or to the block's scope inside `tests`.
pub(crate) fn declare(mx: &mut Mx<'_, '_>, tests: Option<usize>, def: DefId) {
    let d = mx.cx.defs[def.0 as usize];
    let ns = if d.kind.is_type() {
        Ns::Type
    } else {
        Ns::Value
    };
    let exported = d.public && tests.is_none();
    insert_binding(
        mx,
        tests,
        ns,
        d.name,
        Bound {
            def,
            span: d.span,
            exported,
        },
    );
}

/// Binds a name in a namespace of the module's scope (or of a `tests` block's). A second binding
/// of the name in that namespace is a `duplicate-name`, and the first one stays, except that
/// constructors of sum types may share a value name: each one joins [`Slots::ctors`].
pub(crate) fn insert_binding(
    mx: &mut Mx<'_, '_>,
    tests: Option<usize>,
    ns: Ns,
    name: Sym,
    bound: Bound,
) {
    let sum = mx.cx.defs[bound.def.0 as usize].sum_ctor;
    let defs = &mx.cx.defs;
    let table: &mut HashMap<Sym, crate::ids::Slots> = match tests {
        Some(index) => match mx.st.tests.get_mut(index) {
            Some(table) => table,
            None => return,
        },
        None => &mut mx.st.scope,
    };
    let entry = table.entry(name).or_default();
    let first = match ns {
        Ns::Value => entry.value,
        Ns::Type => entry.ty,
    };
    let joins = ns == Ns::Value
        && sum
        && entry.value.is_some_and(|f| defs[f.def.0 as usize].sum_ctor)
        && !entry.ctors.iter().any(|c| c.def == bound.def);
    match (first, ns) {
        (None, Ns::Value) => {
            entry.value = Some(bound);
            if sum {
                entry.ctors.push(bound);
            }
        }
        (None, Ns::Type) => entry.ty = Some(bound),
        (Some(_), _) if joins => entry.ctors.push(bound),
        (Some(first), _) => {
            let text = mx.cx.names.get(name).to_string();
            mx.cx.diags.push(
                Diagnostic::new(
                    Code::DuplicateName,
                    format!("`{text}` is declared or imported more than once"),
                )
                .with_primary(bound.span, format!("`{text}` is bound again here"))
                .with_secondary(first.span, "first bound here"),
            );
        }
    }
}

/// Adds a member of a type, trait, resource or impl. A method with the name of a field is
/// reported as the clash it is; any other repeated name is a duplicate.
fn add_member(mx: &mut Mx<'_, '_>, owner: DefId, def: DefId) {
    let d = mx.cx.defs[def.0 as usize];
    match mx.cx.members.get(&(owner, d.name)).copied() {
        None => {
            mx.cx.members.insert((owner, d.name), def);
        }
        Some(first) => {
            let first_def = mx.cx.defs[first.0 as usize];
            let text = mx.cx.names.get(d.name).to_string();
            let diagnostic = if first_def.kind == DefKind::Field && d.kind == DefKind::Function {
                Diagnostic::new(
                    Code::DuplicateName,
                    format!("the method `{text}` has the name of a field of its type"),
                )
                .with_primary(d.span, "method declared here")
                .with_secondary(first_def.span, "field declared here")
                .with_help("a method and a field of a type need different names")
            } else {
                Diagnostic::new(
                    Code::DuplicateName,
                    format!("`{text}` is declared more than once in this type"),
                )
                .with_primary(d.span, format!("`{text}` is declared again here"))
                .with_secondary(first_def.span, "first declared here")
            };
            mx.cx.diags.push(diagnostic);
        }
    }
}
