//! Declarations, in three passes over the modules. The first creates each definition the core
//! has (data types, constructors, functions and intrinsics) and records the aliases. The second
//! gives each constructor its fields and each function its signature. The third desugars the
//! bodies. Generic declarations have no core definition: the standard library's are skipped
//! silently, and a use of one is reported where it is written.

use std::collections::HashMap;

use iona_base::{Code, Diagnostic, Span};
use iona_core::{Declared, DefId, DefKind, EffectRow, Effects, Named, SymbolId, Unnormalized};
use iona_resolve::{DefId as RDefId, ModId, Res};
use iona_syntax::NodeKind;

use crate::types::translate;
use crate::{CtorJob, DataJob, Ds, FnJob};

/// Pass 1: creates the definitions of every module, and records the aliases.
pub(crate) fn declare(ds: &mut Ds<'_>) {
    let res = ds.res;
    for index in 0..res.modules.len() {
        ds.module = ModId(index as u32);
        let tree = ds.tree();
        let Some(root) = tree.root() else { continue };
        for item in module_items(ds, root) {
            if ds.kind(item) == NodeKind::Test {
                crate::tests::declare(ds, item);
                continue;
            }
            if ds.kind(item) != NodeKind::Item {
                continue;
            }
            let Some(&decl) = ds.kids(item).last() else {
                continue;
            };
            match ds.kind(decl) {
                NodeKind::Fn => declare_fn(ds, decl, &[]),
                NodeKind::TypeDecl | NodeKind::Newtype => declare_type(ds, decl),
                NodeKind::Alias => declare_alias(ds, decl),
                NodeKind::Trait => crate::traits::declare_trait(ds, decl),
                NodeKind::Impl => crate::traits::declare_impl(ds, decl),
                NodeKind::Resource => declare_resource(ds, decl),
                NodeKind::Session => crate::sessions::declare_session(ds, decl),
                _ => {}
            }
        }
    }
}

/// A resource: each operation is a body-less function whose row is its own label, `resource.op`
/// with no index. A call to it therefore performs that label, and a function that calls it must
/// declare a label that covers it. Source may declare resources, unlike intrinsics, which only the
/// standard library may declare.
fn declare_resource(ds: &mut Ds<'_>, decl: usize) {
    let Some(resource_node) = ds.child(decl, NodeKind::Name) else {
        return;
    };
    let resource_span = ds.span(resource_node);
    let resource = ds.symbol(ds.text(resource_node));
    let res_id = ds.program.resources.len() as u32;
    let mut ops = Vec::new();
    let mut op_names: Vec<(String, u32)> = Vec::new();
    let mut commute_nodes = Vec::new();
    let mut index_ty = None;
    let mut index_kind = iona_core::IndexKind::Exact;
    for op in ds.kids(decl) {
        if ds.kind(op) == NodeKind::Commute {
            commute_nodes.push(op);
            continue;
        }
        if ds.kind(op) == NodeKind::ResIndex {
            if let Some(ty_node) = ds
                .kids(op)
                .into_iter()
                .find(|&k| ds.kind(k) != NodeKind::Kw)
            {
                let ty_text = ds.text(ty_node);
                let tail = ty_text.rsplit('.').next().unwrap_or(ty_text).trim();
                index_kind = iona_core::IndexKind::from_type_name(tail);
                if let iona_resolve::Res::Def(rdef) = ds.res_of(ty_node) {
                    index_ty = ds.core.get(rdef.0 as usize).copied().flatten();
                }
            }
            continue;
        }
        if ds.kind(op) != NodeKind::ResOp {
            continue;
        }
        let (Some(rdef), Some(name)) = (name_def(ds, op), ds.child(op, NodeKind::Name)) else {
            continue;
        };
        let text = ds.text(name).to_string();
        let span = ds.span(name);
        let def = ds.new_def(
            &text,
            span,
            DefKind::Fn {
                params: Vec::new().into(),
                ret: None,
                ret_span: span,
                body: None,
            },
        );
        ds.core[rdef.0 as usize] = Some(def);
        let op_idx = ops.len() as u32;
        ops.push(def);
        op_names.push((text.clone(), op_idx));
        ds.program.resource_ops.insert(
            def,
            iona_core::ResourceOpInfo {
                resource: res_id,
                op: op_idx,
            },
        );
        let op_symbol = ds.symbol(&text);
        let label = ds.program.intern_atom(iona_core::Atom {
            resource,
            op: Some(op_symbol),
            index: None,
        });
        let row = EffectRow::from_atoms(vec![label]);
        ds.program.defs[def.index()].effects = Effects {
            declared: Declared::Written(row.clone()),
            row,
        };
        ds.fns.push(FnJob {
            module: ds.module,
            decl: op,
            def,
        });
    }
    let mut commute = Vec::new();
    for cnode in commute_nodes {
        for name_node in ds.kids(cnode) {
            if ds.kind(name_node) != NodeKind::Name {
                continue;
            }
            let op_name = ds.text(name_node);
            if let Some((_, idx)) = op_names.iter().find(|(n, _)| n == op_name) {
                commute.push(*idx);
            } else {
                ds.diags.push(
                    Diagnostic::new(
                        Code::UnknownName,
                        format!(
                            "`commute` names `{op_name}`, which is not an operation of resource `{}`",
                            ds.text(resource_node)
                        ),
                    )
                    .with_primary(ds.span(name_node), "unknown resource operation"),
                );
            }
        }
    }
    commute.sort_unstable();
    commute.dedup();
    ds.program.resources.push(iona_core::ResourceDef {
        name: resource,
        span: resource_span,
        ops,
        index_ty,
        index_kind,
        commute,
    });
    ds.program.resource_of.insert(resource, res_id);
}

/// The items of a module, in source order: its items and its tests, with the items and tests of
/// each `tests` block in place of the block. Each is an `Item` or a `Test`; the keyword leaf of a
/// `tests` block is neither, so the passes skip it.
fn module_items(ds: &Ds<'_>, root: usize) -> Vec<usize> {
    let mut items = Vec::new();
    for kid in ds.kids(root) {
        // A `tests` block is an item whose last child is the block.
        let block = ds.kids(kid).last().copied();
        match block {
            Some(block) if ds.kind(kid) == NodeKind::Item && ds.kind(block) == NodeKind::Tests => {
                items.extend(ds.kids(block));
            }
            _ => items.push(kid),
        }
    }
    items
}

/// The resolver definition a declaration's name refers to.
pub(crate) fn name_def(ds: &Ds<'_>, decl: usize) -> Option<RDefId> {
    let name = ds.child(decl, NodeKind::Name)?;
    match ds.res_of(name) {
        Res::Def(def) => Some(def),
        _ => None,
    }
}

/// Registers the type parameters of a declaration: each one's position in its list, which is the
/// index of [`Ty::Param`] for it. Returns their names, or `None` when one of them is of a kind
/// other than `Type`, which is not supported yet. A declaration with no list has none.
pub(crate) fn register_generics(ds: &mut Ds<'_>, decl: usize) -> Option<Vec<iona_core::SymbolId>> {
    register_generics_after(ds, decl, &[])
}

/// As [`register_generics`], for a method: the type's parameters come first, so that they keep the
/// indices they have in the type, and the method's own follow them. Returns all of them.
fn register_generics_after(
    ds: &mut Ds<'_>,
    decl: usize,
    inherited: &[iona_core::SymbolId],
) -> Option<Vec<iona_core::SymbolId>> {
    let mut names = inherited.to_vec();
    let Some(list) = ds.child(decl, NodeKind::Generics) else {
        return Some(names);
    };
    for param in ds.kids(list) {
        if ds.kind(param) != NodeKind::GParam {
            continue;
        }
        // A parameter's children are its name, then its kind when one is written: `Type` is the
        // only kind a parameter may have, and a kind that is written is spelled out.
        let kids = ds.kids(param);
        let kind_ok = kids
            .iter()
            .skip(1)
            .all(|&k| ds.kind(k) == NodeKind::Name && ds.text(k) == "Type");
        let Some(name) = ds.child(param, NodeKind::Name) else {
            continue;
        };
        if !kind_ok {
            let span = ds.span(param);
            ds.unsupported(span, "a type parameter of a kind other than `Type`", "15");
            return None;
        }
        if let Res::Def(def) = ds.res_of(name) {
            ds.tparams.insert(def, names.len() as u32);
        }
        let text = ds.text(name);
        names.push(ds.symbol(text));
    }
    Some(names)
}

/// Whether the user (not the standard library) is declaring this. A generic declaration of the
/// standard library is generic code the program may use; the user's is recorded as the program's
/// first generic declaration, which the back end does not lower yet.
fn note_generic(ds: &mut Ds<'_>, decl: usize) {
    if !ds.info().std && ds.program.first_generic.is_none() {
        ds.program.first_generic = Some(ds.span(decl));
    }
}

fn declare_alias(ds: &mut Ds<'_>, decl: usize) {
    let Some(def) = name_def(ds, decl) else {
        return;
    };
    ds.aliases.insert(def, (ds.module, decl));
}

fn declare_type(ds: &mut Ds<'_>, decl: usize) {
    let Some(rdef) = name_def(ds, decl) else {
        return;
    };
    let Some(name) = ds.child(decl, NodeKind::Name) else {
        return;
    };
    let text = ds.text(name);
    let span = ds.span(name);
    let Some(params) = register_generics(ds, decl) else {
        return;
    };
    if !params.is_empty() {
        note_generic(ds, decl);
    }
    let data = ds.new_def(text, span, DefKind::Data { ctors: Vec::new() });
    ds.program.defs[data.index()].params = params.clone();
    ds.core[rdef.0 as usize] = Some(data);
    let mut ctors = Vec::new();
    let kids = ds.kids(decl);
    let ctor_nodes: Vec<usize> = kids
        .iter()
        .copied()
        .filter(|&k| matches!(ds.kind(k), NodeKind::Ctor | NodeKind::CtorRecord))
        .collect();
    if ds.res.lang(iona_resolve::Lang::Never) == Some(rdef) {
        // The `Never` role has no constructors.
    } else if ds.kind(decl) == NodeKind::Newtype || ctor_nodes.is_empty() {
        ctors.push(implicit_ctor(ds, rdef, data, decl, text, span, 0));
    } else {
        for (index, node) in ctor_nodes.into_iter().enumerate() {
            let Some(name_node) = ds.child(node, NodeKind::Name) else {
                continue;
            };
            let ctor_text = ds.text(name_node);
            let ctor_span = ds.span(name_node);
            let def = ds.new_def(ctor_text, ctor_span, ctor_kind(data, index as u32));
            let mut hidden = None;
            if let Res::Def(resolved) = ds.res_of(name_node) {
                ds.core[resolved.0 as usize] = Some(def);
                hidden = hidden_by_opaque(ds, resolved);
            }
            ctors.push(CtorJob {
                def,
                index: index as u32,
                node,
                hidden,
            });
        }
    }
    for ctor in &ctors {
        ds.program.defs[ctor.def.index()].params = params.clone();
    }
    let ids = ctors.iter().map(|c| c.def).collect();
    ds.program.defs[data.index()].kind = DefKind::Data { ctors: ids };
    ds.datas.push(DataJob {
        module: ds.module,
        ctors,
    });
    // The functions declared in the type's body. One whose first parameter is `self` is a method:
    // it is found through its receiver's type, and a bare pipe stage of its name may be one.
    for member in kids {
        if ds.kind(member) != NodeKind::Member {
            continue;
        }
        let Some(function) = ds.child(member, NodeKind::Fn) else {
            continue;
        };
        declare_fn(ds, function, &params);
        let Some(rdef) = name_def(ds, function) else {
            continue;
        };
        let Some(declared) = ds.core_of(rdef) else {
            continue;
        };
        ds.program.declared_in.insert(declared, data);
        if !has_self_parameter(ds, function) {
            continue;
        }
        let Some(name) = ds.child(function, NodeKind::Name) else {
            continue;
        };
        let symbol = ds.symbol(ds.text(name));
        ds.method_names.insert(symbol);
        ds.program.methods.insert((data, symbol), declared);
    }
}

/// Whether a function's first parameter is named `self`: such a function is a method.
pub(crate) fn has_self_parameter(ds: &Ds<'_>, function: usize) -> bool {
    let Some(list) = ds.child(function, NodeKind::Params) else {
        return false;
    };
    let first = ds
        .kids(list)
        .into_iter()
        .find(|&k| ds.kind(k) == NodeKind::Param);
    first
        .and_then(|param| ds.child(param, NodeKind::Name))
        .is_some_and(|name| ds.text(name) == "self")
}

/// The constructor of a record or of a distinct type, named after its type. It is the type's
/// own member in the resolution, so its core id is recorded under that member.
fn implicit_ctor(
    ds: &mut Ds<'_>,
    rdef: RDefId,
    data: iona_core::DefId,
    decl: usize,
    text: &str,
    span: Span,
    index: u32,
) -> CtorJob {
    let def = ds.new_def(text, span, ctor_kind(data, index));
    let sym = ds.res.def(rdef).name;
    let mut hidden = None;
    if let Some(&member) = ds.res.members.get(&(rdef, sym)) {
        ds.core[member.0 as usize] = Some(def);
        hidden = hidden_by_opaque(ds, member);
    }
    CtorJob {
        def,
        index,
        node: decl,
        hidden,
    }
}

fn ctor_kind(data: iona_core::DefId, index: u32) -> DefKind {
    DefKind::Ctor {
        data,
        index,
        fields: Vec::new().into(),
        field_index: HashMap::new(),
    }
}

/// Whether an `N::Fn` node carries the contextual `partial` qualifier.
pub(crate) fn is_partial_fn(ds: &Ds<'_>, decl: usize) -> bool {
    ds.kids(decl)
        .iter()
        .any(|&k| ds.kind(k) == NodeKind::Kw && ds.text(k) == "partial")
}

/// Declares a function, or an intrinsic in the standard library. A body-less function outside
/// the standard library was reported by resolution.
fn declare_fn(ds: &mut Ds<'_>, decl: usize, inherited: &[iona_core::SymbolId]) {
    let Some(rdef) = name_def(ds, decl) else {
        return;
    };
    let Some(name) = ds.child(decl, NodeKind::Name) else {
        return;
    };
    let text = ds.text(name);
    let span = ds.span(name);
    let Some(params) = register_generics_after(ds, decl, inherited) else {
        return;
    };
    let has_body = ds.has_child(decl, NodeKind::Body);
    // A generic intrinsic is declared only in the standard library, where the runtime's generic
    // primitives (the buffers) are. A body-less generic function anywhere else is a reader error.
    if !params.is_empty() && !has_body && !ds.info().std {
        ds.unsupported(span, "a generic intrinsic", "14");
        return;
    }
    if !params.is_empty() {
        note_generic(ds, decl);
    }
    let kind = if has_body {
        DefKind::Fn {
            params: Vec::new().into(),
            ret: None,
            ret_span: span,
            body: None,
        }
    } else {
        if !ds.info().std {
            return;
        }
        // The name, arity and types are checked against the table once they are read, in the
        // signature pass, by the rule the reader uses too.
        DefKind::Intrinsic {
            prim: None,
            params: Vec::new().into(),
            ret: None,
            ret_span: span,
        }
    };
    let def = ds.new_def(text, span, kind);
    ds.program.defs[def.index()].params = params;
    ds.program.defs[def.index()].partial = is_partial_fn(ds, decl);
    ds.core[rdef.0 as usize] = Some(def);
    ds.fns.push(FnJob {
        module: ds.module,
        decl,
        def,
    });
}

/// Pass 2: the fields of each constructor, and the signature of each function.
pub(crate) fn signatures(ds: &mut Ds<'_>) {
    let datas = std::mem::take(&mut ds.datas);
    for job in &datas {
        ds.module = job.module;
        for ctor in &job.ctors {
            let (fields, field_index) = ctor_fields(ds, ctor);
            let index = ctor.index;
            let data = match &ds.program.defs[ctor.def.index()].kind {
                DefKind::Ctor { data, .. } => *data,
                _ => continue,
            };
            ds.program.defs[ctor.def.index()].kind = DefKind::Ctor {
                data,
                index,
                fields: fields.into(),
                field_index,
            };
        }
    }
    ds.datas = datas;
    let fns = std::mem::take(&mut ds.fns);
    for job in &fns {
        ds.module = job.module;
        signature(ds, job);
    }
    ds.fns = fns;
}

/// The type of a field: the written type, with its projections of known heads read through the
/// implementations. A field whose type is still a projection is not supported yet, since a value of
/// it would need the type's representation at each instance.
fn field_type(ds: &mut Ds<'_>, node: usize) -> Option<iona_core::TypeId> {
    let ty = translate(ds, node)?;
    let ty = match ds.program.normalize(ty) {
        Ok(ty) => ty,
        // An associated type that names itself has no type to give the field. Inference reports the
        // same projection where it is used; a field is read here, so it is reported here.
        Err(Unnormalized::Cycle) => {
            let span = ds.span(node);
            ds.diags.push(
                Diagnostic::new(
                    Code::UnknownAssocType,
                    "this field's associated type refers to itself".to_string(),
                )
                .with_primary(span, "this projection never ends"),
            );
            return None;
        }
        // The other failures are reported where their implementation or projection is written.
        Err(_) => return None,
    };
    if mentions_projection(ds, ty) {
        let span = ds.span(node);
        ds.unsupported(span, "a field of an associated type", "15");
        return None;
    }
    Some(ty)
}

/// Whether a type contains a projection, at any depth.
fn mentions_projection(ds: &Ds<'_>, ty: iona_core::TypeId) -> bool {
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        match ds.program.types.get(t) {
            iona_core::Ty::Proj { .. } => return true,
            iona_core::Ty::Apply(f, a) => stack.extend([f, a]),
            iona_core::Ty::Ref(_, inner) => stack.push(inner),
            _ => {}
        }
    }
    false
}

/// The fields of a constructor, from the node it is written in, and the index of the named ones.
fn ctor_fields(ds: &mut Ds<'_>, ctor: &CtorJob) -> (Vec<Named>, HashMap<SymbolId, u32>) {
    let mut fields: Vec<Named> = Vec::new();
    let mut field_index: HashMap<SymbolId, u32> = HashMap::new();
    let node = ctor.node;
    match ds.kind(node) {
        NodeKind::Newtype => {
            let ty = type_child(ds, node);
            let span = ds.span(node);
            let ty = ty.and_then(|t| field_type(ds, t));
            fields.push(Named {
                hidden: ctor.hidden.clone(),
                name: "value".to_string(),
                ty,
                span,
                qual: iona_core::BoundaryQual::None,
            });
            let value = ds.program.symbol("value");
            field_index.insert(value, 0);
        }
        NodeKind::Ctor => {
            for k in ds.kids(node) {
                if matches!(ds.kind(k), NodeKind::Kw | NodeKind::Name) {
                    continue;
                }
                let span = ds.span(k);
                let ty = field_type(ds, k);
                fields.push(Named {
                    hidden: ctor.hidden.clone(),
                    name: String::new(),
                    ty,
                    span,
                    qual: iona_core::BoundaryQual::None,
                });
            }
        }
        NodeKind::CtorRecord | NodeKind::TypeDecl => {
            for f in ds.kids(node) {
                if ds.kind(f) != NodeKind::Field {
                    continue;
                }
                let Some(name) = ds.child(f, NodeKind::Name) else {
                    continue;
                };
                let text = ds.text(name).to_string();
                let symbol = ds.program.symbol(&text);
                let span = ds.span(f);
                let ty_node = type_child(ds, f);
                let ty = ty_node.and_then(|t| field_type(ds, t));
                if let Some(&earlier) = field_index.get(&symbol) {
                    let first = fields[earlier as usize].span;
                    ds.diags.push(
                        Diagnostic::new(
                            Code::DuplicateName,
                            format!("field `{text}` is declared twice"),
                        )
                        .with_primary(span, "declared again here")
                        .with_secondary(first, "first declared here"),
                    );
                } else {
                    field_index.insert(symbol, fields.len() as u32);
                }
                fields.push(Named {
                    hidden: ctor.hidden.clone(),
                    name: text,
                    ty,
                    span,
                    qual: iona_core::BoundaryQual::None,
                });
            }
        }
        _ => {}
    }
    (fields, field_index)
}

/// Where a constructor's fields are hidden, when its type is `opaque`: from the resolution, which
/// knows the declaring module.
fn hidden_by_opaque(ds: &Ds<'_>, def: RDefId) -> Option<iona_core::Hidden> {
    let found = ds.res.def(def);
    found.opaque.then(|| iona_core::Hidden {
        module: found.module.0,
        module_name: ds.res.module_name(found.module).to_string(),
    })
}

/// The type child of a node: its last child that is not a name, keyword or generic list.
fn type_child(ds: &Ds<'_>, node: usize) -> Option<usize> {
    ds.kids(node).into_iter().rev().find(|&k| {
        !matches!(
            ds.kind(k),
            NodeKind::Name
                | NodeKind::Kw
                | NodeKind::Derives
                | NodeKind::Member
                | NodeKind::Field
                | NodeKind::Generics
        )
    })
}

/// Writes the signature of one function: its parameters and its result.
fn signature(ds: &mut Ds<'_>, job: &FnJob) {
    let decl = job.decl;
    let mut params: Vec<Named> = Vec::new();
    // The bounds are read first: a projection `S.Item` in a parameter or result is resolved through them.
    if let Some(where_node) = ds.child(decl, NodeKind::Where) {
        for constraint in ds.kids(where_node) {
            if ds.kind(constraint) == NodeKind::ConstraintBound {
                crate::traits::add_bounds(ds, constraint, job.def);
            }
        }
    }
    if let Some(list) = ds.child(decl, NodeKind::Params) {
        for param in ds.kids(list) {
            if ds.kind(param) != NodeKind::Param {
                continue;
            }
            let Some(name) = ds.child(param, NodeKind::Name) else {
                continue;
            };
            let text = ds.text(name).to_string();
            let ty_node = type_child(ds, param);
            let span = ty_node.map(|t| ds.span(t)).unwrap_or_else(|| ds.span(name));
            // A parameter may be an error union, as may a result.
            ds.union_here = true;
            let ty = ty_node.and_then(|t| translate(ds, t));
            let qual = match ds.child(param, NodeKind::Kw).map(|q| ds.text(q)) {
                Some("unique") => iona_core::BoundaryQual::Unique,
                Some("local") => iona_core::BoundaryQual::Local,
                _ => iona_core::BoundaryQual::None,
            };
            params.push(Named {
                hidden: None,
                name: text,
                ty,
                span,
                qual,
            });
        }
    }
    let name_span = ds
        .child(decl, NodeKind::Name)
        .map(|n| ds.span(n))
        .unwrap_or_else(|| ds.span(decl));
    let mut ret = None;
    let mut ret_span = name_span;
    // An operation of a resource has no `Result` node: its type is the last child, after its arrow.
    let result = match ds.kind(decl) {
        NodeKind::ResOp => Some(decl),
        _ => ds.child(decl, NodeKind::Result),
    };
    if let Some(result) = result
        && let Some(ty_node) = type_child(ds, result)
    {
        ret_span = ds.span(ty_node);
        ds.union_here = true;
        ds.ret_sum = true;
        ret = translate(ds, ty_node);
        ds.ret_sum = false;
    }
    // A body-less function's row is what it declares; a function with a body gets its row from
    // inference, which is the only pass that sets it.
    // An operation's row is its label, which `declare_resource` set; it has no signature row.
    if ds.kind(decl) != NodeKind::ResOp {
        let has_body = ds.has_child(decl, NodeKind::Body);
        let declared = crate::effects::declared(ds, decl, has_body);
        // A trait method's row is its contract, which an implementation is checked against, so it
        // must be written: an inferred one has no contract to check against.
        if matches!(declared, Declared::Inferred)
            && matches!(
                ds.program.defs[job.def.index()].owner,
                Some(iona_core::Owner::Trait { .. })
            )
        {
            ds.unsupported(name_span, "`!!` on a trait method", "16");
        }
        let row = match &declared {
            Declared::Written(row) if !has_body => row.clone(),
            _ => EffectRow::default(),
        };
        ds.program.defs[job.def.index()].effects = Effects { declared, row };
    }
    if let Some(where_node) = ds.child(decl, NodeKind::Where) {
        for constraint in ds.kids(where_node) {
            match ds.kind(constraint) {
                NodeKind::ConstraintBound => {}
                _ => {
                    let span = ds.span(constraint);
                    ds.unsupported(span, "a type equality constraint", "14");
                }
            }
        }
    }
    let def = job.def;
    let checked = match &ds.program.defs[def.index()].kind {
        DefKind::Intrinsic { .. } => {
            let declared = &ds.program.defs[def.index()];
            match iona_core::check_declaration(
                &ds.program,
                &declared.name,
                declared.span,
                &params,
                ret,
            ) {
                Ok(prim) => prim,
                Err(diagnostic) => {
                    ds.diags.push(*diagnostic);
                    None
                }
            }
        }
        _ => None,
    };
    let kind = match std::mem::replace(
        &mut ds.program.defs[def.index()].kind,
        DefKind::Fn {
            params: Vec::new().into(),
            ret: None,
            ret_span: name_span,
            body: None,
        },
    ) {
        DefKind::Fn { .. } => DefKind::Fn {
            params: params.into(),
            ret,
            ret_span,
            body: None,
        },
        DefKind::Intrinsic { .. } => DefKind::Intrinsic {
            prim: checked,
            params: params.into(),
            ret,
            ret_span,
        },
        other => other,
    };
    ds.program.defs[def.index()].kind = kind;
}

/// Pass 3: desugars the body of every function that has one.
pub(crate) fn bodies(ds: &mut Ds<'_>) {
    let fns = std::mem::take(&mut ds.fns);
    for job in &fns {
        ds.module = job.module;
        if let Some(body_node) = ds.child(job.decl, NodeKind::Body) {
            let Some(&expr) = ds.kids(body_node).first() else {
                continue;
            };
            let body = crate::body::function(ds, job.decl, expr);
            if let (Some(body), DefKind::Fn { body: slot, .. }) =
                (body, &mut ds.program.defs[job.def.index()].kind)
            {
                *slot = Some(Box::new(body));
            }
        }
    }
    ds.fns = fns;
}

/// Declares a method of an implementation, a function of the implementation's type body in effect:
/// it is owned by the implementation, and it has no parameters of its own.
pub(crate) fn declare_method(
    ds: &mut Ds<'_>,
    decl: usize,
    implementation: DefId,
    inherited: &[iona_core::SymbolId],
) {
    declare_fn(ds, decl, inherited);
    if let Some(rdef) = name_def(ds, decl)
        && let Some(method) = ds.core_of(rdef)
    {
        ds.program.defs[method.index()].owner = Some(iona_core::Owner::Impl(implementation));
    }
}
