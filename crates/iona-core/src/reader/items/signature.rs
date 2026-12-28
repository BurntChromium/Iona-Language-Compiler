//! Signatures and data fields, and the declaration checks on written types: intrinsics against the runtime table, and `disjoint` clauses.

use super::*;
use crate::SymbolId;
use crate::intrinsic::check_declaration;

/// Pass 2: resolves the types of one declaration's fields, parameters and result.
pub(super) fn signature<'a>(
    ctx: &mut Ctx<'_, 'a>,
    names: &Names<'a>,
    item: &Item,
) -> Result<(), Stop> {
    let kids = ctx.tree.children(item.node);
    let which = match &ctx.program.defs[item.def.index()].kind {
        DefKind::Data { ctors } => Which::Data(ctors.clone()),
        DefKind::Ctor { .. } => unreachable!("constructors are resolved with their data type"),
        DefKind::Intrinsic { .. } => Which::Intrinsic,
        DefKind::Fn { .. } => Which::Fn,
        // The textual form has no traits or implementations, so there is nothing to read.
        DefKind::Trait { .. } | DefKind::Impl { .. } => return Ok(()),
    };
    match which {
        Which::Data(ctors) => {
            for (i, &ctor) in ctors.iter().enumerate() {
                let parts = ctx.tree.children(kids[2 + i]);
                let mut fields: Vec<Named> = Vec::new();
                let mut field_index: HashMap<SymbolId, u32> = HashMap::new();
                for &field in &parts[1..] {
                    let (name, ty_node) = named_pair(ctx, field)?;
                    let ty = resolve_type(ctx, names, ty_node)?;
                    let symbol = ctx.program.symbol(name);
                    if let Some(&first) = field_index.get(&symbol) {
                        let first_span = fields[first as usize].span;
                        ctx.diags.push(
                            Diagnostic::new(
                                Code::DuplicateName,
                                format!("field `{name}` is declared twice"),
                            )
                            .with_primary(ctx.tree.span(field), "declared again here")
                            .with_secondary(first_span, "first declared here"),
                        );
                    } else {
                        field_index.insert(symbol, fields.len() as u32);
                    }
                    fields.push(Named {
                        hidden: None,
                        name: name.to_string(),
                        ty,
                        span: ctx.tree.span(ty_node),
                    });
                }
                let data = match &ctx.program.defs[ctor.index()].kind {
                    DefKind::Ctor { data, .. } => *data,
                    _ => unreachable!("constructors are declared as constructors"),
                };
                let index = match &ctx.program.defs[ctor.index()].kind {
                    DefKind::Ctor { index, .. } => *index,
                    _ => unreachable!(),
                };
                ctx.program.defs[ctor.index()].kind = DefKind::Ctor {
                    data,
                    index,
                    fields: fields.into(),
                    field_index,
                };
            }
        }
        Which::Intrinsic | Which::Fn => {
            let is_fn = matches!(which, Which::Fn);
            let mut params = Vec::new();
            for &param in ctx.tree.children(kids[2]) {
                let (name, ty_node) = named_pair(ctx, param)?;
                let ty = resolve_type(ctx, names, ty_node)?;
                params.push(Named {
                    hidden: None,
                    name: name.to_string(),
                    ty,
                    span: ctx.tree.span(ty_node),
                });
            }
            let ret_node = kids[3];
            let ret = resolve_type(ctx, names, ret_node)?;
            let ret_span = ctx.tree.span(ret_node);
            ctx.program.defs[item.def.index()].kind = if is_fn {
                let disjoint = read_disjoint(ctx, &params, &kids[4..kids.len() - 1]);
                DefKind::Fn {
                    params: params.into(),
                    ret,
                    ret_span,
                    disjoint: disjoint.into(),
                    body: None,
                }
            } else {
                let prim = intrinsic_primitive(ctx, item.def, &params, ret);
                DefKind::Intrinsic {
                    prim,
                    params: params.into(),
                    ret,
                    ret_span,
                }
            };
        }
    }
    Ok(())
}

/// Checks an intrinsic declaration against the closed table, with the rule the desugarer shares. A
/// declaration that passes is the primitive it names; any other is a user diagnostic at the
/// declaration, and yields no primitive.
pub(super) fn intrinsic_primitive(
    ctx: &mut Ctx<'_, '_>,
    def: DefId,
    params: &[Named],
    ret: Option<TypeId>,
) -> Option<Primitive> {
    let (name, span) = {
        let d = &ctx.program.defs[def.index()];
        (d.name.clone(), d.span)
    };
    match check_declaration(ctx.program, &name, span, params, ret) {
        Ok(prim) => prim,
        Err(diagnostic) => {
            ctx.diags.push(*diagnostic);
            None
        }
    }
}

/// Reads the `(disjoint a b)` clauses of a function. Each names two reference parameters; a
/// clause that names anything else is reported and dropped, so the function is still read.
pub(super) fn read_disjoint(
    ctx: &mut Ctx<'_, '_>,
    params: &[Named],
    clauses: &[u32],
) -> Vec<Disjoint> {
    let mut out = Vec::new();
    for &clause in clauses {
        let parts = ctx.tree.children(clause);
        let shaped = ctx.tree.nodes[clause as usize].is_list
            && parts.len() == 3
            && ctx.tree.atom(parts[0]) == Some("disjoint");
        if !shaped {
            ctx.diags.push(
                Diagnostic::new(Code::SyntaxError, "expected a `(disjoint a b)` clause")
                    .with_primary(
                        ctx.tree.span(clause),
                        "a function's `disjoint` clauses come after its result type",
                    ),
            );
            continue;
        }
        let first = disjoint_param(ctx, params, parts[1]);
        let second = disjoint_param(ctx, params, parts[2]);
        if let (Some(first), Some(second)) = (first, second) {
            out.push(Disjoint {
                first,
                second,
                span: ctx.tree.span(clause),
            });
        }
    }
    out
}

/// The index of a parameter named in a `disjoint` clause, which must be a reference.
pub(super) fn disjoint_param(ctx: &mut Ctx<'_, '_>, params: &[Named], node: u32) -> Option<u32> {
    let name = ctx.tree.atom(node)?;
    let index = params.iter().position(|p| p.name == name)?;
    let ty = params[index].ty?;
    let is_ref = matches!(ctx.program.types.get(ty), Ty::Ref(..));
    if is_ref {
        return Some(index as u32);
    }
    ctx.diags.push(
        Diagnostic::new(
            Code::TypeMismatch,
            format!("`{name}` is not a reference parameter"),
        )
        .with_primary(
            ctx.tree.span(node),
            "`disjoint` names reference parameters only",
        )
        .with_help("declare the parameter with `(ref view T)` or `(ref edit T)`"),
    );
    None
}

/// What a declaration is, without borrowing the program while it is resolved.
pub(super) enum Which {
    Data(Vec<DefId>),
    Intrinsic,
    Fn,
}
