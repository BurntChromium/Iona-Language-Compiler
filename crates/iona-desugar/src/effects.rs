//! The declared effects of a function: the row its signature writes, read into the core's atoms.
//!
//! No annotation declares an empty row, `!!` declares that the body's row is inferred, and
//! `! {...}` declares the labels written. Each label is `resource.op["index"]` or `resource.*`.
//! Row variables and row aliases are not supported yet (roadmap item 16).

use iona_base::{Code, Diagnostic};
use iona_core::{Atom, AtomId, Declared, EffectRow, RowTail};
use iona_syntax::{NodeKind, TokenKind};

use crate::Ds;

/// Reads a `{ entry, ... [| e] }` `NodeKind::Row` node into its interned atoms and optional tail.
/// Used by both top-level function effect declarations and first-class `Ty::Fn` signatures.
pub(crate) fn row_of(ds: &mut Ds<'_>, row: usize) -> (Vec<AtomId>, RowTail) {
    let mut atoms = Vec::new();
    let mut tail = RowTail::Closed;
    for entry in ds.kids(row) {
        match ds.kind(entry) {
            NodeKind::RowOp => {
                let names: Vec<usize> = ds
                    .kids(entry)
                    .into_iter()
                    .filter(|&k| ds.kind(k) == NodeKind::Name)
                    .collect();
                let [resource, op] = names[..] else {
                    continue;
                };
                let index = ds
                    .child(entry, NodeKind::Str)
                    .map(|s| ds.text(s).trim_matches('"').to_string());
                let atom = Atom {
                    resource: ds.symbol(ds.text(resource)),
                    op: Some(ds.symbol(ds.text(op))),
                    index,
                };
                atoms.push(ds.program.intern_atom(atom));
            }
            NodeKind::RowAll => {
                let Some(resource) = ds.child(entry, NodeKind::Name) else {
                    continue;
                };
                let atom = Atom {
                    resource: ds.symbol(ds.text(resource)),
                    op: None,
                    index: None,
                };
                atoms.push(ds.program.intern_atom(atom));
            }
            NodeKind::RowTail => {
                let name = ds.symbol(ds.text(entry));
                tail = RowTail::Param { index: 0, name };
            }
            _ => {
                let span = ds.span(entry);
                ds.unsupported(span, "a row alias entry", "16");
            }
        }
    }
    (atoms, tail)
}

/// The declared effects of a function declaration. `has_body` is whether it has a body: a
/// function without one (an intrinsic or a trait's required method) declares its row, since there
/// is no body to infer it from.
pub(crate) fn declared(ds: &mut Ds<'_>, decl: usize, has_body: bool) -> Declared {
    let Some(effects) = ds.child(decl, NodeKind::Effects) else {
        return Declared::Empty;
    };
    // `!!` is a leaf: an `Effects` node with no children.
    let Some(row) = ds.child(effects, NodeKind::Row) else {
        if has_body {
            return Declared::Inferred;
        }
        let span = ds.span(effects);
        ds.diags.push(
            Diagnostic::new(
                Code::InferredRowWithoutBody,
                "a function without a body has no body to infer its effects from",
            )
            .with_primary(span, "`!!` here")
            .with_help("write the row, such as `! {}`, or leave it out for no effects"),
        );
        return Declared::Empty;
    };
    if ds.token_kind(row) != TokenKind::LBrace {
        // An alias names a row, which is not supported yet.
        let span = ds.span(row);
        ds.unsupported(span, "a row alias", "16");
        return Declared::Empty;
    }
    let (atoms, tail) = row_of(ds, row);
    if !matches!(tail, RowTail::Closed) {
        let span = ds.span(row);
        ds.unsupported(span, "an open row tail on a top-level declaration", "16");
    }
    Declared::Written(EffectRow::from_atoms(atoms))
}
