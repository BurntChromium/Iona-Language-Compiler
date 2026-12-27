//! Effect rows of bodies: the row each function may perform, inferred per strongly connected
//! component, and checked against the row it declares.
//!
//! A call brings in the row of its callee: the callee's `row`, which for a body Infer has already
//! computed (components are visited callees first) and for a definition without one is its
//! declared row. Every member of a component reaches every other, so they share one row: the
//! union of the rows the calls leaving the component bring in. A member declaring a row (`! {...}`
//! or none) is then checked: each label its calls bring in must be allowed by a label it declares,
//! and the first call that brings a label not allowed is the one reported. `!!` declares nothing,
//! so it is checked against nothing.
//!
//! Each body is read once for its calls, and each call scans the row of its callee once. The row
//! of a component is the sum of the rows of its outgoing calls, so the cost is linear in the calls
//! and in the size of their rows, and the sizes of rows are bounded by the number of labels in the
//! program.

use std::collections::HashSet;

use iona_base::{Code, Diagnostic, Span};
use iona_core::{AtomId, Body, Declared, DefId, EffectRow, Kind, Program};

/// Computes the row of every body and checks the declared ones. `order` lists the bodies with
/// each component contiguous and its callees first, and `component` and `slot_of` are as Infer
/// has them. Bodies are passed out of the program, so the rows are written to its definitions.
pub(crate) fn check(
    program: &mut Program,
    bodies: &[(DefId, Box<Body>)],
    order: &[usize],
    component: &[u32],
    slot_of: &[u32],
    diags: &mut Vec<Diagnostic>,
) {
    let mut start = 0;
    while start < order.len() {
        let comp = component[order[start]];
        let mut end = start;
        while end < order.len() && component[order[end]] == comp {
            end += 1;
        }
        let members = &order[start..end];
        let row = component_row(program, bodies, members, component, slot_of, comp);
        check_members(
            program, bodies, members, component, slot_of, comp, &row, diags,
        );
        for &k in members {
            program.defs[bodies[k].0.index()].effects.row = row.clone();
        }
        start = end;
    }
}

/// The callee of a call node. `None` for a node that is not a call.
fn call_of(body: &Body, node: usize) -> Option<DefId> {
    (body.kind[node] == Kind::Call).then(|| DefId::new(body.payload[node] as usize))
}

fn in_component(slot_of: &[u32], component: &[u32], comp: u32, callee: DefId) -> bool {
    let slot = slot_of.get(callee.index()).copied().unwrap_or(u32::MAX);
    slot != u32::MAX && component[slot as usize] == comp
}

/// The row of a component: the union of the rows of its calls that leave it.
fn component_row(
    program: &Program,
    bodies: &[(DefId, Box<Body>)],
    members: &[usize],
    component: &[u32],
    slot_of: &[u32],
    comp: u32,
) -> EffectRow {
    let mut atoms: Vec<AtomId> = Vec::new();
    for &k in members {
        let body = &bodies[k].1;
        for node in 0..body.len() {
            let Some(callee) = call_of(body, node) else {
                continue;
            };
            if in_component(slot_of, component, comp, callee) {
                continue;
            }
            atoms.extend_from_slice(program.defs[callee.index()].effects.row.atoms());
        }
    }
    EffectRow::from_atoms(atoms)
}

/// Checks each declared member: every label its calls bring in must be allowed by its row.
#[allow(clippy::too_many_arguments)]
fn check_members(
    program: &Program,
    bodies: &[(DefId, Box<Body>)],
    members: &[usize],
    component: &[u32],
    slot_of: &[u32],
    comp: u32,
    row: &EffectRow,
    diags: &mut Vec<Diagnostic>,
) {
    let no_effects = EffectRow::default();
    for &k in members {
        let (def, body) = &bodies[k];
        let definition = &program.defs[def.index()];
        let declared = match &definition.effects.declared {
            Declared::Written(declared) => declared,
            Declared::Empty => &no_effects,
            Declared::Inferred => continue,
        };
        let mut reported: HashSet<AtomId> = HashSet::new();
        for node in 0..body.len() {
            let Some(callee) = call_of(body, node) else {
                continue;
            };
            let brought: &[AtomId] = if in_component(slot_of, component, comp, callee) {
                row.atoms()
            } else {
                program.defs[callee.index()].effects.row.atoms()
            };
            for &atom in brought {
                if declared.covers(&program.atoms, atom) || !reported.insert(atom) {
                    continue;
                }
                diags.push(undeclared(
                    program,
                    definition.name.as_str(),
                    definition.span,
                    body.origin[node],
                    atom,
                ));
            }
        }
    }
}

fn undeclared(
    program: &Program,
    name: &str,
    declaration: Span,
    call: Span,
    atom: AtomId,
) -> Diagnostic {
    let label = program.atoms[atom.index()].show(&program.symbols);
    Diagnostic::new(
        Code::UndeclaredEffect,
        format!("`{name}` performs `{label}`, which its row does not declare"),
    )
    .with_primary(call, format!("this call performs `{label}`"))
    .with_secondary(declaration, format!("the row of `{name}` is declared here"))
    .with_help("allow the label in the row, or remove the call")
}
