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
//! A trait method's declared row is its contract. A call of a trait method, through the trait or a
//! bound, brings that row whichever implementation runs. Each implementation method of a trait
//! method is checked against the contract too, at the implementation: what its calls bring in must
//! be allowed by the trait method's row as well as by its own declared row, when it declares one.
//! A trait method's row is decided here and nowhere else ([`brought`]).
//!
//! Each body is read once for its calls, and each call scans the row of its callee once. The row
//! of a component is the sum of the rows of its outgoing calls, so the cost is linear in the calls
//! and in the size of their rows, and the sizes of rows are bounded by the number of labels in the
//! program. The implementations of trait methods are found once, from the implementations'
//! method lists, in time linear in the number of methods.

use std::collections::{HashMap, HashSet};

use iona_base::{Code, Diagnostic, Span};
use iona_core::{
    AtomId, Body, CoveredSet, Declared, DefId, DefKind, EffectRow, Kind, Owner, Program,
};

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
    let implements = trait_methods_of_impls(program);
    let mut start = 0;
    while start < order.len() {
        let comp = component[order[start]];
        let mut end = start;
        while end < order.len() && component[order[end]] == comp {
            end += 1;
        }
        let members = &order[start..end];
        let row = component_row(program, bodies, members, component, slot_of, comp);
        let scope = Scope {
            component,
            slot_of,
            comp,
            row: row.atoms(),
        };
        check_members(program, bodies, members, &scope, &implements, diags);
        for &k in members {
            program.defs[bodies[k].0.index()].effects.row = row.clone();
        }
        start = end;
    }
}

/// The trait method each implementation method implements, by the method's definition.
fn trait_methods_of_impls(program: &Program) -> HashMap<DefId, DefId> {
    let mut implements = HashMap::new();
    for def in &program.defs {
        let DefKind::Impl {
            trait_def, methods, ..
        } = &def.kind
        else {
            continue;
        };
        let DefKind::Trait { methods: required } = &program.defs[trait_def.index()].kind else {
            continue;
        };
        for (method, &trait_method) in methods.iter().zip(required.iter()) {
            if let Some(method) = method {
                implements.insert(*method, trait_method);
            }
        }
    }
    implements
}

/// The row a trait method declares, which is its contract: `None` for a definition that is not a
/// trait method, and for one whose row is inferred, which has no contract to check against.
fn contract(program: &Program, def: DefId) -> Option<&[AtomId]> {
    let definition = &program.defs[def.index()];
    if !matches!(definition.owner, Some(Owner::Trait { .. })) {
        return None;
    }
    match &definition.effects.declared {
        Declared::Written(row) => Some(row.atoms()),
        Declared::Empty => Some(&[]),
        Declared::Inferred => None,
    }
}

/// The call node's callee in a body, if the node is a call.
fn call_of(body: &Body, node: usize) -> Option<DefId> {
    (body.kind[node] == Kind::Call).then(|| DefId::new(body.payload[node] as usize))
}

fn in_component(slot_of: &[u32], component: &[u32], comp: u32, callee: DefId) -> bool {
    let slot = slot_of.get(callee.index()).copied().unwrap_or(u32::MAX);
    slot != u32::MAX && component[slot as usize] == comp
}

/// Where the calls of a component are: the component's index, its row, and the slots of Infer.
/// While the row is computed, it is empty: the calls within the component then contribute nothing,
/// since the row is what the calls leaving it bring in.
struct Scope<'a> {
    component: &'a [u32],
    slot_of: &'a [u32],
    comp: u32,
    row: &'a [AtomId],
}

/// The labels a call to `callee` brings in: the one rule for every call. A trait method brings its
/// contract, whichever implementation runs. A callee in the component brings the component's row.
/// Any other callee brings its own row.
fn brought<'a>(program: &'a Program, scope: &Scope<'a>, callee: DefId) -> &'a [AtomId] {
    if let Some(declared) = contract(program, callee) {
        return declared;
    }
    if in_component(scope.slot_of, scope.component, scope.comp, callee) {
        scope.row
    } else {
        program.defs[callee.index()].effects.row.atoms()
    }
}

/// The row of a component: the union of the labels its calls bring in.
fn component_row(
    program: &Program,
    bodies: &[(DefId, Box<Body>)],
    members: &[usize],
    component: &[u32],
    slot_of: &[u32],
    comp: u32,
) -> EffectRow {
    let scope = Scope {
        component,
        slot_of,
        comp,
        row: &[],
    };
    let mut atoms: Vec<AtomId> = Vec::new();
    for &k in members {
        let body = &bodies[k].1;
        for node in 0..body.len() {
            let Some(callee) = call_of(body, node) else {
                continue;
            };
            atoms.extend_from_slice(brought(program, &scope, callee));
        }
    }
    EffectRow::from_atoms(atoms)
}

/// Checks each member against what it declares, and against the contract of the trait method it
/// implements, if it implements one. A label is reported once per member, at the first call that
/// brings it in.
fn check_members(
    program: &Program,
    bodies: &[(DefId, Box<Body>)],
    members: &[usize],
    scope: &Scope<'_>,
    implements: &HashMap<DefId, DefId>,
    diags: &mut Vec<Diagnostic>,
) {
    let no_effects = EffectRow::default();
    for &k in members {
        let (def, body) = &bodies[k];
        let definition = &program.defs[def.index()];
        let own_set: Option<CoveredSet> = match &definition.effects.declared {
            Declared::Written(declared) => {
                Some(CoveredSet::from_row(declared.atoms(), &program.atoms))
            }
            Declared::Empty => Some(CoveredSet::from_row(no_effects.atoms(), &program.atoms)),
            Declared::Inferred => None,
        };
        let trait_set: Option<CoveredSet> = implements
            .get(def)
            .and_then(|&trait_method| contract(program, trait_method))
            .map(|row| CoveredSet::from_row(row, &program.atoms));
        if own_set.is_none() && trait_set.is_none() {
            continue;
        }
        let mut reported: HashSet<AtomId> = HashSet::new();
        for node in 0..body.len() {
            let Some(callee) = call_of(body, node) else {
                continue;
            };
            for &atom in brought(program, scope, callee) {
                let outside_own = own_set
                    .as_ref()
                    .is_some_and(|set| !set.covers(&program.atoms, atom));
                let outside_trait = trait_set
                    .as_ref()
                    .is_some_and(|set| !set.covers(&program.atoms, atom));
                if !(outside_own || outside_trait) || !reported.insert(atom) {
                    continue;
                }
                let name = definition.name.as_str();
                diags.push(if outside_own {
                    undeclared(program, name, definition.span, body.origin[node], atom)
                } else {
                    outside_contract(program, name, definition.span, implements[def], atom)
                });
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

/// An implementation that performs a label its trait method's row does not declare. It is reported
/// at the implementation, with the trait method's row as the other label.
fn outside_contract(
    program: &Program,
    name: &str,
    implementation: Span,
    trait_method: DefId,
    atom: AtomId,
) -> Diagnostic {
    let label = program.atoms[atom.index()].show(&program.symbols);
    let trait_method = &program.defs[trait_method.index()];
    Diagnostic::new(
        Code::UndeclaredEffect,
        format!(
            "the implementation of `{name}` performs `{label}`, which the trait's row for `{name}` does not declare"
        ),
    )
    .with_primary(implementation, format!("this implementation performs `{label}`"))
    .with_secondary(trait_method.span, "the trait's row for this method is declared here")
    .with_help("declare the label in the trait's method, or remove the call")
}
