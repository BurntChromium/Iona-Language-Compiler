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
    AtomId, Body, CoveredSet, Declared, DefId, DefKind, EffectRow, Kind, Owner, Program, SymbolId,
    Ty,
};

/// Resolves the provider type's inherent methods for every `Kind::With` node once, after types are
/// zonked, and stores them on [`Body::with_methods`]. Reports missing methods or signature
/// mismatches against the resource's operation declarations.
pub(crate) fn resolve_with_providers(
    program: &Program,
    bodies: &mut [(DefId, Box<Body>)],
    diags: &mut Vec<Diagnostic>,
) {
    for (_, body) in bodies.iter_mut() {
        let mut resolved_all: Vec<(u32, Vec<DefId>)> = Vec::new();
        for node in 0..body.len() {
            if body.kind[node] != Kind::With {
                continue;
            }
            let res_id = body.payload[node] as usize;
            let Some(resource) = program.resources.get(res_id) else {
                continue;
            };
            let res_name = program.symbols[resource.name.index()].as_str();
            let kids = body.children(node);
            let provider_node = kids[0];
            let provider_span = body.origin[provider_node];
            let provider_ty = body.ty[provider_node];
            if program.types.get(provider_ty) == Ty::Unknown {
                continue;
            }
            let Some((provider_data, _)) = program.applied_head(provider_ty) else {
                diags.push(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        format!("the provider for resource `{res_name}` must be a data type"),
                    )
                    .with_primary(provider_span, "this value cannot provide a resource"),
                );
                continue;
            };
            let provider_name = program.defs[provider_data.index()].name.as_str();
            let mut methods = Vec::with_capacity(resource.ops.len());
            let mut ok = true;
            for &op_def in &resource.ops {
                let op_info = &program.defs[op_def.index()];
                let op_name = op_info.name.as_str();
                let Some(op_sym) = program.find_symbol(op_name) else {
                    ok = false;
                    continue;
                };
                let Some(&method_def) = program.methods.get(&(provider_data, op_sym)) else {
                    diags.push(
                        Diagnostic::new(
                            Code::UnknownName,
                            format!(
                                "`{provider_name}` has no method `{op_name}` required by resource `{res_name}`"
                            ),
                        )
                        .with_primary(
                            provider_span,
                            format!("missing method `{op_name}` for resource `{res_name}`"),
                        )
                        .with_secondary(
                            op_info.span,
                            format!("operation `{res_name}.{op_name}` is declared here"),
                        ),
                    );
                    ok = false;
                    continue;
                };
                let method_info = &program.defs[method_def.index()];
                if let (
                    DefKind::Fn {
                        params: op_params,
                        ret: op_ret,
                        ..
                    },
                    DefKind::Fn {
                        params: m_params,
                        ret: m_ret,
                        ..
                    },
                ) = (&op_info.kind, &method_info.kind)
                {
                    let arity_ok = m_params.len() == op_params.len() + 1;
                    let params_ok = arity_ok
                        && m_params[1..]
                            .iter()
                            .zip(op_params.iter())
                            .all(|(mp, op)| mp.ty == op.ty);
                    let ret_ok = m_ret == op_ret;
                    if !arity_ok || !params_ok || !ret_ok {
                        diags.push(
                            Diagnostic::new(
                                Code::TypeMismatch,
                                format!(
                                    "method `{provider_name}.{op_name}` does not match operation `{res_name}.{op_name}`"
                                ),
                            )
                            .with_primary(
                                method_info.span,
                                "this method signature does not match the resource operation",
                            )
                            .with_secondary(
                                op_info.span,
                                format!("operation `{res_name}.{op_name}` is declared here"),
                            ),
                        );
                        ok = false;
                        continue;
                    }
                }
                methods.push(method_def);
            }
            if ok {
                resolved_all.push((node as u32, methods));
            }
        }
        body.with_methods = resolved_all;
    }
}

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

/// Event for iterative O(N) top-down traversal of a postorder `Body` tracking enclosing `with`
/// resource handlers.
enum WalkEvent {
    Enter(usize),
    EnterWith { node: usize, resource: SymbolId },
    ExitWith(SymbolId),
}

/// What a call site invokes for effect propagation.
enum CallSite {
    Direct(DefId),
    Indirect(usize),
}

/// Visits every call site (direct `Kind::Call`, indirect `Kind::CallValue`, and `with` provider
/// methods) in `body` in O(N) time, invoking `on_call` with `(node, site, handled_resources)`.
/// Provider methods run under the outer handler set.
fn walk_body_effects(
    program: &Program,
    body: &Body,
    mut on_call: impl FnMut(usize, CallSite, &HashMap<SymbolId, u32>),
) {
    let Some(root) = body.root() else {
        return;
    };
    let mut handled: HashMap<SymbolId, u32> = HashMap::new();
    let mut stack = vec![WalkEvent::Enter(root)];
    while let Some(event) = stack.pop() {
        match event {
            WalkEvent::Enter(node) => {
                if body.kind[node] == Kind::With {
                    let kids = body.children(node);
                    let res_id = body.payload[node] as usize;
                    if let Some(resource) = program.resources.get(res_id) {
                        let res_sym = resource.name;
                        stack.push(WalkEvent::ExitWith(res_sym));
                        stack.push(WalkEvent::Enter(kids[1]));
                        stack.push(WalkEvent::EnterWith {
                            node,
                            resource: res_sym,
                        });
                        stack.push(WalkEvent::Enter(kids[0]));
                        continue;
                    }
                }
                if let Some(callee) = call_of(body, node) {
                    on_call(node, CallSite::Direct(callee), &handled);
                } else if body.kind[node] == Kind::CallValue {
                    let kids = body.children(node);
                    if let Some(&callee_node) = kids.first() {
                        on_call(node, CallSite::Indirect(callee_node), &handled);
                    }
                }
                for child in body.children(node).into_iter().rev() {
                    stack.push(WalkEvent::Enter(child));
                }
            }
            WalkEvent::EnterWith { node, resource } => {
                if let Some(methods) = body.with_methods_of(node) {
                    for &method in methods {
                        on_call(node, CallSite::Direct(method), &handled);
                    }
                }
                *handled.entry(resource).or_insert(0) += 1;
            }
            WalkEvent::ExitWith(resource) => {
                if let Some(count) = handled.get_mut(&resource) {
                    *count -= 1;
                    if *count == 0 {
                        handled.remove(&resource);
                    }
                }
            }
        }
    }
}

/// Whether `atom` is discharged by an enclosing `with resource = ... { ... }` handler.
#[inline]
fn is_handled(program: &Program, handled: &HashMap<SymbolId, u32>, atom: AtomId) -> bool {
    let res_sym = program.atoms[atom.index()].resource;
    handled.get(&res_sym).copied().unwrap_or(0) > 0
}

/// The host atoms brought by a direct or indirect call site.
fn site_atoms<'a>(
    program: &'a Program,
    body: &Body,
    scope: &Scope<'a>,
    site: CallSite,
) -> &'a [AtomId] {
    match site {
        CallSite::Direct(callee) => brought(program, scope, callee),
        CallSite::Indirect(callee_node) => match program.types.get(body.ty[callee_node]) {
            Ty::Fn(sig_id) => {
                let row_id = program.types.fn_sig(sig_id).row;
                &program.types.row(row_id).atoms
            }
            _ => &[],
        },
    }
}

/// The row of a component: the union of the unhandled labels its calls bring in.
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
        walk_body_effects(program, body, |_node, site, handled| {
            for &atom in site_atoms(program, body, &scope, site) {
                if !is_handled(program, handled, atom) {
                    atoms.push(atom);
                }
            }
        });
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
        walk_body_effects(program, body, |node, site, handled| {
            for &atom in site_atoms(program, body, scope, site) {
                if is_handled(program, handled, atom) {
                    continue;
                }
                let domain = |res: SymbolId| {
                    program
                        .resource_of
                        .get(&res)
                        .and_then(|&id| program.resources.get(id as usize))
                        .map(|r| r.index_kind)
                        .unwrap_or(iona_core::IndexKind::Exact)
                };
                let outside_own = own_set
                    .as_ref()
                    .is_some_and(|set| !set.covers_with_domain(&program.atoms, atom, domain));
                let outside_trait = trait_set
                    .as_ref()
                    .is_some_and(|set| !set.covers_with_domain(&program.atoms, atom, domain));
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
        });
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
