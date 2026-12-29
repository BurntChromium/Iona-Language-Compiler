//! The ownership pass: the driver that orders the functions and iterates their contracts, and
//! the body check it runs on each.

pub mod borrow;
mod diag;
mod env;
mod modes;
mod store;
mod walk;

use std::collections::VecDeque;

use iona_base::Diagnostic;
use iona_core::{Body, DefKind, Evidence, Kind, Owner, Program};

use env::Env;
use walk::{Contract, Residue, check_body};

use crate::terminate::{self, Matrix};

/// If `callee` is a trait method and `body.evidence(node)` names a concrete `impl`, return that
/// implementation's method definition index; otherwise return `callee`.
pub(crate) fn resolved_callee(program: &Program, body: &Body, node: usize, callee: usize) -> usize {
    if let Some(Owner::Trait { slot, .. }) = program.defs.get(callee).and_then(|d| d.owner)
        && let Some(Evidence::Impl { implementation, .. }) = body.evidence(node).first()
        && let Some(DefKind::Impl { methods, .. }) =
            program.defs.get(implementation.index()).map(|d| &d.kind)
        && let Some(&Some(method)) = methods.get(slot as usize)
    {
        return method.index();
    }
    callee
}

/// Checks every function of a program, and leaves each body's residue in the program. The
/// program must have been read without errors.
pub fn check(program: &mut Program) -> Vec<Diagnostic> {
    let mut diags = modes::decide_program(program);
    let (analyzed, residue) = analyze(program);
    diags.extend(
        analyzed
            .into_iter()
            .filter(|d| terminate::ENFORCED || !terminate::is_termination(d.code)),
    );
    for (index, residue) in residue {
        if let DefKind::Fn {
            body: Some(body), ..
        } = &mut program.defs[index].kind
        {
            body.drops = residue.drops;
            body.scope_drops = residue.scope_drops;
            body.exit_locals = residue.exit_locals;
            body.local_uniq = residue.local_uniq;
            body.node_roots = residue.node_roots;
            body.returns = residue.returns;
            body.assigns_full = residue.assigns_full;
        }
    }
    diags
}

/// The termination diagnostics of a program: the size-change check of each recursive component,
/// whether or not [`terminate::ENFORCED`] lets them into [`check`].
pub fn termination(program: &Program) -> Vec<Diagnostic> {
    analyze(program)
        .0
        .into_iter()
        .filter(|d| terminate::is_termination(d.code))
        .collect()
}

/// The diagnostics of the program, and for each function with a body, its residue.
fn analyze(program: &Program) -> (Vec<Diagnostic>, Vec<(usize, Residue)>) {
    let env = Env::new(program);
    let mut diags = Vec::new();

    let n = program.defs.len();
    let has_body =
        |index: usize| matches!(&program.defs[index].kind, DefKind::Fn { body: Some(_), .. });
    // The call graph has one vertex per trait method, with an edge to each of its
    // implementations, so a call is one edge however many implementations there are. A caller is
    // checked after the method, and so after each implementation.
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (index, def) in program.defs.iter().enumerate() {
        if let DefKind::Fn {
            body: Some(body), ..
        } = &def.kind
        {
            for i in 0..body.len() {
                if body.kind[i] == Kind::Call {
                    let raw_callee = body.payload[i] as usize;
                    let callee = resolved_callee(program, body, i, raw_callee);
                    if callee < n && (has_body(callee) || !env.implementations(callee).is_empty()) {
                        callees[index].push(callee);
                    }
                }
            }
        }
    }
    for (method, implementations) in env.trait_methods() {
        callees[method].extend_from_slice(implementations);
    }
    for targets in &mut callees {
        targets.sort_unstable();
        targets.dedup();
    }
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (index, targets) in callees.iter().enumerate() {
        for &target in targets {
            callers[target].push(index);
        }
    }

    let mut contracts = vec![Contract::default(); n];
    // One flag per function, shared by every component: a component clears only its own
    // members when it ends, so the total work stays proportional to the program.
    let mut queued = vec![false; n];
    let mut in_component = vec![false; n];
    let mut residue = Vec::new();
    // The components are numbered callees first, so taking them in order checks each after the
    // components it calls.
    let numbers = iona_base::scc::components(&callees);
    let mut components: Vec<Vec<usize>> =
        vec![Vec::new(); numbers.iter().max().map_or(0, |&m| m as usize + 1)];
    for (index, &number) in numbers.iter().enumerate() {
        components[number as usize].push(index);
    }
    for component in components {
        let members: Vec<usize> = component.into_iter().filter(|&i| has_body(i)).collect();
        if members.is_empty() {
            continue;
        }
        let is_recursive = members.len() > 1 || callees[members[0]].contains(&members[0]);
        let mut calls: Vec<(usize, usize, Matrix)> = Vec::new();
        let mut method_calls: Vec<(usize, usize)> = Vec::new();
        if !is_recursive {
            let m = members[0];
            in_component[m] = true;
            let checked = check_function(&env, program, m, &contracts, &in_component, true);
            contracts[m] = checked.contract;
            for &method in env.implemented_methods(m) {
                contracts[method] = contracts[method].union(&contracts[m]);
            }
            diags.extend(checked.diags);
            calls.extend(
                checked
                    .residue
                    .calls
                    .iter()
                    .map(|(callee, matrix)| (m, *callee, matrix.clone())),
            );
            method_calls.extend(
                checked
                    .residue
                    .method_calls
                    .iter()
                    .map(|&method| (m, method)),
            );
            residue.push((m, checked.residue));
        } else {
            // Iterate the recursive component until no contract grows. Each contract only grows,
            // and its paths are bounded by the cut at a repeated type, so this terminates.
            let mut queue: VecDeque<usize> = members.iter().copied().collect();
            for &m in &members {
                queued[m] = true;
                in_component[m] = true;
            }
            while let Some(f) = queue.pop_front() {
                queued[f] = false;
                let computed =
                    check_function(&env, program, f, &contracts, &in_component, false).contract;
                let merged = contracts[f].union(&computed);
                if merged != contracts[f] {
                    contracts[f] = merged;
                    for &caller in &callers[f] {
                        if in_component[caller] && !queued[caller] {
                            queued[caller] = true;
                            queue.push_back(caller);
                        }
                    }
                    // A trait method's contract is the union of its implementations' contracts, kept
                    // up to date as each implementation's grows, so a call reads it in one step.
                    for &method in env.implemented_methods(f) {
                        let union = contracts[method].union(&contracts[f]);
                        if union != contracts[method] {
                            contracts[method] = union;
                            for &caller in &callers[method] {
                                if in_component[caller] && !queued[caller] {
                                    queued[caller] = true;
                                    queue.push_back(caller);
                                }
                            }
                        }
                    }
                }
            }
            for &m in &members {
                let checked = check_function(&env, program, m, &contracts, &in_component, true);
                diags.extend(checked.diags);
                calls.extend(
                    checked
                        .residue
                        .calls
                        .iter()
                        .map(|(callee, matrix)| (m, *callee, matrix.clone())),
                );
                method_calls.extend(
                    checked
                        .residue
                        .method_calls
                        .iter()
                        .map(|&method| (m, method)),
                );
                residue.push((m, checked.residue));
            }
        }
        // The implementations in this component, each with the trait methods it implements.
        let method_edges: Vec<(usize, usize)> = members
            .iter()
            .flat_map(|&m| {
                env.implemented_methods(m)
                    .iter()
                    .map(move |&method| (method, m))
            })
            .collect();
        terminate::check_component(
            program,
            &members,
            calls,
            &method_calls,
            &method_edges,
            &mut diags,
        );
        for &m in &members {
            in_component[m] = false;
        }
    }
    (diags, residue)
}

/// What one function's check produced.
struct Checked {
    contract: Contract,
    diags: Vec<Diagnostic>,
    residue: Residue,
}

fn check_function(
    env: &Env<'_>,
    program: &Program,
    index: usize,
    contracts: &[Contract],
    scc: &[bool],
    report: bool,
) -> Checked {
    let DefKind::Fn {
        params,
        body: Some(body),
        ..
    } = &program.defs[index].kind
    else {
        return Checked {
            contract: Contract::default(),
            diags: Vec::new(),
            residue: Residue::default(),
        };
    };
    let (contract, diags, residue) = check_body(env, params, body, contracts, scc, report);
    Checked {
        contract,
        diags,
        residue,
    }
}
