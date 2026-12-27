//! The ownership pass: the driver that orders the functions and iterates their contracts, and
//! the body check it runs on each.

mod diag;
mod env;
mod modes;
mod store;
mod walk;

use std::collections::VecDeque;

use iona_base::Diagnostic;
use iona_core::{DefKind, Kind, Program, Ty};

use env::Env;
use walk::{Contract, Residue, check_body};

use crate::terminate::{self, Matrix};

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
    for def in &program.defs {
        if let DefKind::Ctor { fields, .. } = &def.kind {
            for field in fields.iter() {
                let Some(ty) = field.ty else { continue };
                if matches!(program.types.get(ty), Ty::Ref(..)) {
                    diags.push(diag::stored_reference(&field.name, field.span));
                }
            }
        }
    }

    let n = program.defs.len();
    let has_body =
        |index: usize| matches!(&program.defs[index].kind, DefKind::Fn { body: Some(_), .. });
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (index, def) in program.defs.iter().enumerate() {
        if let DefKind::Fn {
            body: Some(body), ..
        } = &def.kind
        {
            for i in 0..body.len() {
                if body.kind[i] == Kind::Call {
                    let callee = body.payload[i] as usize;
                    if callee < n && has_body(callee) {
                        callees[index].push(callee);
                    }
                    // A trait method's effects are those of its implementations, so a caller is
                    // checked after each of them.
                    if callee < n {
                        callees[index].extend_from_slice(env.implementations(callee));
                    }
                }
            }
            callees[index].sort_unstable();
            callees[index].dedup();
        }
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
        // Iterate the component until no contract grows. Each contract only grows, and its
        // paths are bounded by the cut at a repeated type, so this terminates.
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
            }
        }
        let mut calls: Vec<(usize, usize, Matrix)> = Vec::new();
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
            residue.push((m, checked.residue));
        }
        terminate::check_component(program, &members, calls, &mut diags);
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
        disjoint,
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
    let (contract, diags, residue) =
        check_body(env, params, disjoint, body, contracts, scc, report);
    Checked {
        contract,
        diags,
        residue,
    }
}
