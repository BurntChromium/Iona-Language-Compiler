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

/// Checks every function of a program, and leaves each body's residue in the program. The
/// program must have been read without errors.
pub fn check(program: &mut Program) -> Vec<Diagnostic> {
    let mut diags = modes::decide_program(program);
    let (analyzed, residue) = analyze(program);
    diags.extend(analyzed);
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
    for component in strongly_connected(&callees) {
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
            let computed = check_function(&env, program, f, &contracts, false).contract;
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
        for &m in &members {
            let checked = check_function(&env, program, m, &contracts, true);
            diags.extend(checked.diags);
            residue.push((m, checked.residue));
        }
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
    let (contract, diags, residue) = check_body(env, params, disjoint, body, contracts, report);
    Checked {
        contract,
        diags,
        residue,
    }
}

/// The strongly connected components of a graph, callees first: a component appears after every
/// component it has an edge to. Iterative, so that a deep call chain does not recurse.
fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let n = edges.len();
    let mut index = vec![UNSEEN; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut out = Vec::new();
    let mut counter = 0usize;
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on_stack[root] = true;
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        while let Some(&(v, next)) = work.last() {
            if next < edges[v].len() {
                work.last_mut().expect("the work list is not empty").1 += 1;
                let w = edges[v][next];
                if index[w] == UNSEEN {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    work.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if low[v] == index[v] {
                    let mut component = Vec::new();
                    loop {
                        let w = stack.pop().expect("the root is on the stack");
                        on_stack[w] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(component);
                }
                if let Some(&(parent, _)) = work.last() {
                    low[parent] = low[parent].min(low[v]);
                }
            }
        }
    }
    out
}
