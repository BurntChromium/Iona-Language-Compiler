//! The capability of each declared data type, decided once on the core's types before any
//! later phase reads it.
//!
//! A data type is owned when it is recursive, meaning it lies on a cycle of the declaration
//! graph, or when one of its fields is an owned data type. Every other data type is plain:
//! its capability is the meet of its fields, and all fields are plain. Plain values are copied,
//! owned values are not. References and `Int` are always plain.
//!
//! The walk is linear: an iterative Tarjan pass finds the recursive types, then a worklist over
//! the reverse field edges marks every type that contains an owned one.

use crate::program::{DefKind, Program};
use crate::types::Ty;

/// Decides the capability of every data definition in `program`, and stores it there.
pub fn compute(program: &mut Program) {
    let n = program.defs.len();
    // The data-to-data field edges, as adjacency lists over definition indices.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut is_data = vec![false; n];
    for (d, def) in program.defs.iter().enumerate() {
        let DefKind::Data { ctors } = &def.kind else {
            continue;
        };
        is_data[d] = true;
        for ctor in ctors {
            let DefKind::Ctor { fields, .. } = &program.defs[ctor.index()].kind else {
                continue;
            };
            for field in fields.iter() {
                let Some(ty) = field.ty else { continue };
                if let Ty::Data(e) = program.types.get(ty) {
                    edges[d].push(e.index());
                }
            }
        }
    }

    let recursive = recursive_nodes(&edges);

    // Reverse edges, so that an owned type marks the types that contain it.
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (d, outs) in edges.iter().enumerate() {
        for &e in outs {
            rev[e].push(d);
        }
    }
    let mut owned = vec![false; n];
    let mut work = Vec::new();
    for d in 0..n {
        if is_data[d] && recursive[d] {
            owned[d] = true;
            work.push(d);
        }
    }
    while let Some(e) = work.pop() {
        for &d in &rev[e] {
            if !owned[d] {
                owned[d] = true;
                work.push(d);
            }
        }
    }
    program.owned = owned;
}

/// The nodes that lie on a cycle: those in a strongly connected component of more than one
/// node, or with an edge to themselves. Iterative Tarjan, so a long chain cannot overflow the
/// stack.
fn recursive_nodes(edges: &[Vec<usize>]) -> Vec<bool> {
    let n = edges.len();
    const NONE: usize = usize::MAX;
    let mut index = vec![NONE; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut recursive = vec![false; n];
    let mut next = 0usize;
    // Each frame is a node and the position of its next edge.
    let mut frames: Vec<(usize, usize)> = Vec::new();
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        frames.push((root, 0));
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut pos)) = frames.last_mut() {
            if *pos < edges[v].len() {
                let w = edges[v][*pos];
                *pos += 1;
                if w == v {
                    recursive[v] = true;
                }
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut members = Vec::new();
                    loop {
                        let w = stack.pop().expect("the root is on the stack");
                        on_stack[w] = false;
                        members.push(w);
                        if w == v {
                            break;
                        }
                    }
                    if members.len() > 1 {
                        for w in members {
                            recursive[w] = true;
                        }
                    }
                }
            }
        }
    }
    recursive
}

#[cfg(test)]
mod tests {
    use super::recursive_nodes;

    #[test]
    fn finds_cycles_and_self_loops_only() {
        // 0 -> 1 -> 0 is a cycle; 2 -> 2 a self loop; 3 -> 0 is not on one.
        let edges = vec![vec![1], vec![0], vec![2], vec![0]];
        assert_eq!(recursive_nodes(&edges), vec![true, true, true, false]);
    }
}
