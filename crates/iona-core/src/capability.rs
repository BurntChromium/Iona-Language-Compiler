//! The capability of each declared data type, decided once on the core's types before any
//! later phase reads it, and the recursive group each data type belongs to.
//!
//! A data type is owned when it is recursive, meaning it lies on a cycle of the declaration
//! graph, or when one of its fields is an owned data type. Every other data type is plain:
//! its capability is the meet of its fields, and all fields are plain. Plain values are copied,
//! owned values are not. References and `Int` are always plain.
//!
//! A recursive group is a strongly connected component of the same graph. Each definition is
//! given the representative of its group, which is a member of it, so two types are in one group
//! exactly when each reaches the other through fields. Lowering carries the groups to SIR, where
//! the glue of a group is generated once.
//!
//! The walk is linear: an iterative Tarjan pass finds the components, then a worklist over the
//! reverse field edges marks every type that contains an owned one.

use crate::ids::DefId;
use crate::program::{DefKind, Program};
use crate::types::Ty;

/// Decides the capability and the recursive group of every definition in `program`, and stores
/// them there.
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

    let group = components(&edges);
    let mut size = vec![0usize; n];
    for &g in &group {
        size[g] += 1;
    }
    let recursive: Vec<bool> = (0..n)
        .map(|d| size[group[d]] > 1 || edges[d].contains(&d))
        .collect();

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
    program.group = group.into_iter().map(DefId::new).collect();
}

/// The representative of each node's strongly connected component: a member of the component,
/// the one Tarjan's search started it from. Iterative, so a long chain cannot overflow the stack.
fn components(edges: &[Vec<usize>]) -> Vec<usize> {
    let n = edges.len();
    const NONE: usize = usize::MAX;
    let mut index = vec![NONE; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut group = vec![NONE; n];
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
                    loop {
                        let w = stack.pop().expect("the root is on the stack");
                        on_stack[w] = false;
                        group[w] = v;
                        if w == v {
                            break;
                        }
                    }
                }
            }
        }
    }
    group
}

#[cfg(test)]
mod tests {
    use super::components;

    #[test]
    fn groups_cycles_and_singletons() {
        // 0 -> 1 -> 0 is a cycle; 2 -> 2 a self loop; 3 -> 0 is not on one.
        let edges = vec![vec![1], vec![0], vec![2], vec![0]];
        let group = components(&edges);
        assert_eq!(group[0], group[1]);
        assert_ne!(group[0], group[3]);
        assert_eq!(group[2], 2);
        assert_eq!(group[3], 3);
    }
}
