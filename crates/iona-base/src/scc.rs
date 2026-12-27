//! Strongly connected components of a directed graph, by Tarjan's algorithm with an explicit
//! stack, so the depth of the graph costs heap, not Rust stack.

/// The component of each node, numbered in the order the components are finished. Tarjan's
/// algorithm finishes a component only after every component it reaches, so a component's number
/// is smaller than the numbers of the components that reach it: taking the components in number
/// order visits each one after the components it calls.
///
/// `edges[v]` lists the nodes `v` has an edge to. The cost is linear in the nodes and edges.
pub fn components(edges: &[Vec<usize>]) -> Vec<u32> {
    const NONE: u32 = u32::MAX;
    let count = edges.len();
    let mut index = vec![NONE; count];
    let mut low = vec![0u32; count];
    let mut on_stack = vec![false; count];
    let mut component = vec![NONE; count];
    let mut stack: Vec<usize> = Vec::new();
    let mut next = 0u32;
    let mut components = 0u32;
    // Each frame is a node and how many of its edges are followed.
    let mut frames: Vec<(usize, usize)> = Vec::new();
    for root in 0..count {
        if index[root] != NONE {
            continue;
        }
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        frames.push((root, 0));
        while let Some(&(v, edge)) = frames.last() {
            if edge < edges[v].len() {
                let w = edges[v][edge];
                if let Some(top) = frames.last_mut() {
                    top.1 += 1;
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
                if low[v] == index[v] {
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        component[w] = components;
                        if w == v {
                            break;
                        }
                    }
                    components += 1;
                }
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
            }
        }
    }
    component
}

#[cfg(test)]
mod tests {
    use super::components;

    #[test]
    fn callees_are_numbered_before_callers() {
        // 0 -> 1 -> 2 -> 1 (a cycle), 0 -> 3, 3 is alone, and 4 calls itself.
        let edges = vec![vec![1, 3], vec![2], vec![1], vec![], vec![4]];
        let c = components(&edges);
        assert_eq!(c[1], c[2]);
        assert_ne!(c[0], c[1]);
        assert_ne!(c[3], c[1]);
        assert!(c[1] < c[0] && c[3] < c[0]);
        assert_ne!(c[4], c[0]);
    }

    #[test]
    fn a_long_chain_costs_no_recursion() {
        let n = 200_000;
        let edges: Vec<Vec<usize>> = (0..n)
            .map(|v| if v + 1 < n { vec![v + 1] } else { vec![] })
            .collect();
        let c = components(&edges);
        assert_eq!(c[n - 1], 0);
        assert_eq!(c[0], (n - 1) as u32);
    }
}
