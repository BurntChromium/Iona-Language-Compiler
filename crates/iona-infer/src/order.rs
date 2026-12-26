//! The order in which bodies are checked: bottom-up over the call graph's strongly connected
//! components, so that a callee's result is known before its callers use it.

use iona_core::{Body, DefId, DefKind, Kind, Program};

/// The indices of the bodies, each component after the components it calls. Tarjan's algorithm,
/// with an explicit stack, so the depth of the call graph costs heap, not Rust stack.
pub(crate) fn bottom_up(
    bodies: &[(DefId, Box<Body>)],
    slot_of: &[u32],
    program: &Program,
) -> Vec<usize> {
    let count = bodies.len();
    // The calls of each body, to bodies, as edges.
    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(count);
    for (_, body) in bodies {
        let mut out = Vec::new();
        for i in 0..body.len() {
            if body.kind[i] == Kind::Call {
                let callee = slot_of.get(body.payload[i] as usize).copied();
                if let Some(callee) = callee
                    && callee != u32::MAX
                {
                    out.push(callee as usize);
                }
            }
        }
        edges.push(out);
    }
    let _ = program;

    const NONE: u32 = u32::MAX;
    let mut index = vec![NONE; count];
    let mut low = vec![0u32; count];
    let mut on_stack = vec![false; count];
    let mut stack: Vec<usize> = Vec::new();
    let mut order: Vec<usize> = Vec::with_capacity(count);
    let mut next = 0u32;
    // Each frame is a body and how many of its edges are followed.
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
                    let mut component = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    component.sort_unstable();
                    order.extend(component);
                }
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
            }
        }
    }
    let _ = DefKind::Data { ctors: Vec::new() };
    order
}
