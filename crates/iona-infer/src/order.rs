//! The order in which bodies are checked: bottom-up over the call graph's strongly connected
//! components, so that a callee's result is known before its callers use it.

use iona_base::scc::components;
use iona_core::{Body, DefId, Kind};

/// The indices of the bodies, each component after the components it calls, and the component of
/// each body. Components are taken in the order [`components`] numbers them, and each is in index
/// order.
pub(crate) fn bottom_up(bodies: &[(DefId, Box<Body>)], slot_of: &[u32]) -> (Vec<usize>, Vec<u32>) {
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
    let component = components(&edges);
    let mut order: Vec<usize> = (0..count).collect();
    order.sort_by_key(|&v| (component[v], v));
    let component = component.into_iter().map(|c| c as u32).collect();
    (order, component)
}
