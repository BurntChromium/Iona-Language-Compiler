//! The order in which bodies are checked: bottom-up over the call graph's strongly connected
//! components, so that a callee's result is known before its callers use it.

use std::collections::HashMap;

use iona_base::scc::components;
use iona_core::{Body, DefId, Kind, SymbolId};

/// Adds an edge to the body of each method of a name.
fn named_slots(
    out: &mut Vec<usize>,
    methods: &HashMap<SymbolId, Vec<DefId>>,
    name: SymbolId,
    slot_of: &[u32],
) {
    for method in methods.get(&name).into_iter().flatten() {
        if let Some(&s) = slot_of.get(method.index())
            && s != u32::MAX
        {
            out.push(s as usize);
        }
    }
}

/// The indices of the bodies, each component after the components it calls, and the component of
/// each body. Components are taken in the order [`components`] numbers them, and each is in index
/// order. A method call's callee is not known before its receiver is typed, so it has an edge to
/// each method of its name, and a pipe stage to its candidate function as well.
pub(crate) fn bottom_up(
    bodies: &[(DefId, Box<Body>)],
    slot_of: &[u32],
    methods: &HashMap<SymbolId, Vec<DefId>>,
) -> (Vec<usize>, Vec<u32>) {
    let count = bodies.len();
    let slot = |def: u32| {
        slot_of
            .get(def as usize)
            .copied()
            .filter(|&s| s != u32::MAX)
    };
    // The calls of each body, to bodies, as edges.
    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(count);
    for (_, body) in bodies {
        let mut out = Vec::new();
        for i in 0..body.len() {
            match body.kind[i] {
                Kind::Call => out.extend(slot(body.payload[i]).map(|s| s as usize)),
                Kind::Method => {
                    let name = SymbolId::new(body.payload[i] as usize);
                    named_slots(&mut out, methods, name, slot_of);
                }
                Kind::PipeName => {
                    let offset = body.payload[i] as usize;
                    let name = SymbolId::new(body.extra[offset] as usize);
                    out.extend(slot(body.extra[offset + 1]).map(|s| s as usize));
                    named_slots(&mut out, methods, name, slot_of);
                }
                _ => {}
            }
        }
        edges.push(out);
    }
    let component = components(&edges);
    let mut order: Vec<usize> = (0..count).collect();
    order.sort_by_key(|&v| (component[v], v));
    (order, component)
}
