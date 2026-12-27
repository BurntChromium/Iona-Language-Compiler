//! The order in which bodies are checked: bottom-up over the call graph's strongly connected
//! components, so that a callee's result is known before its callers use it.

use std::collections::HashMap;

use iona_base::scc::components;
use iona_core::{Body, DefId, Kind, SymbolId};

/// The indices of the bodies, each component after the components it calls, and the component of
/// each body. Components are taken in the order [`components`] numbers them, and each is in index
/// order.
///
/// A method call's callee is not known before its receiver is typed, so a call of a name has an
/// edge to each method of that name. Those edges go through one vertex per name, which has an edge
/// to each method: a call costs one edge, and a name costs its methods once, however many calls and
/// types share it. A pipe stage also has an edge to its candidate function.
pub(crate) fn bottom_up(
    bodies: &[(DefId, Box<Body>)],
    slot_of: &[u32],
    methods: &HashMap<SymbolId, Vec<DefId>>,
) -> (Vec<usize>, Vec<u32>) {
    let count = bodies.len();
    // One vertex per method name, after the bodies, numbered in symbol order.
    let mut names: Vec<SymbolId> = methods.keys().copied().collect();
    names.sort_unstable();
    let vertex: HashMap<SymbolId, usize> = names
        .iter()
        .enumerate()
        .map(|(v, &name)| (name, count + v))
        .collect();
    let slot = |def: u32| {
        slot_of
            .get(def as usize)
            .copied()
            .filter(|&s| s != u32::MAX)
    };
    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(count + names.len());
    for (_, body) in bodies {
        let mut out = Vec::new();
        for i in 0..body.len() {
            match body.kind[i] {
                Kind::Call => out.extend(slot(body.payload[i]).map(|s| s as usize)),
                Kind::Method => {
                    let name = SymbolId::new(body.payload[i] as usize);
                    out.extend(vertex.get(&name).copied());
                }
                Kind::PipeName => {
                    let offset = body.payload[i] as usize;
                    let name = SymbolId::new(body.extra[offset] as usize);
                    out.extend(slot(body.extra[offset + 1]).map(|s| s as usize));
                    out.extend(vertex.get(&name).copied());
                }
                _ => {}
            }
        }
        edges.push(out);
    }
    for name in &names {
        let out = methods[name]
            .iter()
            .filter_map(|method| slot(method.raw()).map(|s| s as usize))
            .collect();
        edges.push(out);
    }
    let component = components(&edges);
    let component: Vec<u32> = component[..count].to_vec();
    let mut order: Vec<usize> = (0..count).collect();
    order.sort_by_key(|&v| (component[v], v));
    (order, component)
}
