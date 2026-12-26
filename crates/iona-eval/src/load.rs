//! Tables built once per program, before it runs: each body's children, each match's arm
//! dispatch, and the operation each intrinsic names.
//!
//! The children of a node are read from a table, so a step never scans a sibling's subtree.
//! A match's arms are grouped by the constructor or integer their top-level pattern tests,
//! so a value only tries the arms that can match it, and the catch-all arms.

use std::collections::HashMap;

use iona_base::{Code, Diagnostic};
use iona_core::{Body, DefId, DefKind, Kind, Program};

/// The key a value presents to a match: its constructor, or its integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Key {
    Ctor(DefId),
    Int(i64),
}

/// A match's arms, grouped. Both lists are in source order, so the first arm that matches
/// is found by merging them.
#[derive(Debug, Default)]
pub struct Dispatch {
    /// For each key, the arms (as node indices) whose top-level pattern tests it.
    pub by_key: HashMap<Key, Vec<u32>>,
    /// The arms whose top-level pattern tests nothing, such as a binder or `_`.
    pub any: Vec<u32>,
}

/// One body with its tables.
pub struct Info<'p> {
    pub body: &'p Body,
    /// `kid_start[n]..kid_start[n + 1]` are the children of node `n` in [`Info::kids`].
    kid_start: Vec<u32>,
    kids: Vec<u32>,
    /// The dispatch of each match, by the match's node index.
    pub matches: HashMap<u32, Dispatch>,
}

impl<'p> Info<'p> {
    /// The children of a node, in evaluation order.
    pub fn kids(&self, node: u32) -> &[u32] {
        let n = node as usize;
        &self.kids[self.kid_start[n] as usize..self.kid_start[n + 1] as usize]
    }
}

/// An intrinsic's operation, by the name the prelude declares it with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    Sar,
    Eq,
    Lt,
    Le,
    Ltu,
}

impl Op {
    fn from_name(name: &str) -> Option<Op> {
        Some(match name {
            "add" => Op::Add,
            "sub" => Op::Sub,
            "mul" => Op::Mul,
            "div" => Op::Div,
            "rem" => Op::Rem,
            "neg" => Op::Neg,
            "and" => Op::And,
            "or" => Op::Or,
            "xor" => Op::Xor,
            "not" => Op::Not,
            "shl" => Op::Shl,
            "shr" => Op::Shr,
            "sar" => Op::Sar,
            "eq" => Op::Eq,
            "lt" => Op::Lt,
            "le" => Op::Le,
            "ltu" => Op::Ltu,
            _ => return None,
        })
    }
}

/// Checks that every intrinsic a program declares has an implementation here. A declaration
/// without one is a user error: the program could never call it, so it is reported before the
/// run rather than faulting when called.
pub fn check_intrinsics(program: &Program) -> Vec<Diagnostic> {
    program
        .defs
        .iter()
        .filter(|def| matches!(def.kind, DefKind::Intrinsic { .. }))
        .filter(|def| Op::from_name(&def.name).is_none())
        .map(|def| {
            Diagnostic::new(
                Code::UnknownName,
                format!("no implementation of the intrinsic `{}`", def.name),
            )
            .with_primary(def.span, "this intrinsic is declared but not implemented")
            .with_note("intrinsics are implemented by the runtime, and this interpreter implements only the prelude's")
        })
        .collect()
}

/// The whole program's tables.
pub struct Loaded<'p> {
    pub program: &'p Program,
    /// The info of each function, by definition. Absent for other definitions, and for
    /// functions whose body had an error.
    pub bodies: Vec<Option<Info<'p>>>,
    /// The operation of each intrinsic, by definition. A declared intrinsic the runtime does
    /// not implement has none.
    pub ops: Vec<Option<Op>>,
    pub true_def: Option<DefId>,
    pub false_def: Option<DefId>,
    pub unit_def: Option<DefId>,
}

impl<'p> Loaded<'p> {
    pub fn new(program: &'p Program) -> Loaded<'p> {
        let mut bodies = Vec::with_capacity(program.defs.len());
        let mut ops = Vec::with_capacity(program.defs.len());
        let mut true_def = None;
        let mut false_def = None;
        let mut unit_def = None;
        for (index, def) in program.defs.iter().enumerate() {
            let id = DefId::new(index);
            match &def.kind {
                DefKind::Fn { body, .. } => {
                    bodies.push(body.as_deref().map(Info::new));
                    ops.push(None);
                }
                DefKind::Intrinsic { .. } => {
                    bodies.push(None);
                    ops.push(Op::from_name(&def.name));
                }
                DefKind::Ctor { .. } => {
                    bodies.push(None);
                    ops.push(None);
                    match def.name.as_str() {
                        "True" => true_def = Some(id),
                        "False" => false_def = Some(id),
                        "Unit" => unit_def = Some(id),
                        _ => {}
                    }
                }
                DefKind::Data { .. } => {
                    bodies.push(None);
                    ops.push(None);
                }
            }
        }
        Loaded {
            program,
            bodies,
            ops,
            true_def,
            false_def,
            unit_def,
        }
    }
}

impl<'p> Info<'p> {
    fn new(body: &'p Body) -> Info<'p> {
        let n = body.len();
        let mut kid_start = Vec::with_capacity(n + 1);
        let mut kids = Vec::new();
        let mut children = Vec::new();
        for node in 0..n {
            kid_start.push(kids.len() as u32);
            // The children of `node` tile the nodes below it, and each child's root is the last
            // node of its own subtree. Postorder gives the last child's root directly, just
            // below `node`, so the children are found from the end and then put in order.
            let first = node + 1 - body.size[node] as usize;
            let mut end = node;
            children.clear();
            while end > first {
                let root = end - 1;
                children.push(root as u32);
                end = root + 1 - body.size[root] as usize;
            }
            kids.extend(children.iter().rev());
        }
        kid_start.push(kids.len() as u32);
        let mut info = Info {
            body,
            kid_start,
            kids,
            matches: HashMap::new(),
        };
        info.build_dispatch();
        info
    }

    fn build_dispatch(&mut self) {
        let mut matches = HashMap::new();
        for node in 0..self.body.len() {
            if self.body.kind[node] != Kind::Match {
                continue;
            }
            let mut dispatch = Dispatch::default();
            for &arm in &self.kids(node as u32)[1..] {
                let pattern = self.kids(arm)[1];
                let pattern_index = pattern as usize;
                match self.body.kind[pattern_index] {
                    Kind::PCtor => {
                        let key = Key::Ctor(DefId::new(self.body.payload[pattern_index] as usize));
                        dispatch.by_key.entry(key).or_default().push(arm);
                    }
                    Kind::PLit => {
                        let value = self.body.literals[self.body.payload[pattern_index] as usize];
                        dispatch
                            .by_key
                            .entry(Key::Int(value))
                            .or_default()
                            .push(arm);
                    }
                    _ => dispatch.any.push(arm),
                }
            }
            matches.insert(node as u32, dispatch);
        }
        self.matches = matches;
    }
}
