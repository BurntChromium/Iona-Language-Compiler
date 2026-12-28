//! The state of one body's ownership check: the places references can point into, the kills
//! that have happened to them, and the entry of each local.
//!
//! Places form one trie per root (a local, or an abstract parameter root). A node is a place,
//! its parent is the place it was reached from. A kill is a timestamp at a node, so a reference
//! is dead when some kill at a related node is later than its creation. A kill never visits
//! the references it affects: a check walks the references' own ancestors, which is the depth
//! of the place, and two maxima kept on each ancestor cover the descendants.
//!
//! Two rules keep the trie finite and the check fast. A place whose type is already among its
//! ancestors' types is still a node, but it is a summary: it stands for the place and everything
//! below it, and nothing is extended past it. So the depth under one root is bounded by the
//! number of types, and the summary's siblings stay precise. A reference holds at most
//! `ORIGIN_CAP` origins; beyond that they merge into one summary per root, and past that into a
//! single origin that every kill reaches.

use std::collections::HashMap;
use std::rc::Rc;

use iona_base::Span;
use iona_core::{RefMode, TypeId};

/// The node of an origin that stands for any place at all.
pub const ANY: u32 = u32::MAX;
const NONE: u32 = u32::MAX;
/// The most origins one reference keeps before they are merged.
pub const ORIGIN_CAP: usize = 8;

/// A place a reference points into, with the time it was created.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Origin {
    pub node: u32,
    pub time: u32,
    /// The place stands for everything under `node`, not just `node` itself.
    pub summary: bool,
}

/// What a kill was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CauseKind {
    Moved,
    Written,
    Dropped,
}

/// The latest kill at a place: when it happened, where, and what it was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cause {
    pub time: u32,
    pub span: Span,
    pub kind: CauseKind,
}

/// The constructor of a step into a buffer's element. The index is a value, so the element stands for
/// the path `[*]` of the buffer: a write to the buffer kills it, and a write inside one element does
/// not kill a reference to the element itself.
pub const ELEMENT: u32 = u32::MAX;

/// The constructor of a step from a buffer to its contents, the place a slice borrows. A slice is a
/// step below its buffer, so a write of the buffer (a pop, grow, delete or overwrite) kills the slice,
/// while a write to an element does not. Every element reference of a buffer, a slice's or not, is
/// reached through this step, so an element write through either path kills the other. The step is
/// typed as the buffer it leaves, which is what the element step under it reads the element from.
pub const CONTENTS: u32 = u32::MAX - 1;

/// One step into a place: a constructor and a field of it, and the field's type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Step {
    pub ctor: u32,
    pub field: u32,
    pub ty: TypeId,
}

/// The state of a local.
#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    Owned,
    Ref {
        mode: RefMode,
        origins: Rc<[Origin]>,
        span: Span,
    },
    /// The local cannot be used. `None` means the error was already reported, and later uses
    /// are not reported again.
    Dead(Option<Cause>),
}

/// A kill to apply: a consume of a place, or a write to one.
#[derive(Clone, Debug)]
pub enum Event {
    Consume {
        node: u32,
        time: u32,
        span: Span,
        kind: CauseKind,
    },
    Write {
        node: u32,
        time: u32,
        span: Span,
        /// The written type's payload types, for the alias kill. Present only for abstract roots.
        payloads: Option<Rc<[TypeId]>>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    ConsumeHere,
    WriteHere,
    ConsumeDesc,
    AnyDesc,
}

#[derive(Debug)]
struct Node {
    parent: u32,
    root: u32,
    depth: u32,
    ty: TypeId,
    step: Option<Step>,
    consume_here: Option<Cause>,
    write_here: Option<Cause>,
    consume_desc: Option<Cause>,
    any_desc: Option<Cause>,
}

#[derive(Debug)]
enum Undo {
    Slot {
        node: u32,
        slot: Slot,
        old: Option<Cause>,
    },
    Any(Option<Cause>),
    Bucket {
        key: (u32, TypeId),
        old: Option<Cause>,
    },
    Local {
        id: u32,
        old: Option<Entry>,
    },
}

/// The mutable state of one body's check.
pub struct Store {
    nodes: Vec<Node>,
    children: HashMap<(u32, Step), u32>,
    roots: HashMap<u32, u32>,
    /// The first abstract root id: locals are roots below it, parameter roots from it on.
    pub local_count: u32,
    /// Kills of any place, for origins that stand for everything.
    any: Option<Cause>,
    /// Latest alias kill, by written abstract root and the type of the place it reached.
    buckets: HashMap<(u32, TypeId), Cause>,
    /// The abstract roots that have ever written a bucket of each type. A use asks only these, not
    /// every parameter, so its cost does not grow with the parameters a body has.
    bucket_roots: HashMap<TypeId, Vec<u32>>,
    /// Pairs of abstract roots this body declares disjoint, smaller id first.
    disjoint: std::collections::HashSet<(u32, u32)>,
    pub locals: Vec<Option<Entry>>,
    /// The locals that were ever bound to an owned value, on any path. An early exit may hold any
    /// of them, so Own's residue lists them once for the whole body.
    owned_ever: Vec<bool>,
    undo: Vec<Undo>,
    /// Whether changes are recorded for a rollback. True while a match is open.
    pub logging: bool,
    pub events: Vec<Event>,
    clock: u32,
}

impl Store {
    pub fn new(local_count: u32, disjoint: Vec<(u32, u32)>) -> Self {
        Store {
            nodes: Vec::new(),
            children: HashMap::new(),
            roots: HashMap::new(),
            local_count,
            any: None,
            buckets: HashMap::new(),
            bucket_roots: HashMap::new(),
            disjoint: disjoint.into_iter().collect(),
            locals: vec![None; local_count as usize],
            owned_ever: vec![false; local_count as usize],
            undo: Vec::new(),
            logging: false,
            events: Vec::new(),
            clock: 0,
        }
    }

    /// A fresh time. Kills and creations are ordered by it.
    pub fn tick(&mut self) -> u32 {
        self.clock += 1;
        self.clock
    }

    pub fn is_abstract(&self, root: u32) -> bool {
        root >= self.local_count
    }

    /// The abstract root of parameter `param`.
    pub fn param_root(&self, param: u32) -> u32 {
        self.local_count + param
    }

    /// Whether two abstract roots are declared disjoint.
    pub fn declared_disjoint(&self, a: u32, b: u32) -> bool {
        let pair = (a.min(b), a.max(b));
        self.disjoint.contains(&pair)
    }

    /// The root node of `root`, created on first use with the type of the whole root.
    pub fn root_node(&mut self, root: u32, ty: TypeId) -> u32 {
        if let Some(&node) = self.roots.get(&root) {
            return node;
        }
        let node = self.push_node(NONE, root, 0, ty, None);
        self.roots.insert(root, node);
        node
    }

    fn push_node(
        &mut self,
        parent: u32,
        root: u32,
        depth: u32,
        ty: TypeId,
        step: Option<Step>,
    ) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(Node {
            parent,
            root,
            depth,
            ty,
            step,
            consume_here: None,
            write_here: None,
            consume_desc: None,
            any_desc: None,
        });
        index
    }

    /// The type of the place a node names.
    pub fn ty_of(&self, node: u32) -> TypeId {
        self.nodes[node as usize].ty
    }

    pub fn root_of(&self, node: u32) -> u32 {
        self.nodes[node as usize].root
    }

    /// Whether `a` is `b` or one of its ancestors.
    pub fn is_ancestor_or_self(&self, a: u32, b: u32) -> bool {
        let depth_a = self.nodes[a as usize].depth;
        let mut cur = b;
        while cur != NONE && self.nodes[cur as usize].depth > depth_a {
            cur = self.nodes[cur as usize].parent;
        }
        cur == a
    }

    /// The steps from the root to `node`, in order.
    pub fn steps_of(&self, node: u32) -> Vec<Step> {
        let mut out = Vec::new();
        let mut cur = node;
        while cur != NONE {
            let n = &self.nodes[cur as usize];
            if let Some(step) = n.step {
                out.push(step);
            }
            cur = n.parent;
        }
        out.reverse();
        out
    }

    /// Extends an origin by one step. The step's type is checked against the types already on
    /// the path, including the parent's. A repeat makes the new node itself a summary: it
    /// stands for the place and everything below it, and nothing is extended past it. The
    /// parent and the siblings of the repeating step stay precise.
    pub fn extend(&mut self, origin: Origin, step: Step, now: u32) -> Origin {
        if origin.node == ANY || origin.summary {
            return Origin {
                time: now,
                ..origin
            };
        }
        let parent = origin.node;
        // The contents step has its buffer's type, so it is not a repeat of that type: only the
        // element type, and the types inside it, can repeat.
        let repeats = step.ctor != CONTENTS && self.type_on_path(parent, step.ty);
        let key = (parent, step);
        let node = match self.children.get(&key) {
            Some(&node) => node,
            None => {
                let p = &self.nodes[parent as usize];
                let (root, depth) = (p.root, p.depth + 1);
                let node = self.push_node(parent, root, depth, step.ty, Some(step));
                self.children.insert(key, node);
                node
            }
        };
        Origin {
            node,
            time: now,
            summary: repeats,
        }
    }

    /// Whether `ty` is the type of `node` or of one of its ancestors.
    fn type_on_path(&self, node: u32, ty: TypeId) -> bool {
        let mut cur = node;
        while cur != NONE {
            if self.nodes[cur as usize].ty == ty {
                return true;
            }
            cur = self.nodes[cur as usize].parent;
        }
        false
    }

    /// The step as it applies from the place `cur` names: its type is `retype` of that place's
    /// type. A step recorded in a callee's contract has the callee's declared type, which an
    /// instance does not share, so each extension reads the type again from the actual parent.
    fn retyped(&self, cur: Origin, step: Step, retype: &impl Fn(TypeId, Step) -> TypeId) -> Step {
        if cur.node == ANY {
            return step;
        }
        let parent = self.nodes[cur.node as usize].ty;
        Step {
            ty: retype(parent, step),
            ..step
        }
    }

    /// Extends each origin by the same steps, each step typed by `retype` from the place it
    /// extends.
    pub fn extend_all(
        &mut self,
        origins: &[Origin],
        steps: &[Step],
        now: u32,
        retype: impl Fn(TypeId, Step) -> TypeId,
    ) -> Vec<Origin> {
        origins
            .iter()
            .map(|&o| {
                let mut cur = Origin { time: now, ..o };
                for &step in steps {
                    let step = self.retyped(cur, step, &retype);
                    cur = self.extend(cur, step, now);
                }
                cur
            })
            .collect()
    }

    /// The origins a binder takes from a value: the same registrations, each extended by the
    /// steps and keeping its creation time. Binding borrows nothing, so a kill between the
    /// borrow and the binding, such as one in a match arm the binding joins, still applies.
    pub fn extend_kept(
        &mut self,
        origins: &[Origin],
        steps: &[Step],
        retype: impl Fn(TypeId, Step) -> TypeId,
    ) -> Vec<Origin> {
        origins
            .iter()
            .map(|&o| {
                let mut cur = o;
                for &step in steps {
                    let step = self.retyped(cur, step, &retype);
                    cur = self.extend(cur, step, cur.time);
                }
                cur
            })
            .collect()
    }

    /// The first kill that makes `origin` dead, if any.
    pub fn dead(&self, origin: Origin) -> Option<Cause> {
        let c = origin.time;
        let later = |slot: Option<Cause>| slot.filter(|k| k.time > c);
        if origin.node == ANY {
            return later(self.any);
        }
        let node = origin.node;
        // The node itself and its ancestors.
        let mut cur = node;
        let mut own = true;
        while cur != NONE {
            let n = &self.nodes[cur as usize];
            if own {
                if let Some(k) = later(n.consume_here) {
                    return Some(k);
                }
                if origin.summary
                    && let Some(k) = later(n.write_here)
                {
                    return Some(k);
                }
            } else {
                if let Some(k) = later(n.consume_here) {
                    return Some(k);
                }
                if let Some(k) = later(n.write_here) {
                    return Some(k);
                }
            }
            own = false;
            cur = n.parent;
        }
        // Kills of the places under this one: a summary covers writes too.
        let n = &self.nodes[node as usize];
        let below = if origin.summary {
            n.any_desc
        } else {
            n.consume_desc
        };
        if let Some(k) = later(below) {
            return Some(k);
        }
        // Alias kills through another abstract root. The reference lies inside each type on its
        // path, so a write of any of them under another root kills it.
        let root = n.root;
        if self.is_abstract(root) {
            let mut cur = node;
            while cur != NONE {
                let at = &self.nodes[cur as usize];
                if let Some(others) = self.bucket_roots.get(&at.ty) {
                    for &other in others {
                        if other == root || self.declared_disjoint(other, root) {
                            continue;
                        }
                        if let Some(k) = self.buckets.get(&(other, at.ty)).filter(|k| k.time > c) {
                            return Some(*k);
                        }
                    }
                }
                cur = at.parent;
            }
        }
        None
    }

    /// Whether two origins may name overlapping places. Different locals never overlap; two
    /// abstract roots overlap unless this body declares them disjoint.
    pub fn overlap(&self, a: Origin, b: Origin) -> bool {
        if a.node == ANY || b.node == ANY {
            return true;
        }
        let (ra, rb) = (self.root_of(a.node), self.root_of(b.node));
        if ra != rb {
            return self.is_abstract(ra) && self.is_abstract(rb) && !self.declared_disjoint(ra, rb);
        }
        self.is_ancestor_or_self(a.node, b.node) || self.is_ancestor_or_self(b.node, a.node)
    }

    /// Applies a kill. It is recorded for a later re-application when a match is open.
    pub fn apply(&mut self, event: Event) {
        if self.logging {
            self.events.push(event.clone());
        }
        match event {
            Event::Consume {
                node,
                time,
                span,
                kind,
            } => {
                let cause = Cause { time, span, kind };
                self.set_any(cause);
                if node == ANY {
                    return;
                }
                self.set_slot(node, Slot::ConsumeHere, cause);
                self.mark_ancestors(node, cause, true);
            }
            Event::Write {
                node,
                time,
                span,
                payloads,
            } => {
                let cause = Cause {
                    time,
                    span,
                    kind: CauseKind::Written,
                };
                self.set_any(cause);
                if node == ANY {
                    return;
                }
                self.set_slot(node, Slot::WriteHere, cause);
                self.mark_ancestors(node, cause, false);
                if let Some(payloads) = payloads {
                    let root = self.root_of(node);
                    for &t in payloads.iter() {
                        self.set_bucket((root, t), cause);
                    }
                }
            }
        }
    }

    /// Records a kill on every ancestor, for the maxima over descendants.
    fn mark_ancestors(&mut self, node: u32, cause: Cause, consume: bool) {
        let mut cur = self.nodes[node as usize].parent;
        while cur != NONE {
            if consume {
                self.set_slot(cur, Slot::ConsumeDesc, cause);
            }
            self.set_slot(cur, Slot::AnyDesc, cause);
            cur = self.nodes[cur as usize].parent;
        }
    }

    fn set_slot(&mut self, node: u32, slot: Slot, cause: Cause) {
        let n = &mut self.nodes[node as usize];
        let field = match slot {
            Slot::ConsumeHere => &mut n.consume_here,
            Slot::WriteHere => &mut n.write_here,
            Slot::ConsumeDesc => &mut n.consume_desc,
            Slot::AnyDesc => &mut n.any_desc,
        };
        if field.is_none_or(|old| old.time < cause.time) {
            let old = *field;
            *field = Some(cause);
            if self.logging {
                self.undo.push(Undo::Slot { node, slot, old });
            }
        }
    }

    fn set_any(&mut self, cause: Cause) {
        if self.any.is_none_or(|old| old.time < cause.time) {
            let old = self.any;
            self.any = Some(cause);
            if self.logging {
                self.undo.push(Undo::Any(old));
            }
        }
    }

    fn set_bucket(&mut self, key: (u32, TypeId), cause: Cause) {
        let old = self.buckets.get(&key).copied();
        if old.is_none() {
            let roots = self.bucket_roots.entry(key.1).or_default();
            if !roots.contains(&key.0) {
                roots.push(key.0);
            }
        }
        if old.is_none_or(|o| o.time < cause.time) {
            self.buckets.insert(key, cause);
            if self.logging {
                self.undo.push(Undo::Bucket { key, old });
            }
        }
    }

    /// Sets a local's entry, recording the old one when a match is open.
    fn note_owned(&mut self, id: u32, entry: &Entry) {
        if matches!(entry, Entry::Owned) {
            self.owned_ever[id as usize] = true;
        }
    }

    /// The locals that were bound to an owned value on some path, in increasing order.
    pub fn owned_locals(&self) -> Vec<u32> {
        (0..self.local_count)
            .filter(|&id| self.owned_ever[id as usize])
            .collect()
    }

    pub fn set_local(&mut self, id: u32, entry: Entry) {
        self.note_owned(id, &entry);
        let old = self.locals[id as usize].replace(entry);
        if self.logging {
            self.undo.push(Undo::Local { id, old });
        }
    }

    /// Ends a local's scope: it is no longer bound. Logged like any change, so an arm that bound
    /// a local records it as unbound, and the join of the arms agrees about it.
    pub fn end_local(&mut self, id: u32) {
        let old = self.locals[id as usize].take();
        if self.logging {
            self.undo.push(Undo::Local { id, old });
        }
    }

    /// Binds a pattern's or a `let`'s local. Logged like any change while a match is open: the local
    /// may end inside an arm, and the rollback that closes the arm must find it unbound again, not
    /// bound to the entry it had when it ended.
    pub fn bind_local(&mut self, id: u32, entry: Entry) {
        self.note_owned(id, &entry);
        let old = self.locals[id as usize].replace(entry);
        if self.logging {
            self.undo.push(Undo::Local { id, old });
        }
    }

    pub fn mark(&self) -> usize {
        self.undo.len()
    }

    /// The locals whose entries changed since `mark`, each once.
    pub fn touched_since(&self, mark: usize) -> Vec<u32> {
        let mut out: Vec<u32> = self.undo[mark..]
            .iter()
            .filter_map(|u| match u {
                Undo::Local { id, .. } => Some(*id),
                _ => None,
            })
            .collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Undoes every change recorded since `mark`.
    pub fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            match self.undo.pop().expect("the log is longer than the mark") {
                Undo::Slot { node, slot, old } => {
                    let n = &mut self.nodes[node as usize];
                    let field = match slot {
                        Slot::ConsumeHere => &mut n.consume_here,
                        Slot::WriteHere => &mut n.write_here,
                        Slot::ConsumeDesc => &mut n.consume_desc,
                        Slot::AnyDesc => &mut n.any_desc,
                    };
                    *field = old;
                }
                Undo::Any(old) => self.any = old,
                Undo::Bucket { key, old } => match old {
                    Some(cause) => {
                        self.buckets.insert(key, cause);
                    }
                    None => {
                        self.buckets.remove(&key);
                    }
                },
                Undo::Local { id, old } => self.locals[id as usize] = old,
            }
        }
    }

    /// Reduces a list of origins to at most `ORIGIN_CAP`. Origins of one root merge into their
    /// lowest common ancestor as a summary, which keeps the earliest creation time. If the roots
    /// still exceed the cap, everything merges into the origin that every kill reaches.
    pub fn cap(&self, mut origins: Vec<Origin>) -> Vec<Origin> {
        origins.sort_by_key(|o| (o.node, o.time, o.summary));
        origins.dedup();
        if origins.len() <= ORIGIN_CAP {
            return origins;
        }
        // Group the origins by root in one sort, so the cost is n log n in the number of origins.
        // Each group keeps the position of its first origin, and the groups come out in that
        // order, as the origins were listed.
        let mut any = false;
        let mut tagged: Vec<(u32, usize, Origin)> = Vec::with_capacity(origins.len());
        for (pos, o) in origins.iter().enumerate() {
            if o.node == ANY {
                any = true;
                continue;
            }
            tagged.push((self.root_of(o.node), pos, *o));
        }
        tagged.sort_unstable_by_key(|&(root, pos, _)| (root, pos));
        let mut groups: Vec<(usize, Origin)> = Vec::new();
        let mut i = 0;
        while i < tagged.len() {
            let root = tagged[i].0;
            let first = tagged[i].1;
            let mut merged = Origin {
                node: tagged[i].2.node,
                time: tagged[i].2.time,
                summary: true,
            };
            i += 1;
            while i < tagged.len() && tagged[i].0 == root {
                let o = tagged[i].2;
                merged.node = self.lca(merged.node, o.node);
                merged.time = merged.time.min(o.time);
                i += 1;
            }
            groups.push((first, merged));
        }
        groups.sort_unstable_by_key(|&(first, _)| first);
        if any || groups.len() > ORIGIN_CAP {
            let time = origins.iter().map(|o| o.time).min().unwrap_or(0);
            return vec![Origin {
                node: ANY,
                time,
                summary: true,
            }];
        }
        groups.into_iter().map(|(_, o)| o).collect()
    }

    fn lca(&self, mut a: u32, mut b: u32) -> u32 {
        while a != b {
            let (da, db) = (self.nodes[a as usize].depth, self.nodes[b as usize].depth);
            if da >= db {
                a = self.nodes[a as usize].parent;
            } else {
                b = self.nodes[b as usize].parent;
            }
            if a == NONE || b == NONE {
                return NONE;
            }
        }
        a
    }
}
