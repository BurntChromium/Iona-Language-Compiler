//! The body a surface program is decided in: one entry per node, with its children in evaluation
//! order. Reading a postorder body into the tree and writing it back costs time linear in the body,
//! and a temporary is added by editing the tree, so no node's position is computed twice.

use iona_base::Span;
use iona_core::{Body, Kind, MoveWhy, NO_INST, Named, RefMode, TypeId, UseMode};

/// The context a node is in: what its value is for. Decided top-down, before any mode is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ctx {
    /// Not an operand: a marker, a pattern, or a node whose context nothing reads.
    Plain,
    /// A value is expected. The reason is what a move from here would say.
    Value(MoveWhy),
    /// A reference of this mode is expected.
    Ref(RefMode),
    /// The scrutinee of a match: its mode is decided by the match.
    Scrut,
    /// The target of an assignment: a place that is written.
    Target,
    /// The base of a path: the path's top node decides the mode.
    Chain,
    /// The value of a `let` whose binder is a plain name. The local holds what the value is, so a
    /// reference is kept as it is, at the value and at each of its tails (the arms of a match, the
    /// body of a let). A place in this context is read as a value bound by a let.
    Holds,
}

/// Facts about a node's subtree that the contexts and the modes read. Each is decided from the
/// node's children, which are decided first, so a fact is read in constant time. They are set
/// when a node is made, and in postorder when a body is read (see `context::summarize`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Summary {
    /// Whether the node's value is a reference: a match when every arm is, a let, an arm or a
    /// sequence when its tail is, and any other node by its type.
    pub reference: bool,
    /// Whether the node is a call that lends a reference out of an operand's temporary.
    pub lends: bool,
    /// The type the node has once it is bound to a local: the type of its tail, which is the first
    /// value arm of a match, and the node's own type otherwise.
    pub tail_ty: TypeId,
    /// The node a path starts from, its leftmost node. A node that is not a path is its own root.
    pub root: u32,
}

/// One node of the tree.
#[derive(Debug)]
pub(super) struct TNode {
    pub kind: Kind,
    pub payload: u32,
    pub origin: Span,
    pub ty: TypeId,
    /// The instantiation of the node, carried through unchanged: see `Body::inst`.
    pub inst: u32,
    pub mode: Option<UseMode>,
    /// The children, in evaluation order. Tree indices, not body indices.
    pub kids: Vec<u32>,
    pub ctx: Ctx,
    pub summary: Summary,
    /// Whether the operands this node needs bound have been collected by an enclosing node, so the
    /// collection need not walk it again.
    pub collected: bool,
}

impl Summary {
    /// The summary of a node with no children that decide anything: a leaf of type `ty` at `index`.
    /// The reference fact is set by `context::summarize`, which every node is given before it is read.
    pub fn leaf(ty: TypeId, index: u32) -> Summary {
        Summary {
            reference: false,
            lends: false,
            tail_ty: ty,
            root: index,
        }
    }
}

/// A body as a tree. Nodes are never removed: a temporary adds nodes, and a node whose place
/// changes is replaced in its parent.
pub(super) struct Tree {
    pub nodes: Vec<TNode>,
    pub root: u32,
    pub extra: Vec<u32>,
    pub literals: Vec<i64>,
    pub local_count: u32,
    pub param_count: u32,
    pub local_names: Vec<String>,
    /// Whether each local is a temporary: a value the source does not name. Its name is only what
    /// it copies, for messages that have to say something.
    pub local_temporary: Vec<bool>,
    /// The declared type of each local, once it is bound. A binder of a match by reference has its
    /// reference type here.
    pub local_ty: Vec<Option<TypeId>>,
    pub local_span: Vec<Option<Span>>,
    /// Whether each local is a binder of an arm of a match on a place. Such a binder is a reference
    /// or a copy as the match's mode decides; a binder of a match on any other expression is owned.
    pub arm_binder: Vec<bool>,
    /// The moves the decisions make, with their reasons. Tree indices.
    pub moves: Vec<(u32, MoveWhy)>,
}

/// Whether an expression of this kind is a place: a local or a field path, which a match takes by
/// reference rather than moving.
pub fn is_place_kind(kind: Kind) -> bool {
    matches!(kind, Kind::Local | Kind::Field)
}

impl Tree {
    /// Whether a local is a binder of an arm of a match on a place. Its type is decided by the
    /// match, after the contexts are.
    pub fn is_arm_binder(&self, local: u32) -> bool {
        self.arm_binder
            .get(local as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Reads a body. Its parameters are the first locals, typed and named by `params`.
    pub fn from_body(body: &Body, params: &[Named]) -> Tree {
        let n = body.len();
        let mut nodes = Vec::with_capacity(n);
        for i in 0..n {
            nodes.push(TNode {
                kind: body.kind[i],
                payload: body.payload[i],
                origin: body.origin[i],
                ty: body.ty[i],
                inst: body.inst[i],
                mode: body.mode[i],
                kids: body.children(i).into_iter().map(|k| k as u32).collect(),
                ctx: Ctx::Plain,
                summary: Summary::leaf(body.ty[i], i as u32),
                collected: false,
            });
        }
        let local_count = body.local_count as usize;
        let mut local_names = Vec::with_capacity(local_count);
        let mut local_temporary = Vec::with_capacity(local_count);
        let mut local_ty = vec![None; local_count];
        let mut local_span: Vec<Option<Span>> = vec![None; local_count];
        for i in 0..local_count {
            let name = if i < body.param_count as usize {
                params.get(i).map(|p| p.name.clone())
            } else {
                body.local_names.get(i).cloned()
            };
            local_names.push(name.unwrap_or_else(|| "value".to_string()));
            local_temporary.push(body.is_temporary(i));
            if let Some(param) = params.get(i).filter(|_| i < body.param_count as usize) {
                local_ty[i] = param.ty;
                local_span[i] = Some(param.span);
            }
        }
        let mut arm_binder = vec![false; local_count];
        for node in &nodes {
            if node.kind == Kind::PVar {
                let local = node.payload as usize;
                local_ty[local] = Some(node.ty);
                local_span[local] = Some(node.origin);
            }
            if node.kind == Kind::Match && is_place_kind(nodes[node.kids[0] as usize].kind) {
                for &arm in &node.kids[1..] {
                    let offset = nodes[arm as usize].payload as usize;
                    let count = body.extra[offset] as usize;
                    for &local in &body.extra[offset + 1..offset + 1 + count] {
                        arm_binder[local as usize] = true;
                    }
                }
            }
        }
        Tree {
            arm_binder,
            root: n.saturating_sub(1) as u32,
            nodes,
            extra: body.extra.clone(),
            literals: body.literals.clone(),
            local_count: body.local_count,
            param_count: body.param_count,
            local_names,
            local_temporary,
            local_ty,
            local_span,
            moves: Vec::new(),
        }
    }

    /// The entries of a variable-length payload.
    pub fn list(&self, offset: u32) -> &[u32] {
        let offset = offset as usize;
        let count = self.extra[offset] as usize;
        &self.extra[offset + 1..offset + 1 + count]
    }

    /// Appends a temporary that holds the value of `value`, bound to a binder of type `ty`, and
    /// returns its id. When the value is read from a local (see [`Tree::read_local`]), the
    /// temporary takes that local's name and temporary flag, so that a message about it names what
    /// the source names. Any other value is a temporary with no name of its own.
    pub fn new_temporary(&mut self, value: u32, ty: TypeId, span: Span) -> u32 {
        let (name, temporary) = match self.read_local(value) {
            Some(local) => (
                self.local_names[local as usize].clone(),
                self.local_temporary[local as usize],
            ),
            None => ("temporary".to_string(), true),
        };
        self.new_named_local(name, temporary, ty, span)
    }

    /// The local a value is read from: the root of a place, or of the tail of a let, a sequence or
    /// an arm, which is where a reference to the value points. `None` for any other node, such as
    /// a match, a call or a literal.
    pub fn read_local(&self, node: u32) -> Option<u32> {
        let mut at = node;
        loop {
            let entry = &self.nodes[at as usize];
            at = match entry.kind {
                Kind::Let => entry.kids[3],
                Kind::Seq => entry.kids[1],
                Kind::Arm => entry.kids[2],
                // A field path's base is its first child, down to the local it starts from.
                Kind::Field => entry.kids[0],
                Kind::Local => return Some(entry.payload),
                _ => return None,
            };
        }
    }

    /// Appends a local with the given name, bound to a binder of type `ty`, and returns its id.
    pub fn new_named_local(
        &mut self,
        name: String,
        temporary: bool,
        ty: TypeId,
        span: Span,
    ) -> u32 {
        let id = self.local_count;
        self.local_count += 1;
        self.local_names.push(name);
        self.local_temporary.push(temporary);
        self.local_ty.push(Some(ty));
        self.local_span.push(Some(span));
        id
    }

    /// Appends a node, and returns its index.
    pub fn push(
        &mut self,
        kind: Kind,
        payload: u32,
        origin: Span,
        ty: TypeId,
        ctx: Ctx,
        kids: Vec<u32>,
    ) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(TNode {
            kind,
            payload,
            origin,
            ty,
            inst: NO_INST,
            mode: None,
            kids,
            ctx,
            summary: Summary::leaf(ty, index),
            collected: false,
        });
        index
    }

    /// The node a path starts from: the path's leftmost node, or the node itself when it is not a path.
    pub fn path_root(&self, node: u32) -> u32 {
        self.nodes[node as usize].summary.root
    }

    /// Appends a list to the extra table, and returns its offset.
    pub fn push_list(&mut self, entries: &[u32]) -> u32 {
        let offset = self.extra.len() as u32;
        self.extra.push(entries.len() as u32);
        self.extra.extend_from_slice(entries);
        offset
    }

    /// The nodes in postorder, from the root: each node after its children. Iterative.
    pub fn postorder(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.nodes.len());
        let mut stack: Vec<(u32, usize)> = vec![(self.root, 0)];
        while let Some(&(node, next)) = stack.last() {
            let kids = &self.nodes[node as usize].kids;
            if next < kids.len() {
                let len = stack.len();
                stack[len - 1].1 += 1;
                stack.push((kids[next], 0));
            } else {
                stack.pop();
                out.push(node);
            }
        }
        out
    }

    /// Writes the tree back as a body, its nodes in the given postorder.
    pub fn to_body(&self, post: &[u32]) -> Body {
        let mut index = vec![u32::MAX; self.nodes.len()];
        for (at, &node) in post.iter().enumerate() {
            index[node as usize] = at as u32;
        }
        let mut size = vec![0u32; self.nodes.len()];
        let mut body = Body {
            extra: self.extra.clone(),
            literals: self.literals.clone(),
            local_count: self.local_count,
            param_count: self.param_count,
            local_names: self.local_names.clone(),
            local_temporary: self.local_temporary.clone(),
            ..Body::default()
        };
        for &node in post {
            let entry = &self.nodes[node as usize];
            let subtree: u32 = entry.kids.iter().map(|&k| size[k as usize]).sum();
            size[node as usize] = subtree + 1;
            body.kind.push(entry.kind);
            body.payload.push(entry.payload);
            body.size.push(subtree + 1);
            body.origin.push(entry.origin);
            body.ty.push(entry.ty);
            body.inst.push(entry.inst);
            body.mode.push(entry.mode);
            body.flat.push(false);
        }
        let mut moves: Vec<(u32, MoveWhy)> = self
            .moves
            .iter()
            .map(|&(node, why)| (index[node as usize], why))
            .collect();
        moves.sort_unstable_by_key(|m| m.0);
        body.move_why = moves;
        body
    }
}
