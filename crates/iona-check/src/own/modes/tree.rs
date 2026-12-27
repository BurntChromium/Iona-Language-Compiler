//! The body a surface program is decided in: one entry per node, with its children in evaluation
//! order. Reading a postorder body into the tree and writing it back costs time linear in the body,
//! and a temporary is added by editing the tree, so no node's position is computed twice.

use iona_base::Span;
use iona_core::{Body, Kind, MoveWhy, Named, RefMode, TypeId, UseMode};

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

/// One node of the tree.
#[derive(Debug)]
pub(super) struct TNode {
    pub kind: Kind,
    pub payload: u32,
    pub origin: Span,
    pub ty: TypeId,
    pub mode: Option<UseMode>,
    /// The children, in evaluation order. Tree indices, not body indices.
    pub kids: Vec<u32>,
    pub ctx: Ctx,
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
    /// The declared type of each local, once it is bound. A binder of a match by reference has its
    /// reference type here.
    pub local_ty: Vec<Option<TypeId>>,
    pub local_span: Vec<Option<Span>>,
    /// Whether each local is a binder of a match arm, whose mode the match decides.
    pub arm_binder: Vec<bool>,
    /// The moves the decisions make, with their reasons. Tree indices.
    pub moves: Vec<(u32, MoveWhy)>,
}

impl Tree {
    /// Whether a local is a binder of a match arm. Its type is decided by the match, after the
    /// contexts are.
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
                mode: body.mode[i],
                kids: body.children(i).into_iter().map(|k| k as u32).collect(),
                ctx: Ctx::Plain,
            });
        }
        let local_count = body.local_count as usize;
        let mut local_names = Vec::with_capacity(local_count);
        let mut local_ty = vec![None; local_count];
        let mut local_span: Vec<Option<Span>> = vec![None; local_count];
        for i in 0..local_count {
            let name = if i < body.param_count as usize {
                params.get(i).map(|p| p.name.clone())
            } else {
                body.local_names.get(i).cloned()
            };
            local_names.push(name.unwrap_or_else(|| "value".to_string()));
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
            if node.kind == Kind::Arm {
                let offset = node.payload as usize;
                let count = body.extra[offset] as usize;
                for &local in &body.extra[offset + 1..offset + 1 + count] {
                    arm_binder[local as usize] = true;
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

    /// Whether the body is a surface body. A textual body writes the mode of every path occurrence,
    /// so it is one whose occurrences all have a mode. A path's base and an assignment's target have
    /// no mode in either form, and are not counted. A body with no occurrence at all is a surface
    /// body: a reference passed to a call can still need a temporary there.
    pub fn is_surface(&self) -> bool {
        let mut exempt = vec![false; self.nodes.len()];
        for node in &self.nodes {
            if matches!(node.kind, Kind::Field | Kind::Assign)
                && let Some(&base) = node.kids.first()
            {
                exempt[base as usize] = true;
            }
        }
        let mut occurrences = 0usize;
        let mut unmoded = false;
        for (i, node) in self.nodes.iter().enumerate() {
            if matches!(node.kind, Kind::Local | Kind::Field) && !exempt[i] {
                occurrences += 1;
                unmoded |= node.mode.is_none();
            }
        }
        unmoded || occurrences == 0
    }

    /// Appends a local bound to a binder of type `ty`, and returns its id.
    pub fn new_local(&mut self, ty: TypeId, span: Span) -> u32 {
        self.new_named_local("temporary".to_string(), ty, span)
    }

    /// Appends a local with the given name, bound to a binder of type `ty`, and returns its id.
    pub fn new_named_local(&mut self, name: String, ty: TypeId, span: Span) -> u32 {
        let id = self.local_count;
        self.local_count += 1;
        self.local_names.push(name);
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
            mode: None,
            kids,
            ctx,
        });
        index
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
