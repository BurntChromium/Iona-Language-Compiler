//! The contexts of the nodes, decided top-down, and the temporaries they call for.
//!
//! A node's context says what its value is for: a reference of a mode (an argument to a reference
//! parameter, a result that is a reference), a value (copied or moved), a scrutinee, an assignment
//! target, or the base of a path. A non-place expression used where a reference is expected, and not
//! itself a reference, is bound to a fresh local, and the reference is taken to that local. A
//! non-place expression that is a reference, used where a value is expected, is bound the same way,
//! and the value is a use of the local: a copy through the reference, or a move that the move check
//! reports. A `let` whose binder is a plain name holds the reference itself, so it is not bound.
//! The binding is written where the expression was, so the arguments of the call are evaluated in a
//! different order: every argument before the temporary must be a literal, which has no effect to
//! reorder. A temporary in the result of the body is bound around the whole body, so the result
//! cannot be a reference to it, and the escape check reports that. A temporary anywhere else, such
//! as a branch of a match that is a reference, is not lowered yet.

use iona_core::{DefId, DefKind, Kind, MoveWhy, Ty, TypeId};

use super::Cx;
use super::tree::{Ctx, Tree};

/// Assigns every node its context, and binds each temporary the body needs. Returns the number of
/// temporaries bound: a textual body has none, since the reader rejects a value where a reference
/// is expected.
pub(super) fn assign(tree: &mut Tree, cx: &mut Cx<'_>, ret: Option<TypeId>) -> usize {
    let root = tree.root;
    let root_ctx = match ret.map(|ty| cx.types.get(ty)) {
        Some(Ty::Ref(mode, _)) => Ctx::Ref(mode),
        _ => Ctx::Value(MoveWhy::Result),
    };
    tree.nodes[root as usize].ctx = root_ctx;
    let mut stack: Vec<(u32, Option<u32>)> = Vec::new();
    let mut bound = 0;
    if needs_temporary(tree, cx, root, root_ctx) {
        // The body's result is bound to a local around the whole body: a reference to it, or a
        // copy through a reference that is the result.
        let outer = bind_root(tree, cx, root, root_ctx);
        tree.nodes[root as usize].ctx = Ctx::Value(MoveWhy::LetValue);
        tree.root = outer;
        stack.push((root, Some(outer)));
        bound += 1;
    } else {
        stack.push((root, None));
    }
    while let Some((node, parent)) = stack.pop() {
        bound += expand(tree, cx, node, parent, &mut stack);
    }
    bound
}

/// Whether a node in a context needs a temporary. Where a reference is expected, it is a non-place
/// that is not a reference already. Where a value is expected (or a scrutinee, which is moved or
/// matched through the value), it is a non-place that is a reference: its value is a copy through
/// the reference, which needs a local to name the reference.
fn needs_temporary(tree: &Tree, cx: &Cx<'_>, node: u32, ctx: Ctx) -> bool {
    let entry = &tree.nodes[node as usize];
    // An arm takes the type of its body, but it is not a value of its own.
    if is_place(entry.kind) || entry.kind == Kind::Arm {
        return false;
    }
    match ctx {
        Ctx::Ref(_) => !is_reference(tree, cx, node),
        Ctx::Value(_) | Ctx::Scrut => is_ref_ty(cx, entry.ty),
        Ctx::Plain | Ctx::Target | Ctx::Chain | Ctx::Holds => false,
    }
}

/// Whether a type is a reference.
fn is_ref_ty(cx: &Cx<'_>, ty: TypeId) -> bool {
    matches!(cx.types.get(ty), Ty::Ref(..))
}

/// Whether a non-place node's value is a reference, decided before the modes are. A match, a let
/// or a sequence is one when its tails are, and a match is one only when every arm is: a match with
/// a value arm is bound as a whole, and its reference arms are copied through. The match's own type
/// is not read, since inference gives a match the type its context expects, which is a reference
/// where a reference is expected. A local or a path that is a binder of an arm is a reference when
/// its type says so, and when it is not yet known: a binder of a match by reference is decided by
/// its match, after this.
fn is_reference(tree: &Tree, cx: &Cx<'_>, node: u32) -> bool {
    let entry = &tree.nodes[node as usize];
    match entry.kind {
        Kind::Match => entry.kids[1..]
            .iter()
            .all(|&arm| is_reference(tree, cx, arm)),
        Kind::Arm => is_reference(tree, cx, entry.kids[2]),
        Kind::Let => is_reference(tree, cx, entry.kids[3]),
        Kind::Seq => is_reference(tree, cx, entry.kids[1]),
        Kind::Local => tree.is_arm_binder(entry.payload) || is_ref_ty(cx, entry.ty),
        Kind::Field => {
            let root = field_root(tree, node);
            tree.is_arm_binder(tree.nodes[root as usize].payload) || is_ref_ty(cx, entry.ty)
        }
        _ => is_ref_ty(cx, entry.ty),
    }
}

/// The local node a path starts from.
fn field_root(tree: &Tree, node: u32) -> u32 {
    let mut at = node;
    while tree.nodes[at as usize].kind == Kind::Field {
        at = tree.nodes[at as usize].kids[0];
    }
    at
}

/// The type a value has once it is bound to a local: a match, a let or a sequence has the type of
/// its tail, which is the first value arm of a match, and any other node has its own type.
fn value_ty_of(tree: &Tree, cx: &Cx<'_>, node: u32) -> TypeId {
    let entry = &tree.nodes[node as usize];
    let tail = match entry.kind {
        Kind::Match => entry.kids[1..]
            .iter()
            .copied()
            .find(|&arm| !is_reference(tree, cx, arm))
            .or_else(|| entry.kids.get(1).copied()),
        Kind::Arm => Some(entry.kids[2]),
        Kind::Let => Some(entry.kids[3]),
        Kind::Seq => Some(entry.kids[1]),
        _ => None,
    };
    match tail {
        Some(tail) => value_ty_of(tree, cx, tail),
        None => entry.ty,
    }
}

/// Whether a node names a place: a variable or a field path, whose top is what the path reads.
fn is_place(kind: Kind) -> bool {
    matches!(kind, Kind::Local | Kind::Field)
}

/// The context of the child in `slot` of `node`, given the node's own context.
fn slot_ctx(tree: &Tree, cx: &Cx<'_>, node: u32, slot: usize) -> Ctx {
    let entry = &tree.nodes[node as usize];
    // A node that passes its value on hands its context to the child. A value that is a scrutinee
    // is moved, so its tails are moved too.
    let inherit = match entry.ctx {
        Ctx::Scrut => Ctx::Value(MoveWhy::Scrutinee),
        other => other,
    };
    match entry.kind {
        Kind::Call => {
            let callee = entry.payload as usize;
            let params = match &cx.defs[callee].kind {
                DefKind::Fn { params, .. } | DefKind::Intrinsic { params, .. } => Some(params),
                _ => None,
            };
            let declared = params.and_then(|p| p.get(slot)).and_then(|p| p.ty);
            match declared.map(|ty| cx.types.get(ty)) {
                Some(Ty::Ref(mode, _)) => Ctx::Ref(mode),
                _ => Ctx::Value(MoveWhy::Argument {
                    callee: DefId::new(callee),
                }),
            }
        }
        Kind::Construct => Ctx::Value(MoveWhy::Field {
            ctor: DefId::new(entry.payload as usize),
        }),
        // The children of a let are its marker, its value, its pattern and its body. A value bound
        // to a plain name holds what it is.
        Kind::Let => match slot {
            1 if let_holds(tree, node) => Ctx::Holds,
            1 => Ctx::Value(MoveWhy::LetValue),
            3 => inherit,
            _ => Ctx::Plain,
        },
        // The children of an assignment are its target and its value.
        Kind::Assign => match slot {
            0 => Ctx::Target,
            _ => Ctx::Value(MoveWhy::Assigned),
        },
        Kind::Seq => match slot {
            0 => Ctx::Value(MoveWhy::Discarded),
            _ => inherit,
        },
        // The children of an arm are its marker, its pattern and its body.
        Kind::Arm => match slot {
            2 => inherit,
            _ => Ctx::Plain,
        },
        // The children of a match are its scrutinee and its arms, whose bodies it passes on.
        Kind::Match => match slot {
            0 => Ctx::Scrut,
            _ => inherit,
        },
        Kind::Field => Ctx::Chain,
        _ => Ctx::Plain,
    }
}

/// The type a use of a temporary bound to `value_ty` has in `ctx`: a reference of the context's
/// mode, unless the value is a reference already, which the use passes on as it is.
fn use_type(cx: &mut Cx<'_>, value_ty: TypeId, ctx: Ctx) -> TypeId {
    match ctx {
        Ctx::Ref(mode) if !matches!(cx.types.get(value_ty), Ty::Ref(..)) => {
            cx.types.intern(Ty::Ref(mode, value_ty))
        }
        _ => value_ty,
    }
}

/// Whether a let holds the reference its value is: the spec's rule is that a local holds a reference
/// only when bound to a call that returns one, so the value must be a call. A pattern of such a let
/// reads through the reference, as it always has.
fn let_holds(tree: &Tree, node: u32) -> bool {
    let kids = &tree.nodes[node as usize].kids;
    tree.nodes[kids[1] as usize].kind == Kind::Call
}

/// Binds the body's result to a temporary, and returns the let that does it: the value is the
/// result, and the body is a use of the temporary in the result's context.
fn bind_root(tree: &mut Tree, cx: &mut Cx<'_>, root: u32, ctx: Ctx) -> u32 {
    let value_ty = value_ty_of(tree, cx, root);
    let span = tree.nodes[root as usize].origin;
    let local = tree.new_local(value_ty, span);
    let use_ty = use_type(cx, value_ty, ctx);
    let occurrence = tree.push(Kind::Local, local, span, use_ty, ctx, Vec::new());
    let binder = tree.push(Kind::PVar, local, span, value_ty, Ctx::Plain, Vec::new());
    let marker = tree.push(Kind::LetIntro, 0, span, cx.unit, Ctx::Plain, Vec::new());
    let scope = tree.push_list(&[local]);
    tree.push(
        Kind::Let,
        scope,
        span,
        use_ty,
        ctx,
        vec![marker, root, binder, occurrence],
    )
}

/// Binds one child of a node to a fresh local. The let's body is `inner`, the node or the lets
/// already made around it, or, when there is none, the child's use of the local in `ctx`. Returns
/// the let and the use.
fn bind_child(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    value: u32,
    ctx: Ctx,
    inner: Option<u32>,
    node_ctx: Ctx,
) -> (u32, u32) {
    let value_ty = value_ty_of(tree, cx, value);
    let span = tree.nodes[value as usize].origin;
    let local = tree.new_local(value_ty, span);
    let use_ty = use_type(cx, value_ty, ctx);
    let occurrence = tree.push(Kind::Local, local, span, use_ty, ctx, Vec::new());
    let binder = tree.push(Kind::PVar, local, span, value_ty, Ctx::Plain, Vec::new());
    let marker = tree.push(Kind::LetIntro, 0, span, cx.unit, Ctx::Plain, Vec::new());
    let scope = tree.push_list(&[local]);
    let body = inner.unwrap_or(occurrence);
    let let_ty = tree.nodes[body as usize].ty;
    let wrapper = tree.push(
        Kind::Let,
        scope,
        span,
        let_ty,
        node_ctx,
        vec![marker, value, binder, body],
    );
    (wrapper, occurrence)
}

/// Assigns the contexts of one node's children, binds its temporaries, and queues the children.
/// `parent` is the node's parent, whose child entry is replaced when the node is wrapped. Returns
/// the number of temporaries bound.
///
/// Children are evaluated left to right. When a child needs a temporary, every child before it that
/// is not a literal, and every child before it that is not a place passed by reference, is bound
/// first, in order: a reference to a place is taken when the call runs, so it stays where it is.
fn expand(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    node: u32,
    parent: Option<u32>,
    stack: &mut Vec<(u32, Option<u32>)>,
) -> usize {
    let kind = tree.nodes[node as usize].kind;
    let kids = tree.nodes[node as usize].kids.clone();
    // A call, a constructor, a match and a path are wrapped with their own temporaries, so that
    // the scrutinee of a match and the base of a path stay places of the node. A call and a
    // constructor bind their operands in order. Any other node binds its children in place.
    let ordered = matches!(
        kind,
        Kind::Call | Kind::Construct | Kind::Match | Kind::Field
    );
    let slots: Vec<Ctx> = (0..kids.len())
        .map(|slot| slot_ctx(tree, cx, node, slot))
        .collect();
    // The children to bind, and the context each use of a bound child has.
    let mut bind: Vec<Option<Ctx>> = vec![None; kids.len()];
    if kind == Kind::Field {
        // The base of a path is a place or a temporary; the path reads the temporary.
        if !is_place(tree.nodes[kids[0] as usize].kind) {
            bind[0] = Some(Ctx::Chain);
        }
    } else if ordered {
        // The children are operands, evaluated in order: a temporary for one of them is bound
        // before the earlier operands that are not literals, so they keep their place in the order.
        let needs = |slot: usize| needs_temporary(tree, cx, kids[slot], slots[slot]);
        let last = (0..kids.len()).rev().find(|&slot| needs(slot));
        if let Some(last) = last {
            for slot in 0..=last {
                let child = kids[slot] as usize;
                let kind_of = tree.nodes[child].kind;
                // A literal before the temporary has no effect to reorder, but the temporary may
                // itself be a literal, which is bound like any other value.
                if kind_of == Kind::Lit && slot != last {
                    continue;
                }
                if matches!(slots[slot], Ctx::Ref(_)) && is_place(kind_of) {
                    continue;
                }
                bind[slot] = Some(slots[slot]);
            }
        }
    } else {
        // Any other node binds its own children that need a temporary, in place.
        for slot in 0..kids.len() {
            if needs_temporary(tree, cx, kids[slot], slots[slot]) {
                bind[slot] = Some(slots[slot]);
            }
        }
    }
    let bound_count = bind.iter().filter(|b| b.is_some()).count();
    if bound_count == 0 {
        for (slot, &child) in kids.iter().enumerate() {
            tree.nodes[child as usize].ctx = slots[slot];
            stack.push((child, Some(node)));
        }
        return 0;
    }

    if !ordered {
        // Each bound child is wrapped in place: its let takes the child's slot, and the child's
        // value is bound inside it.
        let mut new_kids = kids.clone();
        for slot in 0..kids.len() {
            match bind[slot] {
                Some(ctx) => {
                    let (wrapper, _) = bind_child(tree, cx, kids[slot], ctx, None, slots[slot]);
                    new_kids[slot] = wrapper;
                    tree.nodes[kids[slot] as usize].ctx = Ctx::Value(MoveWhy::LetValue);
                    stack.push((kids[slot], Some(wrapper)));
                }
                None => {
                    tree.nodes[kids[slot] as usize].ctx = slots[slot];
                    stack.push((kids[slot], Some(node)));
                }
            }
        }
        tree.nodes[node as usize].kids = new_kids;
        return bound_count;
    }

    // Bind from the last child to the first, so the first bound child's let is the outermost.
    let node_ctx = tree.nodes[node as usize].ctx;
    let mut new_kids = kids.clone();
    let mut cur = node;
    let mut wrappers: Vec<Option<u32>> = vec![None; kids.len()];
    for slot in (0..kids.len()).rev() {
        let Some(ctx) = bind[slot] else { continue };
        let (wrapper, occurrence) = bind_child(tree, cx, kids[slot], ctx, Some(cur), node_ctx);
        new_kids[slot] = occurrence;
        wrappers[slot] = Some(wrapper);
        cur = wrapper;
    }
    match parent {
        Some(parent) => {
            for kid in tree.nodes[parent as usize].kids.iter_mut() {
                if *kid == node {
                    *kid = cur;
                }
            }
        }
        None => tree.root = cur,
    }
    tree.nodes[node as usize].kids = new_kids.clone();
    for (slot, &child) in kids.iter().enumerate() {
        match wrappers[slot] {
            Some(wrapper) => {
                tree.nodes[child as usize].ctx = Ctx::Value(MoveWhy::LetValue);
                stack.push((child, Some(wrapper)));
            }
            None => {
                tree.nodes[child as usize].ctx = slots[slot];
                stack.push((child, Some(node)));
            }
        }
    }
    bound_count
}
