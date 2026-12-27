//! The contexts of the nodes, decided top-down, and the temporaries they call for.
//!
//! A node's context says what its value is for: a reference of a mode (an argument to a reference
//! parameter, a result that is a reference), a value (copied or moved), a scrutinee, an assignment
//! target, or the base of a path. A non-place expression used where a reference is expected, and not
//! itself a reference, is bound to a fresh local, and the reference is taken to that local. A
//! non-place expression that is a reference, used where a value is expected, is bound the same way,
//! and the value is a use of the local: a copy through the reference, or a move that the move check
//! reports. A `let` whose binder is a plain name holds the reference itself, so it is not bound.
//!
//! The rule, in one place. A non-place expression is a reference when its tails are: a match only
//! when every arm is, and a call when its result type is one. A temporary for a reference is bound
//! to a local whose let wraps the node that uses the reference, and that let's scope is the rest of
//! the node. When the node's value is itself a reference that carries the temporary's reference (a
//! call that returns one), the let wraps that call instead, and so on up to the first node whose
//! value is not a reference: a reference that escapes the item it was bound in is then an escape.
//! Operands are evaluated in order, so an operand before a bound one that is not a literal is bound
//! first. A lending operand's own temporaries are bound around its let, so they outlive its result.
//! A temporary in an arm of a match whose arm is a reference is bound in the arm: its reference is
//! the arm's value, so it is an escape of the arm, which the escape check reports; that case is not
//! determined by the spec yet.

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

/// One operand that a node binds to a temporary: the child in `slot` of `owner`, which takes the
/// context `ctx` of its slot.
struct Site {
    owner: u32,
    slot: usize,
    ctx: Ctx,
}

/// Whether a slot passes on the reference of its child: a reference parameter, and the base of a
/// path.
fn passes_ref(ctx: Ctx) -> bool {
    matches!(ctx, Ctx::Ref(_) | Ctx::Chain)
}

/// Whether a node lends a reference out of its operands: a call that returns a reference, which has
/// an operand in a reference slot that needs a temporary, or that lends one itself. The result of
/// such a call refers to the temporary, so the temporary must outlive the result.
fn lends(tree: &Tree, cx: &Cx<'_>, node: u32) -> bool {
    let entry = &tree.nodes[node as usize];
    if entry.kind != Kind::Call || !is_ref_ty(cx, entry.ty) {
        return false;
    }
    entry.kids.iter().enumerate().any(|(slot, &kid)| {
        let ctx = slot_ctx(tree, cx, node, slot);
        passes_ref(ctx) && (needs_temporary(tree, cx, kid, ctx) || lends(tree, cx, kid))
    })
}

/// The operands a call, a constructor or a path binds, in evaluation order. An operand is bound when
/// a later operand needs a temporary, or when it lends a reference that a temporary must outlive:
/// then the operands before it are bound too, in order, so evaluation keeps its order. A lending
/// operand's own temporaries are bound here, before it, so they outlive its result. The operand is
/// itself bound only when its value is needed as a value; in a reference slot it stays where it is.
fn operand_sites(tree: &Tree, cx: &Cx<'_>, node: u32, out: &mut Vec<Site>) {
    let kids = tree.nodes[node as usize].kids.clone();
    if tree.nodes[node as usize].kind == Kind::Field {
        // The base of a path is a place, or a temporary that the path reads.
        let base = kids[0];
        if is_place(tree.nodes[base as usize].kind) {
            return;
        }
        if lends(tree, cx, base) {
            operand_sites(tree, cx, base, out);
        }
        out.push(Site {
            owner: node,
            slot: 0,
            ctx: Ctx::Chain,
        });
        return;
    }
    let slots: Vec<Ctx> = (0..kids.len())
        .map(|slot| slot_ctx(tree, cx, node, slot))
        .collect();
    let needs: Vec<bool> = kids
        .iter()
        .zip(&slots)
        .map(|(&kid, &ctx)| needs_temporary(tree, cx, kid, ctx))
        .collect();
    let lifts: Vec<bool> = kids.iter().map(|&kid| lends(tree, cx, kid)).collect();
    let Some(last) = (0..kids.len())
        .rev()
        .find(|&slot| needs[slot] || lifts[slot])
    else {
        return;
    };
    for slot in 0..=last {
        let child = kids[slot];
        if lifts[slot] {
            // The temporaries of a lending operand are bound around it, so they outlive its result.
            operand_sites(tree, cx, child, out);
            if !needs[slot] {
                continue;
            }
        }
        let kind = tree.nodes[child as usize].kind;
        // A literal before the last operand has no effect to reorder.
        if kind == Kind::Lit && slot != last {
            continue;
        }
        // A place passed by reference is taken when the call runs, so it stays where it is.
        if passes_ref(slots[slot]) && is_place(kind) {
            continue;
        }
        out.push(Site {
            owner: node,
            slot,
            ctx: slots[slot],
        });
    }
}

/// The operands a match binds: its scrutinee, when it needs a temporary. The arms are not operands:
/// a temporary of an arm is bound in the arm, where it is evaluated.
fn match_sites(tree: &Tree, cx: &Cx<'_>, node: u32, out: &mut Vec<Site>) {
    let scrut = tree.nodes[node as usize].kids[0];
    let ctx = slot_ctx(tree, cx, node, 0);
    if needs_temporary(tree, cx, scrut, ctx) {
        out.push(Site {
            owner: node,
            slot: 0,
            ctx,
        });
    }
}

/// Wraps `start` in the lets that bind `sites`, which are in evaluation order: each operand is bound
/// to a fresh local, and the lets nest in that order, so the first operand's let is outermost. Each
/// let is a use of its operand's owner, whose slot takes the occurrence. Returns the outermost let,
/// and each operand's owner, slot, value and let.
fn wrap_sites(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    start: u32,
    node_ctx: Ctx,
    sites: &[Site],
) -> (u32, Vec<(u32, usize, u32, u32)>) {
    let mut cur = start;
    let mut bound = Vec::with_capacity(sites.len());
    for site in sites.iter().rev() {
        let value = tree.nodes[site.owner as usize].kids[site.slot];
        let (wrapper, occurrence) = bind_child(tree, cx, value, site.ctx, Some(cur), node_ctx);
        tree.nodes[site.owner as usize].kids[site.slot] = occurrence;
        tree.nodes[value as usize].ctx = Ctx::Value(MoveWhy::LetValue);
        bound.push((site.owner, site.slot, value, wrapper));
        cur = wrapper;
    }
    bound.reverse();
    (cur, bound)
}

/// Binds the operands in `sites` around a node, and queues the operands and the node's other children.
/// The outermost let takes the node's place in its parent. Returns the number of operands bound.
fn bind_sites(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    node: u32,
    parent: Option<u32>,
    sites: &[Site],
    stack: &mut Vec<(u32, Option<u32>)>,
) -> usize {
    let node_ctx = tree.nodes[node as usize].ctx;
    let (outer, bound) = wrap_sites(tree, cx, node, node_ctx, sites);
    if outer != node {
        match parent {
            Some(parent) => {
                for kid in tree.nodes[parent as usize].kids.iter_mut() {
                    if *kid == node {
                        *kid = outer;
                    }
                }
            }
            None => tree.root = outer,
        }
    }
    // The operands the node binds itself are queued inside their lets, and its other children here.
    let kids = tree.nodes[node as usize].kids.clone();
    for (slot, &kid) in kids.iter().enumerate() {
        if bound
            .iter()
            .any(|&(owner, s, _, _)| owner == node && s == slot)
        {
            continue;
        }
        tree.nodes[kid as usize].ctx = slot_ctx(tree, cx, node, slot);
        stack.push((kid, Some(node)));
    }
    let count = bound.len();
    for (_, _, value, wrapper) in bound {
        stack.push((value, Some(wrapper)));
    }
    count
}

/// Assigns the contexts of one node's children, binds the temporaries they need, and queues the
/// children. `parent` is the node's parent, whose child entry is replaced when the node is wrapped.
/// Returns the number of temporaries bound.
fn expand(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    node: u32,
    parent: Option<u32>,
    stack: &mut Vec<(u32, Option<u32>)>,
) -> usize {
    match tree.nodes[node as usize].kind {
        // The operands of a call, a constructor and a path are bound around the node, in order, so a
        // temporary that a reference returned by the node refers to outlives that reference.
        Kind::Call | Kind::Construct | Kind::Field => {
            let mut sites = Vec::new();
            operand_sites(tree, cx, node, &mut sites);
            bind_sites(tree, cx, node, parent, &sites, stack)
        }
        Kind::Match => {
            let mut sites = Vec::new();
            match_sites(tree, cx, node, &mut sites);
            bind_sites(tree, cx, node, parent, &sites, stack)
        }
        // Any other node binds its own children that need a temporary, in place: the child's let
        // takes the child's slot. A child that lends a reference has its own temporaries bound
        // around that let, so they outlive the reference.
        _ => {
            let kids = tree.nodes[node as usize].kids.clone();
            let slots: Vec<Ctx> = (0..kids.len())
                .map(|slot| slot_ctx(tree, cx, node, slot))
                .collect();
            let mut new_kids = kids.clone();
            let mut bound = 0;
            for (slot, &kid) in kids.iter().enumerate() {
                if !needs_temporary(tree, cx, kid, slots[slot]) {
                    tree.nodes[kid as usize].ctx = slots[slot];
                    stack.push((kid, Some(node)));
                    continue;
                }
                let (wrapper, _) = bind_child(tree, cx, kid, slots[slot], None, slots[slot]);
                tree.nodes[kid as usize].ctx = Ctx::Value(MoveWhy::LetValue);
                let mut sites = Vec::new();
                if lends(tree, cx, kid) {
                    operand_sites(tree, cx, kid, &mut sites);
                }
                let (outer, lifted) = wrap_sites(tree, cx, wrapper, slots[slot], &sites);
                new_kids[slot] = outer;
                bound += 1 + lifted.len();
                for (_, _, value, let_) in lifted {
                    stack.push((value, Some(let_)));
                }
                stack.push((kid, Some(wrapper)));
            }
            tree.nodes[node as usize].kids = new_kids;
            bound
        }
    }
}
