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

use iona_base::Span;
use iona_core::{DefId, DefKind, Kind, MoveWhy, Ty, TypeId};

use super::Cx;
use super::tree::{Ctx, Summary, Tree};

/// Assigns every node its context, and binds each temporary the body needs. Returns the number of
/// temporaries bound: a textual body has none, since the reader rejects a value where a reference
/// is expected.
pub(super) fn assign(tree: &mut Tree, cx: &mut Cx<'_>, ret: Option<TypeId>) -> usize {
    summarize_all(tree, cx);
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
        // The body's value is read inside the item, and its reference, if any, is read there too, so
        // the temporaries of a call that returns a reference are bound around the whole body.
        let mut sites = Vec::new();
        if tree.nodes[root as usize].summary.lends {
            operand_sites(tree, cx, root, &mut sites);
        }
        let (wrapped, lifted) = wrap_sites(tree, cx, outer, Ctx::Value(MoveWhy::Result), &sites);
        tree.root = wrapped;
        for (_, _, value, let_) in lifted {
            stack.push((value, Some(let_)));
        }
        stack.push((root, Some(outer)));
        bound += 1 + sites.len();
    } else {
        stack.push((root, None));
    }
    while let Some((node, parent)) = stack.pop() {
        bound += expand(tree, cx, node, parent, &mut stack);
    }
    // The binding replaced the bases of some paths, which moves their roots: the summaries are
    // taken again, so the modes see each path's final root.
    summarize_all(tree, cx);
    bound
}

/// Gives every node of the body its summary, children before parents.
fn summarize_all(tree: &mut Tree, cx: &Cx<'_>) {
    for node in tree.postorder() {
        summarize(tree, cx, node);
    }
}

/// Decides a node's summary from its children's, which are summarized already. A node made while
/// binding is summarized when it is made, and a node whose children change is summarized again.
fn summarize(tree: &mut Tree, cx: &Cx<'_>, node: u32) {
    let at = node as usize;
    let kind = tree.nodes[at].kind;
    let ty = tree.nodes[at].ty;
    let kids = tree.nodes[at].kids.clone();
    let child = |slot: usize| tree.nodes[kids[slot] as usize].summary;
    let summary = match kind {
        Kind::Match => {
            let arms = kids.get(1..).unwrap_or(&[]);
            let summaries = |arm: &u32| tree.nodes[*arm as usize].summary;
            let reference = arms.iter().all(|arm| summaries(arm).reference);
            let tail_ty = arms
                .iter()
                .find(|arm| !summaries(arm).reference)
                .or_else(|| arms.first())
                .map_or(ty, |arm| summaries(arm).tail_ty);
            Summary {
                reference,
                tail_ty,
                ..Summary::leaf(ty, node)
            }
        }
        Kind::Arm => tail_of(child(2), node),
        Kind::Let => tail_of(child(3), node),
        Kind::Seq => tail_of(child(1), node),
        Kind::Local => Summary {
            reference: tree.is_arm_binder(tree.nodes[at].payload) || is_ref_ty(cx, ty),
            read: Some(tree.nodes[at].payload),
            ..Summary::leaf(ty, node)
        },
        Kind::Field => {
            // A path's root is its base's root, and the root's own binder decides the path.
            let base = kids[0];
            let root = match tree.nodes[base as usize].kind {
                Kind::Field => tree.nodes[base as usize].summary.root,
                _ => base,
            };
            // A path under a reference is a reference where a reference is expected: it names a place
            // the reference reaches, so a match of such paths is a reference too.
            let root_entry = &tree.nodes[root as usize];
            let (arm_binder, root_ref) = if root_entry.kind == Kind::Local {
                let local = root_entry.payload;
                let declared = tree.local_ty[local as usize];
                (
                    tree.is_arm_binder(local),
                    declared.is_some_and(|ty| is_ref_ty(cx, ty)),
                )
            } else {
                (false, false)
            };
            Summary {
                reference: arm_binder || root_ref || is_ref_ty(cx, ty),
                root,
                read: child(0).read,
                ..Summary::leaf(ty, node)
            }
        }
        Kind::Call => Summary {
            reference: is_ref_ty(cx, ty),
            lends: is_ref_ty(cx, ty) && lends_call(tree, cx, node, &kids),
            ..Summary::leaf(ty, node)
        },
        _ => Summary {
            reference: is_ref_ty(cx, ty),
            ..Summary::leaf(ty, node)
        },
    };
    tree.nodes[at].summary = summary;
}

/// The summary of a node whose value is its tail `tail`: the tail's reference fact and type.
fn tail_of(tail: Summary, node: u32) -> Summary {
    Summary {
        reference: tail.reference,
        tail_ty: tail.tail_ty,
        read: tail.read,
        ..Summary::leaf(tail.tail_ty, node)
    }
}

/// Whether a call lends a reference out of its operands: its result is a reference, and an operand in
/// a reference slot needs a temporary, or lends one itself. See [`lends_operand`].
fn lends_call(tree: &Tree, cx: &Cx<'_>, node: u32, kids: &[u32]) -> bool {
    kids.iter().enumerate().any(|(slot, &kid)| {
        let ctx = slot_ctx(tree, cx, node, slot);
        passes_ref(ctx)
            && (needs_temporary(tree, cx, kid, ctx)
                || rooted_path(tree, kid).is_some()
                || tree.nodes[kid as usize].summary.lends)
    })
}

/// The bottom of a path whose root is a value rather than a local: the field node whose base is the
/// root. Such a path is read from a temporary bound at the root, so the root is bound by the node
/// that uses the path, and the path is then a place. Returns `None` for a place and for any node
/// that is not a path. Once the root is bound, the path is a place again.
fn rooted_path(tree: &Tree, node: u32) -> Option<u32> {
    if tree.nodes[node as usize].kind != Kind::Field {
        return None;
    }
    let mut bottom = node;
    loop {
        let base = tree.nodes[bottom as usize].kids[0];
        if tree.nodes[base as usize].kind != Kind::Field {
            break;
        }
        bottom = base;
    }
    let root = tree.nodes[bottom as usize].kids[0];
    (tree.nodes[root as usize].kind != Kind::Local).then_some(bottom)
}

/// The sites that bind the root of a rooted path, whose bottom field is `bottom`. A root that lends
/// a reference has its own operands bound first, so they outlive the root's value.
fn chain_sites(tree: &mut Tree, cx: &Cx<'_>, bottom: u32, out: &mut Vec<Site>) {
    let root = tree.nodes[bottom as usize].kids[0];
    if tree.nodes[root as usize].summary.lends {
        operand_sites(tree, cx, root, out);
    }
    out.push(Site {
        owner: bottom,
        slot: 0,
        ctx: Ctx::Chain,
    });
}

/// Whether a node in a context needs a temporary. Where a reference is expected, it is a non-place
/// that is not a reference already. Where a value is expected (or a scrutinee, which is moved or
/// matched through the value), it is a non-place that is a reference: its value is a copy through
/// the reference, which needs a local to name the reference.
fn needs_temporary(tree: &Tree, cx: &Cx<'_>, node: u32, ctx: Ctx) -> bool {
    let entry = &tree.nodes[node as usize];
    // An arm takes the type of its body, but it is not a value of its own.
    if entry.kind.is_place() || entry.kind == Kind::Arm {
        return false;
    }
    match ctx {
        Ctx::Ref(_) => !is_reference(tree, node),
        Ctx::Value(_) | Ctx::Scrut | Ctx::Pass => is_ref_ty(cx, entry.ty),
        Ctx::Plain | Ctx::Target | Ctx::Chain | Ctx::Holds => false,
    }
}

/// Whether a type is a reference.
fn is_ref_ty(cx: &Cx<'_>, ty: TypeId) -> bool {
    matches!(cx.types.get(ty), Ty::Ref(..))
}

/// Whether a node's value is a reference, decided before the modes are: its summary says so. A match
/// is one only when every arm is, and a let, an arm or a sequence when its tail is. A match's own
/// type is not read, since inference gives a match the type its context expects, which is a reference
/// where a reference is expected. A local or a path that is a binder of an arm is a reference when its
/// type says so, and when it is not yet known: a binder of a match by reference is decided by its
/// match, after this.
fn is_reference(tree: &Tree, node: u32) -> bool {
    tree.nodes[node as usize].summary.reference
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
        Kind::Construct if construct_field_is_ref(tree, cx, node, slot) => Ctx::Pass,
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
        // The children of an arm are its marker, its pattern and its body. An arm that leaves the
        // function has no value to pass on, so its body is not held to the match's context.
        Kind::Arm => match slot {
            2 if tree.nodes[entry.kids[2] as usize].kind == Kind::Exit => Ctx::Plain,
            2 => inherit,
            _ => Ctx::Plain,
        },
        // The children of a match are its scrutinee and its arms, whose bodies it passes on.
        Kind::Match => match slot {
            0 => Ctx::Scrut,
            _ => inherit,
        },
        Kind::Field => Ctx::Chain,
        // The value of an early exit is the function's result.
        Kind::Exit => Ctx::Value(MoveWhy::Result),
        Kind::For => match slot {
            2 => Ctx::Value(MoveWhy::Discarded),
            _ => Ctx::Value(MoveWhy::LetValue),
        },
        Kind::With => match slot {
            0 => Ctx::Value(MoveWhy::LetValue),
            _ => Ctx::Value(MoveWhy::Result),
        },
        Kind::Closure => Ctx::Value(MoveWhy::LetValue),
        Kind::CallValue => {
            if slot == 0 {
                Ctx::Value(MoveWhy::LetValue)
            } else {
                let callee_ty = tree.nodes[entry.kids[0] as usize].ty;
                let param_ty = match cx.types.get(callee_ty) {
                    Ty::Fn(sig) => cx.types.fn_sig(sig).params.get(slot - 1).copied(),
                    _ => None,
                };
                match param_ty.map(|ty| cx.types.get(ty)) {
                    Some(Ty::Ref(mode, _)) => Ctx::Ref(mode),
                    _ => Ctx::Value(MoveWhy::LetValue),
                }
            }
        }
        _ => Ctx::Plain,
    }
}

/// Whether field `slot` of a constructor node has a reference type in the node's type: the field's
/// declared type is a type parameter, and the node's type applies its data type to a reference at
/// that parameter's position.
fn construct_field_is_ref(tree: &Tree, cx: &Cx<'_>, node: u32, slot: usize) -> bool {
    let entry = &tree.nodes[node as usize];
    let DefKind::Ctor { fields, .. } = &cx.defs[entry.payload as usize].kind else {
        return false;
    };
    let Some(field) = fields.get(slot).and_then(|f| f.ty) else {
        return false;
    };
    let Ty::Param { index, .. } = cx.types.get(field) else {
        return false;
    };
    let mut args = Vec::new();
    let mut current = entry.ty;
    while let Ty::Apply(head, arg) = cx.types.get(current) {
        args.push(arg);
        current = head;
    }
    args.reverse();
    args.get(index as usize)
        .is_some_and(|&arg| matches!(cx.types.get(arg), Ty::Ref(..)))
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
    let value_ty = tree.nodes[root as usize].summary.tail_ty;
    let span = tree.nodes[root as usize].origin;
    let local = tree.new_temporary(root, value_ty, span);
    let use_ty = use_type(cx, value_ty, ctx);
    let occurrence = made(
        tree,
        cx,
        (Kind::Local, local, span),
        use_ty,
        ctx,
        Vec::new(),
    );
    let binder = made(
        tree,
        cx,
        (Kind::PVar, local, span),
        value_ty,
        Ctx::Plain,
        Vec::new(),
    );
    let marker = made(
        tree,
        cx,
        (Kind::LetIntro, 0, span),
        cx.unit,
        Ctx::Plain,
        Vec::new(),
    );
    let scope = tree.push_list(&[local]);
    made(
        tree,
        cx,
        (Kind::Let, scope, span),
        use_ty,
        ctx,
        vec![marker, root, binder, occurrence],
    )
}

/// Appends a node made while binding, and gives it its summary: its children are summarized already.
/// The head is the node's kind, payload and origin.
fn made(
    tree: &mut Tree,
    cx: &Cx<'_>,
    head: (Kind, u32, Span),
    ty: TypeId,
    ctx: Ctx,
    kids: Vec<u32>,
) -> u32 {
    let (kind, payload, origin) = head;
    let node = tree.push(kind, payload, origin, ty, ctx, kids);
    summarize(tree, cx, node);
    node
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
    let value_ty = tree.nodes[value as usize].summary.tail_ty;
    let span = tree.nodes[value as usize].origin;
    let local = tree.new_temporary(value, value_ty, span);
    let use_ty = use_type(cx, value_ty, ctx);
    let occurrence = made(
        tree,
        cx,
        (Kind::Local, local, span),
        use_ty,
        ctx,
        Vec::new(),
    );
    let binder = made(
        tree,
        cx,
        (Kind::PVar, local, span),
        value_ty,
        Ctx::Plain,
        Vec::new(),
    );
    let marker = made(
        tree,
        cx,
        (Kind::LetIntro, 0, span),
        cx.unit,
        Ctx::Plain,
        Vec::new(),
    );
    let scope = tree.push_list(&[local]);
    let body = inner.unwrap_or(occurrence);
    let let_ty = tree.nodes[body as usize].ty;
    let wrapper = made(
        tree,
        cx,
        (Kind::Let, scope, span),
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

/// The operands a call, a constructor or a path binds, in evaluation order. An operand is bound when
/// a later operand needs a temporary, or when it lends a reference that a temporary must outlive:
/// then the operands before it are bound too, in order, so evaluation keeps its order. A lending
/// operand's own temporaries are bound here, before it, so they outlive its result. The operand is
/// itself bound only when its value is needed as a value; in a reference slot it stays where it is.
fn operand_sites(tree: &mut Tree, cx: &Cx<'_>, node: u32, out: &mut Vec<Site>) {
    // A node whose operands an enclosing node has collected is already bound: its lending operands
    // have been walked, so the walk is not repeated for each level of a chain of calls.
    if tree.nodes[node as usize].collected {
        return;
    }
    tree.nodes[node as usize].collected = true;
    let kids = tree.nodes[node as usize].kids.clone();
    if tree.nodes[node as usize].kind == Kind::Field {
        // A path binds its root when the path is a rooted one; a path of a place binds nothing.
        if let Some(bottom) = rooted_path(tree, node) {
            chain_sites(tree, cx, bottom, out);
        }
        return;
    }
    let slots: Vec<Ctx> = (0..kids.len())
        .map(|slot| slot_ctx(tree, cx, node, slot))
        .collect();
    let rooted: Vec<Option<u32>> = kids.iter().map(|&kid| rooted_path(tree, kid)).collect();
    let needs: Vec<bool> = kids
        .iter()
        .zip(&slots)
        .zip(&rooted)
        .map(|((&kid, &ctx), root)| root.is_some() || needs_temporary(tree, cx, kid, ctx))
        .collect();
    let lifts: Vec<bool> = kids
        .iter()
        .map(|&kid| tree.nodes[kid as usize].summary.lends)
        .collect();
    let Some(last) = (0..kids.len())
        .rev()
        .find(|&slot| needs[slot] || lifts[slot])
    else {
        return;
    };
    for slot in 0..=last {
        let child = kids[slot];
        if let Some(bottom) = rooted[slot] {
            chain_sites(tree, cx, bottom, out);
            continue;
        }
        if lifts[slot] {
            // The temporaries of a lending operand are bound around it, so they outlive its result.
            operand_sites(tree, cx, child, out);
            if !needs[slot] {
                continue;
            }
        }
        let kind = tree.nodes[child as usize].kind;
        // A literal before the last operand has no effect to reorder, unless it is a temporary: a
        // literal in a reference slot is bound like any other value.
        if kind == Kind::Lit && slot != last && !needs[slot] {
            continue;
        }
        // A place passed by reference is taken when the call runs, so it stays where it is.
        if passes_ref(slots[slot]) && kind.is_place() {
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
fn match_sites(tree: &mut Tree, cx: &Cx<'_>, node: u32, out: &mut Vec<Site>) {
    let scrut = tree.nodes[node as usize].kids[0];
    let ctx = slot_ctx(tree, cx, node, 0);
    if let Some(bottom) = rooted_path(tree, scrut) {
        chain_sites(tree, cx, bottom, out);
    } else if needs_temporary(tree, cx, scrut, ctx) {
        // A reference that the scrutinee's call returns is held by the match, so the temporaries of
        // the call's own operands are bound around the match, and outlive the reference.
        if tree.nodes[scrut as usize].summary.lends {
            operand_sites(tree, cx, scrut, out);
        }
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
        summarize(tree, cx, site.owner);
        tree.nodes[value as usize].ctx = Ctx::Value(MoveWhy::LetValue);
        bound.push((site.owner, site.slot, value, wrapper));
        cur = wrapper;
    }
    bound.reverse();
    (cur, bound)
}

/// Puts `outer` in the place of `node` in its parent, or makes it the root of the body when there is
/// no parent.
fn replace_child(tree: &mut Tree, cx: &Cx<'_>, parent: Option<u32>, node: u32, outer: u32) {
    match parent {
        Some(parent) => {
            for kid in tree.nodes[parent as usize].kids.iter_mut() {
                if *kid == node {
                    *kid = outer;
                }
            }
            summarize(tree, cx, parent);
        }
        None => tree.root = outer,
    }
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
    // The operands the node binds itself are queued inside their lets, and its other children here.
    let kids = tree.nodes[node as usize].kids.clone();
    if outer != node {
        replace_child(tree, cx, parent, node, outer);
    }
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
        Kind::Call | Kind::CallValue | Kind::Construct | Kind::Field => {
            // The root of a chain of fields is bound by its top field, which is expanded first, so an
            // inner field of a chain has no operands of its own: it only queues its children. Walking
            // down to the root from each field would make a chain quadratic in its depth.
            let mut sites = Vec::new();
            let inner = tree.nodes[node as usize].kind == Kind::Field
                && parent.is_some_and(|p| tree.nodes[p as usize].kind == Kind::Field);
            if !inner {
                operand_sites(tree, cx, node, &mut sites);
            }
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
                if tree.nodes[kid as usize].summary.lends {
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
            summarize(tree, cx, node);
            bound
        }
    }
}
