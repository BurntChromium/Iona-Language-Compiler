//! The contexts of the nodes, decided top-down, and the temporaries they call for.
//!
//! A node's context says what its value is for: a reference of a mode (an argument to a reference
//! parameter, a result that is a reference), a value (copied or moved), a scrutinee, an assignment
//! target, or the base of a path. A non-place expression used where a reference is expected, and not
//! itself a reference, is bound to a fresh local, and the reference is taken to that local. The
//! binding is written where the expression was, so the arguments of the call are evaluated in a
//! different order: every argument before the temporary must be a literal, which has no effect to
//! reorder. A temporary in the result of the body is bound around the whole body, so the result
//! cannot be a reference to it, and the escape check reports that. A temporary anywhere else, such
//! as a branch of a match that is a reference, is not lowered yet.

use iona_core::{DefId, DefKind, Kind, MoveWhy, RefMode, Ty, TypeId};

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
    match root_ctx {
        Ctx::Ref(mode) if needs_temporary(tree, cx, root) => {
            // The body's result is a reference to a local bound around the whole body.
            let outer = bind_root(tree, cx, root, mode);
            tree.nodes[root as usize].ctx = Ctx::Value(MoveWhy::LetValue);
            tree.root = outer;
            stack.push((root, Some(outer)));
            bound += 1;
        }
        _ => stack.push((root, None)),
    }
    while let Some((node, parent)) = stack.pop() {
        bound += expand(tree, cx, node, parent, &mut stack);
    }
    bound
}

/// Whether a node used where a reference is expected needs a temporary: it is not a place, and it
/// is not a reference already.
fn needs_temporary(tree: &Tree, cx: &Cx<'_>, node: u32) -> bool {
    let entry = &tree.nodes[node as usize];
    !is_place(entry.kind) && !matches!(cx.types.get(entry.ty), Ty::Ref(..))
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
        // The children of a let are its marker, its value, its pattern and its body.
        Kind::Let => match slot {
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

/// Binds the body's result to a temporary, and returns the let that does it: the value is the
/// result, and the body is the reference to the temporary.
fn bind_root(tree: &mut Tree, cx: &mut Cx<'_>, root: u32, mode: RefMode) -> u32 {
    let (value_ty, span) = {
        let entry = &tree.nodes[root as usize];
        (entry.ty, entry.origin)
    };
    let local = tree.new_local(value_ty, span);
    let reference_ty = cx.types.intern(Ty::Ref(mode, value_ty));
    let occurrence = tree.push(
        Kind::Local,
        local,
        span,
        reference_ty,
        Ctx::Ref(mode),
        Vec::new(),
    );
    let binder = tree.push(Kind::PVar, local, span, value_ty, Ctx::Plain, Vec::new());
    let marker = tree.push(Kind::LetIntro, 0, span, cx.unit, Ctx::Plain, Vec::new());
    let scope = tree.push_list(&[local]);
    tree.push(
        Kind::Let,
        scope,
        span,
        reference_ty,
        Ctx::Ref(mode),
        vec![marker, root, binder, occurrence],
    )
}

/// Binds one child of `node` to a fresh local. The let wraps `inner`, the node or the lets already
/// made around it, and the child becomes a use of the local in `ctx`. Returns the let and the use.
fn bind_child(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    value: u32,
    ctx: Ctx,
    inner: u32,
    node_ctx: Ctx,
) -> (u32, u32) {
    let (value_ty, span) = {
        let entry = &tree.nodes[value as usize];
        (entry.ty, entry.origin)
    };
    let local = tree.new_local(value_ty, span);
    let use_ty = match ctx {
        Ctx::Ref(mode) => cx.types.intern(Ty::Ref(mode, value_ty)),
        _ => value_ty,
    };
    let occurrence = tree.push(Kind::Local, local, span, use_ty, ctx, Vec::new());
    let binder = tree.push(Kind::PVar, local, span, value_ty, Ctx::Plain, Vec::new());
    let marker = tree.push(Kind::LetIntro, 0, span, cx.unit, Ctx::Plain, Vec::new());
    let scope = tree.push_list(&[local]);
    let let_ty = tree.nodes[inner as usize].ty;
    let wrapper = tree.push(
        Kind::Let,
        scope,
        span,
        let_ty,
        node_ctx,
        vec![marker, value, binder, inner],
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
    } else {
        let last = (0..kids.len()).rev().find(|&slot| {
            matches!(slots[slot], Ctx::Ref(_)) && needs_temporary(tree, cx, kids[slot])
        });
        if let Some(last) = last {
            for slot in 0..=last {
                let child = kids[slot] as usize;
                let kind_of = tree.nodes[child].kind;
                if kind_of == Kind::Lit {
                    continue;
                }
                if matches!(slots[slot], Ctx::Ref(_)) && is_place(kind_of) {
                    continue;
                }
                bind[slot] = Some(match slots[slot] {
                    Ctx::Ref(mode)
                        if !matches!(cx.types.get(tree.nodes[child].ty), Ty::Ref(..)) =>
                    {
                        Ctx::Ref(mode)
                    }
                    // A reference value is copied into its temporary, and passed on as a value.
                    Ctx::Ref(_) => Ctx::Value(MoveWhy::Argument {
                        callee: DefId::new(tree.nodes[node as usize].payload as usize),
                    }),
                    other => other,
                });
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

    // Bind from the last child to the first, so the first bound child's let is the outermost.
    let node_ctx = tree.nodes[node as usize].ctx;
    let mut new_kids = kids.clone();
    let mut cur = node;
    let mut wrappers: Vec<Option<u32>> = vec![None; kids.len()];
    for slot in (0..kids.len()).rev() {
        let Some(ctx) = bind[slot] else { continue };
        let (wrapper, occurrence) = bind_child(tree, cx, kids[slot], ctx, cur, node_ctx);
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
