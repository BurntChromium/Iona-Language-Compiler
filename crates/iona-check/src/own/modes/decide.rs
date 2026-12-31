//! The use modes, decided bottom-up in postorder: each path occurrence from its context, each match
//! from the uses its arms make of their binders, and the binders of a match by reference retyped.
//!
//! A match's binders are the only locals whose type is not known when their uses are seen: their
//! match decides it after its arms. Each use records what it does to a binder (a move of a value that
//! is not copyable, an edit), and the match reads those records, so no arm is scanned twice. A use's
//! mode never depends on a binder's type, only the type of the place it names, which the match does
//! not change; so only the uses of a binder with fields, whose root carries its declared type, are
//! revisited when the match decides.

use std::collections::HashMap;

use iona_base::Span;
use iona_core::{Kind, MoveWhy, RefMode, Ty, TypeId, UseMode, copyable_in, occurrence_result};

use super::super::diag;
use super::Cx;
use super::tree::{Ctx, Tree};

/// What the bottom-up pass knows of each local so far.
struct Facts {
    /// Whether the local is a binder of an arm whose match has not decided yet.
    pending: Vec<bool>,
    /// Whether an arm moves the binder, or writes through it.
    moved: Vec<bool>,
    written: Vec<bool>,
    /// Whether an arm uses the binder, or a path beneath it, where a reference is expected. Such a
    /// binder stays a reference; any other binder of a copyable type is a copy.
    referenced: Vec<bool>,
    /// The occurrences of a pending binder that have fields, whose root's type the match sets.
    fielded: Vec<Vec<u32>>,
    /// The moves of a reference binder that names no field, with the node of each move. Whether
    /// such a move is an error depends on the match: a match on a place makes the binder an owned
    /// value, and a match on any other expression keeps the binder a reference.
    escapes: Vec<(u32, u32)>,
}

/// Decides every node's use mode and the types of the binders a match makes references.
pub(super) fn decide(tree: &mut Tree, cx: &mut Cx<'_>) -> bool {
    let post = tree.postorder();
    // A textual body writes every mode, so it has nothing to decide.
    let surface = post.iter().any(|&node| {
        let entry = &tree.nodes[node as usize];
        entry.kind.is_place()
            && entry.mode.is_none()
            && entry.ctx != Ctx::Chain
            && entry.ctx != Ctx::Target
    });
    if !surface {
        return false;
    }
    let locals = tree.local_count as usize;
    let mut facts = Facts {
        pending: vec![false; locals],
        moved: vec![false; locals],
        written: vec![false; locals],
        referenced: vec![false; locals],
        fielded: vec![Vec::new(); locals],
        escapes: Vec::new(),
    };
    // Every binder of an arm is pending until its match decides, before any of its uses is seen.
    for &node in &post {
        if tree.nodes[node as usize].kind == Kind::Arm {
            let offset = tree.nodes[node as usize].payload;
            for &local in tree.list(offset) {
                facts.pending[local as usize] = true;
            }
        }
    }
    // Record matches whose whole owned `Cap::Value` scrutinee is dead after the match (and unused
    // inside its arms), so `match_decide` moves it instead of viewing + deep-copying every binder.
    let mut local_depth = if let Some(&root) = post.last() {
        compute_local_loop_depths(tree, root)
    } else {
        vec![0; tree.local_count as usize]
    };
    let dead_matches = if let Some(&root) = post.last() {
        find_dead_value_match_scrutinees(tree, cx, root, &local_depth)
    } else {
        vec![false; tree.nodes.len()]
    };
    for &node in &post {
        let entry = &tree.nodes[node as usize];
        match (entry.kind, entry.ctx) {
            (Kind::Local | Kind::Field, Ctx::Value(_) | Ctx::Holds) => {
                let why = match entry.ctx {
                    Ctx::Value(why) => why,
                    _ => MoveWhy::LetValue,
                };
                let mode = value_mode(tree, cx, node);
                set_path(tree, cx, &mut facts, node, mode, Some(why));
            }
            (Kind::Local | Kind::Field, Ctx::Pass) => {
                let mode = pass_mode(tree, cx, node);
                set_path_in(tree, cx, &mut facts, node, mode, None, true);
            }
            (Kind::Local | Kind::Field, Ctx::Ref(mode)) => {
                let mode = match mode {
                    RefMode::View => UseMode::View,
                    RefMode::Mut => UseMode::Mut,
                };
                set_path(tree, cx, &mut facts, node, mode, None);
            }
            (Kind::Local | Kind::Field, Ctx::Target) => {
                // An assignment writes its target, and the target's own mode is not written.
                let root = tree.path_root(node);
                let local = tree.nodes[root as usize].payload as usize;
                if facts.pending[local] {
                    facts.written[local] = true;
                }
                if tree.nodes[node as usize].kind == Kind::Field {
                    settle_root_type(tree, &mut facts, node, root);
                } else {
                    // A written name has the type of the place it names, as a textual write has.
                    tree.nodes[node as usize].ty = place_type(tree, cx, node);
                }
            }
            (Kind::Match, _) => {
                match_decide(tree, cx, &mut facts, node, dead_matches[node as usize])
            }
            _ => {}
        }
    }
    // The copies bound by a match are new nodes, so the types are settled over a postorder that has
    // them.
    let post = tree.postorder();
    settle_types(tree, cx, &post);
    if let Some(&root) = post.last() {
        if (tree.local_count as usize) != local_depth.len() {
            local_depth = compute_local_loop_depths(tree, root);
        }
        promote_last_use_copies(tree, cx, root, &local_depth);
    }
    true
}

/// Computes the `Kind::For` nesting depth at which each local is declared.
///
/// Parameters and locals declared outside any `for` loop have depth `0`. A loop variable and any
/// local bound inside a `for` body have depth `depth + 1`. Used by both backward liveness passes so
/// outer `Cap::Value` locals are never moved or consumed inside a loop body that may repeat.
fn compute_local_loop_depths(tree: &Tree, root: u32) -> Vec<u32> {
    let mut depths = vec![0u32; tree.local_count as usize];
    let mut stack = vec![(root, 0u32)];
    while let Some((node, depth)) = stack.pop() {
        let entry = &tree.nodes[node as usize];
        match entry.kind {
            Kind::For => {
                let var = entry.payload as usize;
                if var < depths.len() {
                    depths[var] = depth + 1;
                }
                if let Some(&start) = entry.kids.first() {
                    stack.push((start, depth));
                }
                if let Some(&end) = entry.kids.get(1) {
                    stack.push((end, depth));
                }
                if let Some(&body) = entry.kids.get(2) {
                    stack.push((body, depth + 1));
                }
            }
            Kind::Let | Kind::Arm => {
                for &local in tree.list(entry.payload) {
                    let l = local as usize;
                    if l < depths.len() {
                        depths[l] = depth;
                    }
                }
                for &kid in &entry.kids {
                    stack.push((kid, depth));
                }
            }
            _ => {
                for &kid in &entry.kids {
                    stack.push((kid, depth));
                }
            }
        }
    }
    depths
}

/// Records every `Kind::Match` whose scrutinee is a whole owned `Cap::Value` local that is dead
/// after the match and never referenced inside its arms.
///
/// Moving such a scrutinee lets `match_decide` bind its fields directly instead of viewing the
/// scrutinee and wrapping every arm in `bind_copies`, which otherwise deep-copies recursive ADTs
/// (`Tree`, `List`, etc.) at every recursive step.
fn find_dead_value_match_scrutinees(
    tree: &Tree,
    cx: &Cx<'_>,
    root: u32,
    local_depth: &[u32],
) -> Vec<bool> {
    enum Step {
        Visit(u32),
        SetLoopDepth(u32),
        MatchArms {
            node: u32,
            scrut: Option<u32>,
            arms: Vec<u32>,
            next: usize,
            after: Vec<bool>,
            joined: Vec<bool>,
        },
        MergeArm {
            node: u32,
            scrut: Option<u32>,
            arms: Vec<u32>,
            next: usize,
            after: Vec<bool>,
            joined: Vec<bool>,
        },
    }
    let mut dead_matches = vec![false; tree.nodes.len()];
    let mut live = vec![false; tree.local_count as usize];
    let mut loop_depth = 0u32;
    let mut stack = vec![Step::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::SetLoopDepth(d) => loop_depth = d,
            Step::Visit(node) => match tree.nodes[node as usize].kind {
                Kind::Local => {
                    let l = tree.nodes[node as usize].payload as usize;
                    if l < live.len() {
                        live[l] = true;
                    }
                }
                Kind::Field => {
                    let r = tree.path_root(node);
                    let l = tree.nodes[r as usize].payload as usize;
                    if l < live.len() {
                        live[l] = true;
                    }
                }
                Kind::For => {
                    let kids = &tree.nodes[node as usize].kids;
                    if let Some(&start) = kids.first() {
                        stack.push(Step::Visit(start));
                    }
                    if let Some(&end) = kids.get(1) {
                        stack.push(Step::Visit(end));
                    }
                    if let Some(&body) = kids.get(2) {
                        stack.push(Step::SetLoopDepth(loop_depth));
                        loop_depth += 1;
                        stack.push(Step::Visit(body));
                    }
                }
                Kind::Match => {
                    let kids = tree.nodes[node as usize].kids.clone();
                    let scrut = kids.first().copied();
                    let arms = kids[1..].to_vec();
                    let after = live.clone();
                    let joined = vec![false; live.len()];
                    stack.push(Step::MatchArms {
                        node,
                        scrut,
                        arms,
                        next: 0,
                        after,
                        joined,
                    });
                }
                _ => {
                    for &kid in &tree.nodes[node as usize].kids {
                        stack.push(Step::Visit(kid));
                    }
                }
            },
            Step::MatchArms {
                node,
                scrut,
                arms,
                next,
                after,
                joined,
            } => {
                if let Some(&arm) = arms.get(next) {
                    live.copy_from_slice(&after);
                    stack.push(Step::MergeArm {
                        node,
                        scrut,
                        arms,
                        next: next + 1,
                        after,
                        joined,
                    });
                    stack.push(Step::Visit(arm));
                } else {
                    live.copy_from_slice(&joined);
                    if let Some(s) = scrut {
                        if tree.nodes[s as usize].kind == Kind::Local {
                            let l = tree.nodes[s as usize].payload as usize;
                            let local_in_loop =
                                local_depth.get(l).copied().unwrap_or(0) >= loop_depth;
                            if l < live.len()
                                && !live[l]
                                && local_in_loop
                                && is_value_owned_local(tree, cx, l)
                            {
                                dead_matches[node as usize] = true;
                            }
                        }
                        stack.push(Step::Visit(s));
                    }
                }
            }
            Step::MergeArm {
                node,
                scrut,
                arms,
                next,
                after,
                mut joined,
            } => {
                for (j, a) in joined.iter_mut().zip(live.iter()) {
                    *j |= *a;
                }
                stack.push(Step::MatchArms {
                    node,
                    scrut,
                    arms,
                    next,
                    after,
                    joined,
                });
            }
        }
    }
    dead_matches
}

/// Promotes the last use of a whole `Cap::Value` local from `UseMode::Copy` to `UseMode::Move`.
///
/// This is the core Perceus last-use optimization: when a `Value` (e.g. `Buf`, `String`, `Vec`) is
/// never used again on any path after a `Copy` site, moving it avoids an unnecessary `Retain`/`Drop`
/// pair and keeps `rc == 1` so subsequent CoW mutations stay in-place instead of cloning.
fn promote_last_use_copies(tree: &mut Tree, cx: &Cx<'_>, root: u32, local_depth: &[u32]) {
    enum Step {
        Visit(u32),
        SetLoopDepth(u32),
        /// Save liveness snapshot and begin arm `next` of `arms`.
        MatchArms {
            scrut: Option<u32>,
            arms: Vec<u32>,
            next: usize,
            after: Vec<bool>,
            joined: Vec<bool>,
        },
        /// Merge current `live` into `joined`, then move to the next arm or scrutinee.
        MergeArm {
            scrut: Option<u32>,
            arms: Vec<u32>,
            next: usize,
            after: Vec<bool>,
            joined: Vec<bool>,
        },
    }
    let mut live = vec![false; tree.local_count as usize];
    let mut loop_depth = 0u32;
    let mut stack = vec![Step::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::SetLoopDepth(d) => loop_depth = d,
            Step::Visit(node) => match tree.nodes[node as usize].kind {
                Kind::Local => {
                    let l = tree.nodes[node as usize].payload as usize;
                    if l < live.len() {
                        let local_in_loop = local_depth.get(l).copied().unwrap_or(0) >= loop_depth;
                        if tree.nodes[node as usize].mode == Some(UseMode::Copy)
                            && !live[l]
                            && local_in_loop
                            && is_value_owned_local(tree, cx, l)
                        {
                            tree.nodes[node as usize].mode = Some(UseMode::Move);
                        }
                        live[l] = true;
                    }
                }
                Kind::Field => {
                    let r = tree.path_root(node);
                    let l = tree.nodes[r as usize].payload as usize;
                    if l < live.len() {
                        live[l] = true;
                    }
                }
                Kind::For => {
                    let kids = &tree.nodes[node as usize].kids;
                    if let Some(&start) = kids.first() {
                        stack.push(Step::Visit(start));
                    }
                    if let Some(&end) = kids.get(1) {
                        stack.push(Step::Visit(end));
                    }
                    if let Some(&body) = kids.get(2) {
                        stack.push(Step::SetLoopDepth(loop_depth));
                        loop_depth += 1;
                        stack.push(Step::Visit(body));
                    }
                }
                Kind::Match => {
                    let kids = tree.nodes[node as usize].kids.clone();
                    let scrut = kids.first().copied();
                    let arms = kids[1..].to_vec();
                    let after = live.clone();
                    let joined = vec![false; live.len()];
                    stack.push(Step::MatchArms {
                        scrut,
                        arms,
                        next: 0,
                        after,
                        joined,
                    });
                }
                _ => {
                    let kids = &tree.nodes[node as usize].kids;
                    for &kid in kids.iter() {
                        stack.push(Step::Visit(kid));
                    }
                }
            },
            Step::MatchArms {
                scrut,
                arms,
                next,
                after,
                joined,
            } => {
                if let Some(&arm) = arms.get(next) {
                    live.copy_from_slice(&after);
                    stack.push(Step::MergeArm {
                        scrut,
                        arms,
                        next: next + 1,
                        after,
                        joined,
                    });
                    stack.push(Step::Visit(arm));
                } else {
                    live.copy_from_slice(&joined);
                    if let Some(s) = scrut {
                        stack.push(Step::Visit(s));
                    }
                }
            }
            Step::MergeArm {
                scrut,
                arms,
                next,
                after,
                mut joined,
            } => {
                for (j, a) in joined.iter_mut().zip(live.iter()) {
                    *j |= *a;
                }
                stack.push(Step::MatchArms {
                    scrut,
                    arms,
                    next,
                    after,
                    joined,
                });
            }
        }
    }
}

fn is_value_owned_local(tree: &Tree, cx: &Cx<'_>, local: usize) -> bool {
    let Some(ty) = tree.local_ty.get(local).copied().flatten() else {
        return false;
    };
    !matches!(cx.types.get(ty), Ty::Ref(..)) && iona_core::cap_in(cx.owned, ty).is_value()
}

/// Settles the types of the nodes that take their type from a child, bottom-up. The types inference
/// gave them may name a reference that a use no longer is: a copy of a binder that holds a reference
/// reads the value it names. A let binder takes the type of its value, and a let, an arm, a
/// sequence or a match takes the type of its result.
fn settle_types(tree: &mut Tree, cx: &Cx<'_>, post: &[u32]) {
    for &node in post {
        let at = node as usize;
        let kids = tree.nodes[at].kids.clone();
        match tree.nodes[at].kind {
            Kind::Let => {
                let (value, binder, body) = (kids[1], kids[2], kids[3]);
                let ty = tree.nodes[value as usize].ty;
                if tree.nodes[binder as usize].kind == Kind::PVar {
                    tree.nodes[binder as usize].ty = ty;
                    let local = tree.nodes[binder as usize].payload as usize;
                    tree.local_ty[local] = Some(ty);
                }
                tree.nodes[at].ty = tree.nodes[body as usize].ty;
            }
            Kind::Arm => tree.nodes[at].ty = tree.nodes[kids[2] as usize].ty,
            Kind::Seq => tree.nodes[at].ty = tree.nodes[kids[1] as usize].ty,
            Kind::Match => {
                // The match has the type of its first arm that is a value, as the temporary bound
                // around it does (see the tail type in `context`); a match of references has the first.
                let arms = &kids[1..];
                let pick = arms
                    .iter()
                    .copied()
                    .find(|&arm| !matches!(cx.types.get(tree.nodes[arm as usize].ty), Ty::Ref(..)))
                    .or_else(|| arms.first().copied());
                if let Some(arm) = pick {
                    tree.nodes[at].ty = tree.nodes[arm as usize].ty;
                }
            }
            _ => {}
        }
    }
}

/// Settles the type of a `let` binder whose value is a place of reference type. A `let` holds a
/// reference only when it is bound to a call that returns one, so such a `let` copies the place,
/// which reads the value it names: the binder, and every occurrence of it, has the owned type of the
/// place. Inference typed them as the reference, which made a result that names them a reference to
/// a local. This runs before the contexts, which read the types.
pub fn settle_copied_lets(tree: &mut Tree, cx: &Cx<'_>) {
    let mut owned: HashMap<u32, TypeId> = HashMap::new();
    for node in 0..tree.nodes.len() {
        if tree.nodes[node].kind != Kind::Let {
            continue;
        }
        let kids = tree.nodes[node].kids.clone();
        let (value, binder) = (kids[1], kids[2]);
        let is_path = tree.nodes[value as usize].kind.is_place();
        if !is_path || tree.nodes[binder as usize].kind != Kind::PVar {
            continue;
        }
        let value_ty = tree.nodes[value as usize].ty;
        let inner = owned_part(cx, value_ty);
        if inner != value_ty {
            owned.insert(tree.nodes[binder as usize].payload, inner);
        }
    }
    if owned.is_empty() {
        return;
    }
    for entry in tree.nodes.iter_mut() {
        if matches!(entry.kind, Kind::PVar | Kind::Local)
            && let Some(&ty) = owned.get(&entry.payload)
        {
            entry.ty = ty;
        }
    }
    for (local, ty) in owned {
        tree.local_ty[local as usize] = Some(ty);
    }
}

/// The mode of a path used as a value: a copy of a copyable place, and a move otherwise.
fn value_mode(tree: &Tree, cx: &Cx<'_>, node: u32) -> UseMode {
    if copyable_in(cx.owned, place_type(tree, cx, node)) {
        UseMode::Copy
    } else {
        UseMode::Move
    }
}

/// The type of the place a path names: the type of its last field, or of its root local without the
/// reference that binds it.
fn place_type(tree: &Tree, cx: &Cx<'_>, node: u32) -> TypeId {
    if tree.nodes[node as usize].kind == Kind::Field {
        return tree.nodes[node as usize].ty;
    }
    let local = tree.nodes[node as usize].payload as usize;
    let declared = tree.local_ty[local].unwrap_or(tree.nodes[node as usize].ty);
    match cx.types.get(declared) {
        Ty::Ref(_, inner) => inner,
        _ => declared,
    }
}

/// The mode of a path passed on as a reference: a whole reference local is moved as itself, and any
/// other path is used as a value.
fn pass_mode(tree: &Tree, cx: &Cx<'_>, node: u32) -> UseMode {
    if tree.nodes[node as usize].kind == Kind::Local {
        let local = tree.nodes[node as usize].payload as usize;
        let declared = tree.local_ty[local].unwrap_or(tree.nodes[node as usize].ty);
        if matches!(cx.types.get(declared), Ty::Ref(..)) {
            return UseMode::Move;
        }
    }
    value_mode(tree, cx, node)
}

/// Sets a path's mode and the type its top node produces, and records what the use does to the
/// root local: a move of a value that is not copyable, and an edit, are what a match reads.
fn set_path(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    facts: &mut Facts,
    node: u32,
    mode: UseMode,
    why: Option<MoveWhy>,
) {
    set_path_in(tree, cx, facts, node, mode, why, false);
}

/// The diagnostic of a move of a reference that names no field, at the move.
fn report_escape(tree: &Tree, cx: &mut Cx<'_>, local: usize, node: u32) {
    let subject = diag::local_subject(&tree.local_names[local], tree.local_temporary[local]);
    let span = tree.nodes[node as usize].origin;
    let borrow = tree.local_span[local].unwrap_or(span);
    cx.diags
        .push(diag::move_out_of_reference(&subject, span, borrow));
}

/// [`set_path`], where `passes` says the path is a reference passed on as it is, so moving the
/// reference itself is not a move out of it.
fn set_path_in(
    tree: &mut Tree,
    cx: &mut Cx<'_>,
    facts: &mut Facts,
    node: u32,
    mode: UseMode,
    why: Option<MoveWhy>,
    passes: bool,
) {
    let root = tree.path_root(node);
    let local = tree.nodes[root as usize].payload as usize;
    let has_fields = tree.nodes[node as usize].kind == Kind::Field;
    let place = place_type(tree, cx, node);
    let declared = tree.local_ty[local].unwrap_or(place);
    let root_is_ref = matches!(cx.types.get(declared), Ty::Ref(..));
    if mode == UseMode::Move && !has_fields && root_is_ref && !passes {
        // A move of a reference that names no field would move out of the reference's target.
        if facts.pending[local] {
            facts.escapes.push((local as u32, node));
        } else {
            report_escape(tree, cx, local, node);
        }
    }
    if facts.pending[local] {
        match mode {
            UseMode::Move => facts.moved[local] = true,
            UseMode::Mut => {
                facts.written[local] = true;
                facts.referenced[local] = true;
            }
            UseMode::View => facts.referenced[local] = true,
            UseMode::Copy => {}
        }
        if has_fields {
            facts.fielded[local].push(node);
        }
    }
    if mode == UseMode::Move
        && let Some(why) = why
    {
        tree.moves.push((node, why));
    }
    let result = occurrence_result(
        declared,
        root_is_ref,
        mode,
        place,
        has_fields,
        |reference, inner| cx.types.intern(Ty::Ref(reference, inner)),
    );
    tree.nodes[node as usize].mode = Some(mode);
    tree.nodes[node as usize].ty = result;
    if has_fields {
        // The root carries its declared type, which a match may change to a reference.
        tree.nodes[root as usize].ty = declared;
    }
}

/// Sets the root of a path's type to its local's declared type, after a match changed the type.
fn settle_root_type(tree: &mut Tree, facts: &mut Facts, node: u32, root: u32) {
    let local = tree.nodes[root as usize].payload as usize;
    if facts.pending[local] {
        facts.fielded[local].push(node);
    }
    if let Some(declared) = tree.local_ty[local] {
        tree.nodes[root as usize].ty = declared;
    }
}

/// Decides a match on a place: the mode of the place, from the uses its arms make of the binders,
/// and the binders' types when the match is by reference.
fn match_decide(tree: &mut Tree, cx: &mut Cx<'_>, facts: &mut Facts, node: u32, scrut_dead: bool) {
    let kids = tree.nodes[node as usize].kids.clone();
    let scrutinee = kids[0];
    let is_place = tree.nodes[scrutinee as usize].kind.is_place();
    let arms = &kids[1..];
    let mut binders: Vec<u32> = Vec::new();
    for &arm in arms {
        let offset = tree.nodes[arm as usize].payload;
        binders.extend_from_slice(tree.list(offset));
    }
    if !is_place {
        // A match on any other expression moves it. Its binders keep the types of their fields, so a
        // reference binder that an arm moves is a move out of a reference, as it is for a parameter.
        let binder_set: std::collections::HashSet<u32> = binders.iter().copied().collect();
        let escapes = std::mem::take(&mut facts.escapes);
        let (mine, rest): (Vec<_>, Vec<_>) = escapes
            .into_iter()
            .partition(|(local, _)| binder_set.contains(local));
        facts.escapes = rest;
        for (local, node) in mine {
            report_escape(tree, cx, local as usize, node);
        }
        return;
    }
    let moved = binders.iter().any(|&b| facts.moved[b as usize]);
    let written = binders.iter().any(|&b| facts.written[b as usize]);
    let mode = if moved || (scrut_dead && !written) {
        UseMode::Move
    } else if written {
        UseMode::Mut
    } else {
        UseMode::View
    };
    set_path(tree, cx, facts, scrutinee, mode, Some(MoveWhy::Scrutinee));
    // Each binder of the arms' patterns has the type of its field under the match's mode: owned by
    // a move, and a reference of the mode otherwise. Inference may have typed a binder of a
    // reference as a reference already, so the owned part is taken first.
    let reference = match mode {
        UseMode::Move => None,
        UseMode::Mut => Some(RefMode::Mut),
        UseMode::View | UseMode::Copy => Some(RefMode::View),
    };
    for &arm in arms {
        let pattern = tree.nodes[arm as usize].kids[1];
        let mut work = vec![pattern];
        // The binders of this arm that are copies: the pattern node and the local each binds.
        let mut copied: Vec<(u32, u32)> = Vec::new();
        while let Some(at) = work.pop() {
            let entry = &tree.nodes[at as usize];
            if entry.kind == Kind::PVar {
                let local = entry.payload as usize;
                let base = owned_part(cx, entry.ty);
                let by_copy = reference.is_some()
                    && copyable_in(cx.owned, base)
                    && !facts.moved[local]
                    && !facts.written[local]
                    && !facts.referenced[local];
                if by_copy {
                    tree.nodes[at as usize].ty = base;
                    tree.local_ty[local] = Some(base);
                    copied.push((at, local as u32));
                } else {
                    let ty = match reference {
                        Some(r) => cx.types.intern(Ty::Ref(r, base)),
                        None => base,
                    };
                    tree.nodes[at as usize].ty = ty;
                    tree.local_ty[local] = Some(ty);
                }
            }
            work.extend(tree.nodes[at as usize].kids.iter().copied());
        }
        if let Some(r) = reference {
            bind_copies(tree, cx, arm, &copied, r);
        }
    }
    for &b in &binders {
        let local = b as usize;
        facts.pending[local] = false;
        let fielded = std::mem::take(&mut facts.fielded[local]);
        for path in fielded {
            let root = tree.path_root(path);
            if let Some(declared) = tree.local_ty[local] {
                tree.nodes[root as usize].ty = declared;
            }
        }
    }
}

/// Makes each copied binder of an arm a reference under a fresh name, and binds the binder to a copy
/// of that reference at the start of the arm: `let b = copy b'` wraps the arm's body, so the copy is
/// taken on arm entry. The arm lists the fresh names in place of the copied ones.
fn bind_copies(tree: &mut Tree, cx: &mut Cx<'_>, arm: u32, copied: &[(u32, u32)], mode: RefMode) {
    if copied.is_empty() {
        return;
    }
    let mut renamed: HashMap<u32, u32> = HashMap::with_capacity(copied.len());
    let mut lets: Vec<(u32, u32, TypeId, Span)> = Vec::with_capacity(copied.len());
    for &(at, local) in copied {
        let base = tree.local_ty[local as usize].expect("a copied binder has its type");
        let span = tree.nodes[at as usize].origin;
        let name = tree.local_names[local as usize].clone();
        let temporary = tree.local_temporary[local as usize];
        let reference_ty = cx.types.intern(Ty::Ref(mode, base));
        let fresh = tree.new_named_local(name, temporary, reference_ty, span);
        tree.nodes[at as usize].payload = fresh;
        tree.nodes[at as usize].ty = reference_ty;
        renamed.insert(local, fresh);
        lets.push((local, fresh, base, span));
    }
    let offset = tree.nodes[arm as usize].payload;
    let list: Vec<u32> = tree
        .list(offset)
        .iter()
        .map(|local| renamed.get(local).copied().unwrap_or(*local))
        .collect();
    tree.nodes[arm as usize].payload = tree.push_list(&list);
    // The copies are nested in order: the first binder's let is the outermost.
    let mut body = tree.nodes[arm as usize].kids[2];
    let body_ty = tree.nodes[body as usize].ty;
    for &(local, fresh, base, span) in lets.iter().rev() {
        let value = tree.push(
            Kind::Local,
            fresh,
            span,
            base,
            Ctx::Value(MoveWhy::LetValue),
            Vec::new(),
        );
        tree.nodes[value as usize].mode = Some(UseMode::Copy);
        let binder = tree.push(Kind::PVar, local, span, base, Ctx::Plain, Vec::new());
        let marker = tree.push(Kind::LetIntro, 0, span, cx.unit, Ctx::Plain, Vec::new());
        let scope = tree.push_list(&[local]);
        body = tree.push(
            Kind::Let,
            scope,
            span,
            body_ty,
            Ctx::Plain,
            vec![marker, value, binder, body],
        );
    }
    tree.nodes[arm as usize].kids[2] = body;
}

/// The type without a reference on it: the field's own type.
fn owned_part(cx: &Cx<'_>, ty: TypeId) -> TypeId {
    match cx.types.get(ty) {
        Ty::Ref(_, inner) => inner,
        _ => ty,
    }
}
