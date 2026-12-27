//! Sums that hold references. A call or a constructor may give a value whose type has a reference
//! as an argument, such as `Option[view T]`. Such a value is a value of its own: it is matched at
//! once, and only a body's result may carry one out. Which nodes are results is decided here, once,
//! from the body's shape.

use iona_core::{Body, Kind, RefMode, Ty, TypeId, Types};

/// Whether a type has a reference as an argument of an applied type. A reference at the top is not
/// one: a call that returns a reference is handled by the reference rules.
pub(super) fn holds_reference(types: &Types, ty: TypeId) -> bool {
    match types.get(ty) {
        Ty::Apply(head, arg) => contains_reference(types, head) || contains_reference(types, arg),
        _ => false,
    }
}

fn contains_reference(types: &Types, ty: TypeId) -> bool {
    match types.get(ty) {
        Ty::Ref(..) => true,
        Ty::Apply(head, arg) => contains_reference(types, head) || contains_reference(types, arg),
        _ => false,
    }
}

/// For each node, whether its value is the body's result: the root, and the tails of sequences,
/// lets, arms and early exits below it. A node is visited once, so this is linear in the body.
pub(super) fn result_nodes(body: &Body) -> Vec<bool> {
    let n = body.len();
    let mut result = vec![false; n];
    if n == 0 {
        return result;
    }
    let mut stack = vec![n - 1];
    while let Some(i) = stack.pop() {
        if std::mem::replace(&mut result[i], true) {
            continue;
        }
        let kids = body.children(i);
        match body.kind[i] {
            Kind::Seq => stack.extend(kids.last().copied()),
            // The children of a let are its marker, its value, its pattern and its body.
            Kind::Let => stack.extend(kids.get(3).copied()),
            // The children of a match are its scrutinee and its arms.
            Kind::Match => stack.extend(kids.iter().skip(1).copied()),
            // The children of an arm are its marker, its pattern and its body.
            Kind::Arm => stack.extend(kids.get(2).copied()),
            Kind::Exit => stack.extend(kids.iter().copied()),
            _ => {}
        }
    }
    result
}

/// The mode of the references a sum holds: edit when any of them is an edit reference, else view.
/// A sum holding both kinds is written through when any part is.
pub(super) fn sum_mode(types: &Types, ty: TypeId) -> RefMode {
    if has_edit(types, ty) {
        RefMode::Edit
    } else {
        RefMode::View
    }
}

fn has_edit(types: &Types, ty: TypeId) -> bool {
    match types.get(ty) {
        Ty::Ref(RefMode::Edit, _) => true,
        Ty::Ref(RefMode::View, inner) => has_edit(types, inner),
        Ty::Apply(head, arg) => has_edit(types, head) || has_edit(types, arg),
        _ => false,
    }
}

/// For each node, whether it is the scrutinee of a match: the only place a call's sum of references
/// is accepted, since the match binds the references at once.
pub(super) fn scrutinees(body: &Body) -> Vec<bool> {
    let mut out = vec![false; body.len()];
    for i in 0..body.len() {
        if body.kind[i] == Kind::Match
            && let Some(&scrutinee) = body.children(i).first()
        {
            out[scrutinee] = true;
        }
    }
    out
}
