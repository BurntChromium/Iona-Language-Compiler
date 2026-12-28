//! Use modes for surface programs. A surface body comes from inference with no use modes: each path
//! occurrence and each match has its mode decided here, by the rules of the spec's "Use modes", and
//! a match by reference has its binders retyped to references. A textual program already carries its
//! modes, and is left as it is: the form of the program, decided once when it is read, says which.
//!
//! The pass has three steps per body, each linear in the body: the body is read into a tree
//! ([`tree`]), each node's context and each temporary the contexts call for are decided top-down
//! ([`context`]), and the modes are decided bottom-up in postorder ([`decide`]). The tree is then
//! written back as a body, so Own and lowering see the same form a textual body has.

mod context;
mod decide;
mod tree;

use iona_base::Diagnostic;
use iona_core::{Body, DefKind, Form, Lang, Program, Ty, TypeId, Types};

/// What the pass needs from the program: the type table, which it extends with reference types,
/// the definitions it reads callees from, the owned flag of each type, and the unit type.
pub(super) struct Cx<'a> {
    pub types: &'a mut Types,
    pub defs: &'a [iona_core::Def],
    pub owned: &'a [iona_core::Cap],
    pub unit: TypeId,
    pub diags: Vec<Diagnostic>,
}

/// Decides the use modes of every surface body of a program. Returns the diagnostics of the pass:
/// a move out of a reference, and a construct the pass does not lower yet. A body the pass changes
/// is written back as a body; any other body is left as it was read.
pub(super) fn decide_program(program: &mut Program) -> Vec<Diagnostic> {
    if program.form == Form::Textual {
        return Vec::new();
    }
    let Some(unit_def) = program.lang.get(Lang::Unit) else {
        return Vec::new();
    };
    let unit = program.types.intern(Ty::Data(unit_def));
    let mut changed: Vec<(usize, Body)> = Vec::new();
    let mut diags = Vec::new();
    {
        let defs: &[iona_core::Def] = &program.defs;
        let owned: &[iona_core::Cap] = &program.cap_ty;
        for (index, def) in defs.iter().enumerate() {
            let DefKind::Fn {
                params,
                ret,
                body: Some(body),
                ..
            } = &def.kind
            else {
                continue;
            };
            let mut tree = tree::Tree::from_body(body, params);
            let mut cx = Cx {
                types: &mut program.types,
                defs,
                owned,
                unit,
                diags: Vec::new(),
            };
            decide::settle_copied_lets(&mut tree, &cx);
            let temporaries = context::assign(&mut tree, &mut cx, *ret);
            let surface = decide::decide(&mut tree, &mut cx);
            diags.append(&mut cx.diags);
            if temporaries > 0 || surface {
                let post = tree.postorder();
                let mut decided = tree.to_body(&post);
                decided.decide_routes();
                changed.push((index, decided));
            }
        }
    }
    for (index, body) in changed {
        if let DefKind::Fn { body: slot, .. } = &mut program.defs[index].kind {
            *slot = Some(Box::new(body));
        }
    }
    diags
}
