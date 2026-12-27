//! Checking one body, and the end of the program.
//!
//! A body is checked in two passes over its postorder nodes. The first runs backwards, from the
//! root, and gives each node the type its parent expects of it where the parent's own type says:
//! the result type of a function, the parameter types of a call or a constructor, the scrutinee's
//! type for each pattern. It resolves a constructor name that several types share where the
//! expected type is known from there. The second runs forwards, in evaluation order, so that each
//! node's children have their types when it is reached, and checks each node against its children.
//! A pattern is checked from its root, once the scrutinee is typed, because its sub-patterns need
//! the types of their constructor's fields.

use iona_base::{Code, Diagnostic, Span};

use iona_core::{Body, DefId, DefKind, Kind, Lang, PIPED_SEQ, Primitive, Program, UseMode};

use crate::vars::{Term, Var};

use crate::{BodyVars, GroupUse, Instance, Member, State, decl};

mod choice;
mod expect;
mod finish;
mod member;
mod pattern;

use choice::*;
use expect::*;
pub(crate) use finish::finish;
use member::*;
use pattern::*;

/// A use of a definition, instantiated: the variables of its parameters and result at this use.
pub(crate) struct Inst {
    pub params: Vec<Var>,
    pub ret: Var,
}

/// Checks the body of a function, which is `def`, and records its variables under `slot`.
pub(crate) fn body(st: &mut State, program: &Program, body: &mut Body, def: DefId, slot: u32) {
    let Some(sig) = st.sigs[def.index()].clone() else {
        return;
    };
    let n = body.len();
    let mut tv: Vec<Var> = (0..n).map(|_| st.vars.new_var()).collect();
    let mut calls: Vec<Option<Inst>> = (0..n).map(|_| None).collect();
    let mut insts: Vec<Instance> = Vec::new();
    let mut locals: Vec<Option<Var>> = vec![None; body.local_count as usize];
    for (local, param) in sig
        .params
        .iter()
        .enumerate()
        .take(body.param_count as usize)
    {
        locals[local] = Some(*param);
    }
    let mut exp: Vec<Option<Var>> = vec![None; n];
    let mut is_pat = vec![false; n];
    let mut pat_root = vec![false; n];
    if n > 0 {
        exp[n - 1] = Some(sig.ret);
    }

    // The expectations, from the root down.
    for i in (0..n).rev() {
        if is_pat[i] {
            continue;
        }
        match body.kind[i] {
            Kind::Let => {
                let kids = body.children(i);
                let (value, pattern, rest) = (kids[1], kids[2], kids[3]);
                mark_pattern(body, pattern, &mut is_pat, &mut pat_root);
                exp[value] = annotation(st, program, body, pattern);
                exp[pattern] = Some(tv[value]);
                exp[rest] = exp[i];
            }
            Kind::Match => {
                let kids = body.children(i);
                let scrutinee = kids[0];
                for &arm in &kids[1..] {
                    let parts = body.children(arm);
                    let (pattern, arm_body) = (parts[1], parts[2]);
                    mark_pattern(body, pattern, &mut is_pat, &mut pat_root);
                    exp[pattern] = Some(tv[scrutinee]);
                    exp[arm_body] = exp[i];
                }
            }
            Kind::Seq => {
                let kids = body.children(i);
                exp[kids[1]] = exp[i];
            }
            Kind::Call | Kind::Construct => {
                instantiate_call(st, program, body, slot, i, &mut calls, &mut exp, &mut insts);
            }
            Kind::CtorChoice => {
                resolve_choice(st, program, body, i, exp[i]);
                if body.kind[i] == Kind::Construct {
                    instantiate_call(st, program, body, slot, i, &mut calls, &mut exp, &mut insts);
                }
            }
            _ => {}
        }
    }

    // The types, in evaluation order.
    for i in 0..n {
        if is_pat[i] {
            if pat_root[i] {
                let expect = exp[i].unwrap_or_else(|| st.vars.new_var());
                check_pattern(st, program, body, &tv, &mut locals, i, expect, &mut insts);
            }
        } else {
            forward(
                st,
                program,
                body,
                slot,
                &mut tv,
                &mut locals,
                exp[i],
                i,
                &calls,
            );
        }
        drain(st, program);
    }

    // The result: the body's value, checked against the declared (or inferred) result type.
    if n > 0 {
        let root = n - 1;
        expect_type(
            st,
            program,
            tv[root],
            sig.ret,
            body.origin[root],
            Some((sig.ret_span, "the result type is declared here")),
            true,
            None,
        );
        drain(st, program);
    }
    st.bodies[slot as usize] = Some(BodyVars { nodes: tv, insts });
}

/// Instantiates a use of a function or a constructor: fresh variables for its type parameters, and
/// the parameters and result instantiated with them. The parameters' types are the expectations of
/// the arguments. A use of a generic member of the caller's own recursive group is recorded, since
/// the group uses its members at its own parameters only.
#[allow(clippy::too_many_arguments)]
fn instantiate_call(
    st: &mut State,
    program: &Program,
    body: &Body,
    slot: u32,
    i: usize,
    calls: &mut [Option<Inst>],
    exp: &mut [Option<Var>],
    insts: &mut Vec<Instance>,
) {
    let callee = DefId::new(body.payload[i] as usize);
    let Some(sig) = st.sigs[callee.index()].clone() else {
        return;
    };
    let arity = program.defs[callee.index()].arity();
    let span = body.origin[i];
    let args: Vec<Var> = (0..arity).map(|_| st.vars.new_var()).collect();
    let callee_slot = st.slot_of[callee.index()];
    let in_group = callee_slot != u32::MAX
        && st.component[callee_slot as usize] == st.component[slot as usize];
    if arity > 0 && in_group && st.vars.term(sig.ret).is_none() {
        let name = program.defs[callee.index()].name.clone();
        st.diags.push(
            Diagnostic::new(
                Code::TypeAnnotationNeeded,
                format!(
                    "the result type of `{name}` is not known where its recursive group uses it"
                ),
            )
            .with_primary(span, "this use needs the result type")
            .with_help(format!(
                "write the result type of `{name}`, such as `-> Int`"
            )),
        );
    }
    let params: Vec<Var> = sig
        .params
        .iter()
        .map(|&param| st.vars.instantiate(param, &args))
        .collect();
    let ret = st.vars.instantiate(sig.ret, &args);
    if arity > 0 {
        insts.push(Instance {
            node: i as u32,
            args: args.clone(),
            callee,
            span,
        });
        if in_group {
            st.group_uses.push(GroupUse {
                args: args.clone(),
                callee,
                span,
                caller_arity: body.param_count,
            });
        }
    }
    for (&kid, &param) in body.children(i).iter().zip(&params) {
        exp[kid] = Some(param);
    }
    calls[i] = Some(Inst { params, ret });
}

/// Marks a pattern's subtree, which the forward pass skips, and its root, which checks it.
fn mark_pattern(body: &Body, root: usize, is_pat: &mut [bool], pat_root: &mut [bool]) {
    let start = root + 1 - body.size[root] as usize;
    for flag in &mut is_pat[start..=root] {
        *flag = true;
    }
    pat_root[root] = true;
}

/// The type a `let` pattern's annotation gives its value, when the pattern is a name with one.
fn annotation(st: &mut State, program: &Program, body: &Body, pattern: usize) -> Option<Var> {
    if body.kind[pattern] != Kind::PVar || !crate::is_known(program, body.ty[pattern]) {
        return None;
    }
    Some(decl::var_of(program, &mut st.vars, Some(body.ty[pattern])))
}

/// The one step a node takes in the forward pass.
#[allow(clippy::too_many_arguments)]
fn forward(
    st: &mut State,
    program: &Program,
    body: &mut Body,
    slot: u32,
    tv: &mut [Var],
    locals: &mut [Option<Var>],
    expect: Option<Var>,
    i: usize,
    calls: &[Option<Inst>],
) {
    let kids = body.children(i);
    let span = body.origin[i];
    match body.kind[i] {
        Kind::Lit => {
            let int = st.vars.with_term(Term::Int);
            st.vars.unify(tv[i], int, false);
        }
        Kind::Local => match locals[body.payload[i] as usize] {
            Some(local) => match body.mode[i] {
                None => {
                    st.vars.unify(tv[i], local, false);
                }
                Some(mode) => {
                    // A written occurrence without fields: its type follows from its mode.
                    let place = deref_one(st, local);
                    let result = occurrence(st, mode, local, place, false);
                    st.vars.unify(tv[i], result, false);
                }
            },
            None => {
                let error = st.vars.with_term(Term::Err);
                st.vars.unify(tv[i], error, false);
            }
        },
        Kind::Member => {
            // A written path's top field read has the type its mode gives the place it reads, so
            // the place is a variable of its own, and the node is the occurrence of it.
            let mode = body.mode[i];
            let result = if mode.is_some() {
                st.vars.new_var()
            } else {
                tv[i]
            };
            let index = st.members.len();
            st.members.push(Member {
                body: slot,
                node: i as u32,
                symbol: body.payload[i],
                base: tv[kids[0]],
                result,
                span,
                field: None,
                done: false,
            });
            try_member(st, program, index);
            if let Some(mode) = mode {
                let out = occurrence(st, mode, result, result, true);
                st.vars.unify(tv[i], out, false);
            }
        }
        Kind::Method => {
            not_supported(st, span, "a method call", "14");
            let error = st.vars.with_term(Term::Err);
            st.vars.unify(tv[i], error, false);
        }
        Kind::PipeName => {
            not_supported(st, span, "a pipe stage whose name is also a method", "14");
            let error = st.vars.with_term(Term::Err);
            st.vars.unify(tv[i], error, false);
        }
        Kind::Call | Kind::Construct => {
            let callee = DefId::new(body.payload[i] as usize);
            let Some(callee_sig) = st.sigs[callee.index()].clone() else {
                return;
            };
            let Some(inst) = calls[i].as_ref() else {
                return;
            };
            let help = operator_help(program, callee);
            let secondary_label = if body.kind[i] == Kind::Call {
                "the parameter is declared here"
            } else {
                "the field is declared here"
            };
            for (k, &kid) in kids.iter().enumerate() {
                if let (Some(&param), Some(&at)) =
                    (inst.params.get(k), callee_sig.param_spans.get(k))
                {
                    expect_type(
                        st,
                        program,
                        tv[kid],
                        param,
                        body.origin[kid],
                        Some((at, secondary_label)),
                        true,
                        help.clone(),
                    );
                }
            }
            st.vars.unify(tv[i], inst.ret, false);
        }
        Kind::CtorChoice => {
            // Not resolved, and already reported.
            let error = st.vars.with_term(Term::Err);
            st.vars.unify(tv[i], error, false);
        }
        Kind::LetIntro | Kind::ArmIntro | Kind::Assign => {
            let unit = unit_var(st, program);
            if body.kind[i] == Kind::Assign {
                // A bare local names the place its reference points at, so that is the target's type;
                // a field read is a place already.
                let target = kids[0];
                if body.kind[target] == Kind::Local {
                    tv[target] = deref_one(st, tv[target]);
                }
                expect_type(
                    st,
                    program,
                    tv[kids[1]],
                    tv[target],
                    body.origin[kids[1]],
                    Some((body.origin[kids[0]], "the place written to is here")),
                    true,
                    None,
                );
            }
            st.vars.unify(tv[i], unit, false);
        }
        Kind::Let => {
            st.vars.unify(tv[i], tv[kids[3]], false);
        }
        Kind::Seq => {
            let unit = unit_var(st, program);
            if body.payload[i] == PIPED_SEQ {
                pipe_into_no_parameters(st, program, body, i, tv[kids[0]], unit);
            } else {
                expect_type(
                    st,
                    program,
                    tv[kids[0]],
                    unit,
                    body.origin[kids[0]],
                    None,
                    false,
                    Some("an item of a block that is not its last has type `()`".to_string()),
                );
            }
            st.vars.unify(tv[i], tv[kids[1]], false);
        }
        Kind::Arm => {
            st.vars.unify(tv[i], tv[kids[2]], false);
        }
        Kind::Match => {
            // Every arm has the match's type: the expected one, or else the first arm's.
            let result = expect.unwrap_or_else(|| st.vars.new_var());
            st.vars.unify(tv[i], result, false);
            let mut first: Option<Span> = None;
            for &arm in &kids[1..] {
                let arm_body = body.children(arm)[2];
                let at = body.origin[arm_body];
                let secondary = first.map(|f| (f, "the first arm has this type"));
                if first.is_none() {
                    first = Some(at);
                }
                expect_type(st, program, tv[arm_body], result, at, secondary, true, None);
            }
        }
        Kind::Field | Kind::PVar | Kind::PLit | Kind::PCtor | Kind::PCtorChoice => {
            // Patterns are checked from their roots, and a field read is produced here, so these
            // are not reached from the input.
            let error = st.vars.with_term(Term::Err);
            st.vars.unify(tv[i], error, false);
        }
    }
}
