//! The end of the program: the types that are still unknown are reported.

use super::*;
use crate::vars::{Frozen, Term};
use call::CallState;
use iona_core::{Lang, Ty};
use std::collections::HashSet;

/// A type argument that nothing constrains is `Never`. Once every body and every call is checked,
/// the type arguments still unbound are fixed by nothing in the program, so each one, and each
/// variable inside it, is bound to `Never`. This is skipped when anything is still waiting on a
/// type: a call or a field read that is not yet resolved may still fix an argument, and in that
/// case the argument is reported as before. A program without the `Never` role gets no default.
fn default_unconstrained(st: &mut State, program: &Program, bodies: &[(DefId, Box<Body>)]) {
    let Some(never) = program.lang.get(Lang::Never) else {
        return;
    };
    let waiting = st.members.iter().any(|member| !member.done)
        || st
            .calls
            .iter()
            .any(|call| matches!(call.state, CallState::Waiting));
    if waiting {
        return;
    }
    let mut seen = HashSet::new();
    let mut args: Vec<crate::Var> = Vec::new();
    for (k, _) in bodies.iter().enumerate() {
        let Some(vars) = st.bodies[k].as_ref() else {
            continue;
        };
        args.extend(
            vars.insts
                .iter()
                .flat_map(|instance| unbounded_args(program, instance.callee, &instance.args)),
        );
    }
    for call in &st.calls {
        if let CallState::Resolved(r) = &call.state {
            args.extend(unbounded_args(program, r.callee, &r.inst));
        }
    }
    for arg in args {
        st.vars.default_unbound(arg, Term::Data(never), &mut seen);
    }
}

/// The end of the program: each type that is still unknown is reported, asking for an annotation.
/// Results are always reported. Bindings and field reads are reported only when nothing else is,
/// since a binding that waits on a result the result's report already names is the same mistake.
pub(crate) fn finish(st: &mut State, program: &Program, bodies: &[(DefId, Box<Body>)]) {
    for (def, _) in bodies {
        let Some(sig) = st.sigs[def.index()].clone() else {
            continue;
        };
        if st.vars.term(sig.ret).is_none() {
            let name = program.defs[def.index()].name.clone();
            st.diags.push(
                Diagnostic::new(
                    Code::TypeAnnotationNeeded,
                    format!("the result type of `{name}` cannot be inferred from its body"),
                )
                .with_primary(sig.ret_span, "the result type is not known here")
                .with_help("write the result type, such as `-> Int`"),
            );
        }
    }
    if !st.diags.is_empty() {
        return;
    }
    default_unconstrained(st, program, bodies);
    instantiations(st, program, bodies);
    polymorphic_recursion(st, program);
    if !st.diags.is_empty() {
        return;
    }
    call::finish_unresolved(st, program);
    for member in &st.members {
        if !member.done {
            st.diags.push(
                Diagnostic::new(
                    Code::TypeAnnotationNeeded,
                    "the type of the value this field is read from cannot be inferred",
                )
                .with_primary(member.span, "this field is read here")
                .with_help("write a type annotation on the parameter or result it comes from"),
            );
        }
    }
    for (k, (_, body)) in bodies.iter().enumerate() {
        let Some(vars) = st.bodies[k].as_ref() else {
            continue;
        };
        let nodes = vars.nodes.clone();
        for (i, var) in nodes.into_iter().enumerate() {
            if body.kind[i] == Kind::PVar && st.vars.term(var).is_none() {
                let name = body.local_names[body.payload[i] as usize].clone();
                st.diags.push(
                    Diagnostic::new(
                        Code::TypeAnnotationNeeded,
                        format!("the type of `{name}` cannot be inferred"),
                    )
                    .with_primary(body.origin[i], "this binding's type is not known here")
                    .with_help("write a type annotation on the binding or the value it comes from"),
                );
                break;
            }
        }
    }
}

/// Each use of a generic definition whose type arguments are still unknown is reported: the
/// argument is not fixed by anything in the program, so it needs an annotation.
/// Reports each body's first use of a generic definition whose type arguments nothing fixes.
fn instantiations(st: &mut State, program: &Program, bodies: &[(DefId, Box<Body>)]) {
    let mut memo = crate::Memo::new();
    let mut scratch = iona_core::Types::new();
    // The resolved method calls of each body, grouped once, so that each body reads only its own.
    let mut calls_of: Vec<Vec<usize>> = vec![Vec::new(); bodies.len()];
    for (index, call) in st.calls.iter().enumerate() {
        calls_of[call.slot as usize].push(index);
    }
    for (k, (_, _)) in bodies.iter().enumerate() {
        let Some(vars) = st.bodies[k].as_ref() else {
            continue;
        };
        let mut instances: Vec<(Vec<crate::Var>, DefId, Span)> = vars
            .insts
            .iter()
            .map(|instance| (instance.args.clone(), instance.callee, instance.span))
            .collect();
        instances.extend(calls_of[k].iter().filter_map(|&index| {
            let call = &st.calls[index];
            match &call.state {
                CallState::Resolved(r) if !r.inst.is_empty() => {
                    Some((r.inst.clone(), r.callee, call.name_span))
                }
                _ => None,
            }
        }));
        for (args, callee, span) in instances {
            let unknown = args
                .iter()
                .any(|&arg| st.vars.freeze(arg, &mut scratch, &mut memo) == Frozen::Unknown);
            if unknown {
                let name = program.defs[callee.index()].name.clone();
                st.diags.push(
                    Diagnostic::new(
                        Code::TypeAnnotationNeeded,
                        format!("the type arguments of `{name}` cannot be inferred"),
                    )
                    .with_primary(span, format!("`{name}` is used here, and nothing fixes its type"))
                    .with_help("write a type annotation on the binding or the value it comes from, such as `let x : Option[Int] = None`"),
                );
                // One unfixed variable is the cause of every later use that shares it: the first is
                // reported, and the body's other uses are not repeated.
                break;
            }
        }
    }
}

/// A use of a member of the caller's recursive group at type arguments: each argument must be one
/// of the caller's own parameters, or a type with no parameter in it. Any other argument would
/// build a larger instance of the group at every use, without end.
fn polymorphic_recursion(st: &mut State, program: &Program) {
    let uses = std::mem::take(&mut st.group_uses);
    let mut memo = crate::Memo::new();
    let mut scratch = iona_core::Types::new();
    for group_use in uses {
        for &arg in &group_use.args {
            let frozen = st.vars.freeze(arg, &mut scratch, &mut memo);
            let Frozen::Ty(ty) = frozen else {
                continue;
            };
            let ok = match scratch.get(ty) {
                Ty::Param { index, .. } => index < group_use.caller_arity,
                _ => !iona_core::capability::has_param(&scratch, ty),
            };
            if !ok {
                let name = program.defs[group_use.callee.index()].name.clone();
                let shown = scratch.show(ty, &program.defs, &program.symbols);
                st.diags.push(
                    Diagnostic::new(
                        Code::PolymorphicRecursion,
                        format!("`{name}` is used at `{shown}`, which is not one of its own parameters"),
                    )
                    .with_primary(group_use.span, format!("this use of `{name}` builds `{shown}`"))
                    .with_help("a recursive group uses its functions at their own type parameters, passed on unchanged"),
                );
                break;
            }
        }
    }
}

/// The type arguments of a use that no bound constrains. A parameter with a bound is not defaulted:
/// the bound\x27s evidence is what fixes it, so a use whose argument is still unknown asks for an
/// annotation.
fn unbounded_args(program: &Program, callee: DefId, args: &[crate::Var]) -> Vec<crate::Var> {
    let bounds = &program.defs[callee.index()].bounds;
    args.iter()
        .enumerate()
        .filter(|(index, _)| !bounds.iter().any(|bound| bound.param as usize == *index))
        .map(|(_, &arg)| arg)
        .collect()
}
