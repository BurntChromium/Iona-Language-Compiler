//! Projections: `of.Name` is the associated type `Name` of the type `of`. It is resolved once the head
//! of `of` is known. A data type's head takes the type its implementation gives, with the
//! implementation's parameters replaced by the arguments of `of`. A parameter's head is rigid: the
//! projection then stands for itself and is equal only to itself.

use iona_base::{Code, Diagnostic, Span};
use iona_core::{DefKind, Program};

use super::*;
use crate::vars::{PROJ_WAIT, Projection};

/// How deep projections may nest. An implementation whose associated type names itself is cut off here.
const MAX_DEPTH: u32 = 64;

/// Resolves a woken projection, or waits again on the variable it still needs.
pub(super) fn wake(st: &mut State, program: &Program, index: usize) {
    let Projection {
        result,
        trait_def,
        slot,
        name,
        of,
        span,
        done,
        depth,
    } = st.vars.projs[index];
    if done {
        return;
    }
    let mut cur = of;
    let (head, args) = loop {
        match st.vars.term(cur) {
            None => {
                st.vars.wait(cur, PROJ_WAIT | index as u32);
                return;
            }
            Some(Term::Ref(_, inner)) => cur = inner,
            Some(Term::Err) => return finish(st, index),
            Some(Term::Param { .. } | Term::Proj { .. }) => return rigid(st, index, of),
            Some(Term::Int) => match program.int_head {
                Some(head) => break (head, Vec::new()),
                None => return finish(st, index),
            },
            Some(Term::Data(data)) => break (data, Vec::new()),
            Some(Term::Union(_)) => {
                report_missing(st, program, index);
                return finish(st, index);
            }
            Some(Term::Apply(..)) => {
                let Some((head_var, args)) = st.vars.spine(cur) else {
                    return finish(st, index);
                };
                match st.vars.term(head_var) {
                    None => {
                        st.vars.wait(head_var, PROJ_WAIT | index as u32);
                        return;
                    }
                    Some(Term::Data(data)) => break (data, args),
                    Some(Term::Param { .. } | Term::Proj { .. }) => return rigid(st, index, of),
                    _ => return finish(st, index),
                }
            }
        }
    };
    if depth >= MAX_DEPTH {
        let text = program.symbols[name.index()].clone();
        st.diags.push(labelled(
            Diagnostic::new(
                Code::UnknownAssocType,
                format!("the associated type `{text}` refers to itself"),
            ),
            span,
            "this projection never ends",
        ));
        return finish(st, index);
    }
    let Some(&implementation) = program.impls.get(&(trait_def, head)) else {
        report_missing(st, program, index);
        return finish(st, index);
    };
    let value = program
        .impl_assoc
        .get(&implementation)
        .and_then(|values| values.get(slot as usize))
        .copied()
        .flatten();
    let (Some(value), DefKind::Impl { head_params, .. }) = (
        value,
        &program.defs[implementation.index()].kind,
    ) else {
        // The implementation's error is reported where it is written.
        return finish(st, index);
    };
    // The implementation's parameters: those of its head take the arguments, and any other is free.
    let params = program.defs[implementation.index()].params.len();
    let mut subst: Vec<Var> = (0..params).map(|_| st.vars.new_var()).collect();
    for (&param, &arg) in head_params.iter().zip(&args) {
        subst[param as usize] = arg;
    }
    let outer = st.vars.proj_depth;
    st.vars.proj_depth = depth + 1;
    let declared = crate::decl::var_of(program, &mut st.vars, Some(value));
    let ty = st.vars.instantiate(declared, &subst);
    st.vars.proj_depth = outer;
    if !st.vars.unify(result, ty, false) {
        let text = program.symbols[name.index()].clone();
        st.diags.push(labelled(
            Diagnostic::new(
                Code::TypeMismatch,
                format!("the associated type `{text}` does not have the type this use needs"),
            ),
            span,
            "this projection",
        ));
    }
    finish(st, index);
}

/// A projection of a parameter: its value is the rigid projection itself.
fn rigid(st: &mut State, index: usize, of: Var) {
    let Projection {
        result,
        trait_def,
        slot,
        name,
        span,
        ..
    } = st.vars.projs[index];
    let term = st.vars.with_term(Term::Proj {
        trait_def,
        slot,
        name,
        of,
        span,
    });
    if !st.vars.unify(result, term, false) {
        st.diags.push(labelled(
            Diagnostic::new(
                Code::TypeMismatch,
                "this projection of a type parameter is not the type it is used as",
            ),
            span,
            "this projection",
        ));
    }
    finish(st, index);
}

/// Ends a projection: its value is `Err` when it has none, which reports nothing more.
fn finish(st: &mut State, index: usize) {
    let result = st.vars.projs[index].result;
    if st.vars.term(result).is_none() {
        let error = st.vars.with_term(Term::Err);
        st.vars.unify(result, error, false);
    }
    st.vars.projs[index].done = true;
}

/// Reports a projection of a type that has no implementation of the trait it names.
fn report_missing(st: &mut State, program: &Program, index: usize) {
    let Projection {
        trait_def,
        name,
        of,
        span,
        ..
    } = st.vars.projs[index];
    let shown = st.vars.show(of, program);
    let trait_name = program.defs[trait_def.index()].name.clone();
    let text = program.symbols[name.index()].clone();
    st.diags.push(labelled(
        Diagnostic::new(
            Code::UnknownAssocType,
            format!("`{shown}` has no implementation of `{trait_name}`, so it has no `{text}`"),
        ),
        span,
        "this projection",
    ));
}

/// A diagnostic with its primary label, when the projection's place is known.
fn labelled(diagnostic: Diagnostic, span: Option<Span>, text: &str) -> Diagnostic {
    match span {
        Some(span) => diagnostic.with_primary(span, text),
        None => diagnostic,
    }
}
