//! Field reads: resolved once the type of the value they read from is known.

use super::call;
use super::*;

/// Retries the woken field reads until none is woken.
pub(super) fn drain(st: &mut State, program: &Program) {
    loop {
        let woken = st.vars.take_ready();
        if woken.is_empty() {
            return;
        }
        for index in woken {
            if index & CALL_WAIT != 0 {
                call::wake(st, program, (index & !CALL_WAIT) as usize);
            } else {
                try_member(st, program, index as usize);
            }
        }
    }
}

/// Resolves a field read once its base type is known. A reference is read through. A base that is
/// still unknown waits on its variable. A field of an applied type has its type with the type's
/// arguments substituted.
pub(super) fn try_member(st: &mut State, program: &Program, index: usize) {
    if st.members[index].done {
        return;
    }
    let mut cur = st.members[index].base;
    loop {
        match st.vars.term(cur) {
            None => {
                st.vars.wait(cur, index as u32);
                return;
            }
            Some(Term::Ref(_, inner)) => cur = inner,
            Some(Term::Err) => {
                fail_member(st, index);
                return;
            }
            Some(Term::Int) => {
                let span = st.members[index].span;
                st.diags.push(
                    Diagnostic::new(Code::TypeMismatch, "`Int` has no fields")
                        .with_primary(span, "this field is read here"),
                );
                fail_member(st, index);
                return;
            }
            Some(Term::Param { name, .. }) => {
                let span = st.members[index].span;
                let type_name = crate::symbol_name(program, name).to_string();
                st.diags.push(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        format!("`{type_name}` is a type parameter, which has no fields"),
                    )
                    .with_primary(span, "this field is read here")
                    .with_help("a type parameter has no fields: only the data type it is instantiated at does"),
                );
                fail_member(st, index);
                return;
            }
            Some(Term::Apply(..)) => {
                let Some((head, args)) = st.vars.spine(cur) else {
                    fail_member(st, index);
                    return;
                };
                match st.vars.term(head) {
                    Some(Term::Data(data)) => read_field(st, program, index, data, args),
                    _ => fail_member(st, index),
                }
                return;
            }
            Some(Term::Data(data)) => {
                read_field(st, program, index, data, Vec::new());
                return;
            }
        }
    }
}

/// The field a read names, of a data type applied to `args`: its type is the field's declared type
/// with the arguments substituted for the type's parameters.
fn read_field(st: &mut State, program: &Program, index: usize, data: DefId, args: Vec<Var>) {
    let DefKind::Data { ctors } = &program.defs[data.index()].kind else {
        fail_member(st, index);
        return;
    };
    let span = st.members[index].span;
    let type_name = program.defs[data.index()].name.clone();
    let [only] = ctors.as_slice() else {
        st.diags.push(
            Diagnostic::new(
                Code::TypeMismatch,
                format!(
                    "`{type_name}` has more than one constructor, so its fields cannot be read directly"
                ),
            )
            .with_primary(span, "this field is read here")
            .with_help("match on the value to reach the fields of one constructor"),
        );
        fail_member(st, index);
        return;
    };
    let symbol = st.members[index].symbol as usize;
    let name = program.symbols[symbol].clone();
    let DefKind::Ctor { field_index, .. } = &program.defs[only.index()].kind else {
        fail_member(st, index);
        return;
    };
    match field_index.get(&name) {
        Some(&field) => {
            let field_var = st.sigs[only.index()]
                .as_ref()
                .map(|sig| sig.params[field as usize]);
            let field_ty = match field_var {
                Some(var) => st.vars.instantiate(var, &args),
                None => st.vars.with_term(Term::Err),
            };
            let result = st.members[index].result;
            st.vars.unify(result, field_ty, false);
            finish_member(st, index, Some(field));
        }
        None => {
            let mut diagnostic = Diagnostic::new(
                Code::UnknownName,
                format!("`{type_name}` has no field named `{name}`"),
            )
            .with_primary(span, "this field is read here");
            if program
                .methods
                .contains_key(&(data, iona_core::SymbolId::new(symbol)))
            {
                diagnostic = diagnostic.with_help(format!(
                    "`{name}` is a method: call it with `()`, as `value.{name} ()`"
                ));
            }
            st.diags.push(diagnostic);
            fail_member(st, index);
        }
    }
}

pub(super) fn finish_member(st: &mut State, index: usize, field: Option<u32>) {
    let member = &mut st.members[index];
    member.field = field;
    member.done = true;
}

/// A field read that is an error: its result has the error type, so that it reports nothing more.
pub(super) fn fail_member(st: &mut State, index: usize) {
    let error = st.vars.with_term(Term::Err);
    let result = st.members[index].result;
    st.vars.unify(result, error, false);
    finish_member(st, index, None);
}
