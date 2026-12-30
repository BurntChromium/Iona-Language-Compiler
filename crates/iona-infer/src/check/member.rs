//! Field reads: resolved once the type of the value they read from is known.

use super::call;
use super::*;
use crate::vars::PROJ_WAIT;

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
            } else if index & PROJ_WAIT != 0 {
                super::projection::wake(st, program, (index & !PROJ_WAIT) as usize);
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
            Some(Term::Proj { .. }) => {
                let span = st.members[index].span;
                st.diags.push(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        "an associated type of a parameter has no fields",
                    )
                    .with_primary(span, "this field is read here"),
                );
                fail_member(st, index);
                return;
            }
            Some(Term::Int) => {
                let symbol = st.members[index].symbol as usize;
                let name_id = iona_core::SymbolId::new(symbol);
                if let Some(head) = program.int_head
                    && let Some(method) = call::method_named(program, head, name_id)
                    && let Some(call) = st.members[index].call
                    && !st.sigs[method.index()]
                        .as_ref()
                        .is_some_and(|sig| sig.params.len() > 1)
                {
                    finish_member(st, index, None);
                    call::member_call(st, program, call as usize, head, Vec::new());
                    return;
                }
                let span = st.members[index].span;
                st.diags.push(
                    Diagnostic::new(Code::TypeMismatch, "`Int` has no fields")
                        .with_primary(span, "this field is read here"),
                );
                fail_member(st, index);
                return;
            }
            Some(Term::Union(union)) => {
                let span = st.members[index].span;
                let type_name = call::union_name(program, union);
                st.diags.push(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        format!("`{type_name}` is an error union, which has no fields"),
                    )
                    .with_primary(span, "this field is read here")
                    .with_help(
                        "read a field of one of the member types, after a `match` on the union",
                    ),
                );
                fail_member(st, index);
                return;
            }
            Some(Term::Param { index: param, name }) => {
                if let Some(call) = st.members[index].call
                    && let caller = st.calls[call as usize].caller
                    && call::bound_declares(
                        program,
                        caller,
                        param,
                        iona_core::SymbolId::new(st.members[index].symbol as usize),
                    )
                {
                    finish_member(st, index, None);
                    call::member_param(
                        st,
                        program,
                        call as usize,
                        param,
                        iona_core::SymbolId::new(st.members[index].symbol as usize),
                    );
                    return;
                }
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
            Some(Term::Fn(_)) => {
                fail_member(st, index);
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
    let symbol = st.members[index].symbol as usize;
    let field = iona_core::SymbolId::new(symbol);
    let name = program.symbols[symbol].clone();
    // A method with no parameter besides self is read as a call of it, as `value.name`. It is
    // decided before the fields, which a type with more than one constructor does not have.
    if let Some(method) = call::method_named(program, data, iona_core::SymbolId::new(symbol))
        && let Some(call) = st.members[index].call
        && !st.sigs[method.index()]
            .as_ref()
            .is_some_and(|sig| sig.params.len() > 1)
        && !has_field(program, ctors, field)
    {
        finish_member(st, index, None);
        call::member_call(st, program, call as usize, data, args);
        return;
    }
    let [only] = ctors.as_slice() else {
        let (message, help) = if ctors.is_empty() {
            (
                format!("`{type_name}` has no constructors, so it has no fields to read"),
                "a value of this type cannot be made, so there is nothing to read",
            )
        } else {
            (
                format!(
                    "`{type_name}` has more than one constructor, so its fields cannot be read directly"
                ),
                "match on the value to reach the fields of one constructor",
            )
        };
        st.diags.push(
            Diagnostic::new(Code::TypeMismatch, message)
                .with_primary(span, "this field is read here")
                .with_help(help),
        );
        fail_member(st, index);
        return;
    };
    let call = st.members[index].call;
    let DefKind::Ctor {
        field_index,
        fields,
        ..
    } = &program.defs[only.index()].kind
    else {
        fail_member(st, index);
        return;
    };
    match field_index.get(&field) {
        Some(&field) => {
            // A field of a type `opaque` in another module is hidden: it is read by no one else.
            if let Some(hidden) = fields[field as usize].hidden.as_ref()
                && hidden.module != st.module
            {
                st.diags.push(
                    Diagnostic::new(
                        Code::PrivateAccess,
                        format!(
                            "`{name}` is hidden by `opaque` in module `{}`",
                            hidden.module_name
                        ),
                    )
                    .with_primary(span, "not visible from this module")
                    .with_secondary(fields[field as usize].span, "private, declared here"),
                );
                fail_member(st, index);
                return;
            }
            if let Some(call) = call {
                call::dormant(st, call as usize);
            }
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
            let name_id = iona_core::SymbolId::new(symbol);
            let method = call::method_named(program, data, name_id);
            let diagnostic = match (method, call::trait_declaring(program, name_id)) {
                // Two traits the type implements declare the name: a read of it cannot say which.
                _ if call::trait_method_of_type(program, data, name_id).is_err() => {
                    Diagnostic::new(
                        Code::AmbiguousMethod,
                        format!("`{type_name}` implements two traits that declare `{name}`"),
                    )
                    .with_primary(span, "this method is read here")
                }
                // A method of a trait the type does not implement: the trait is what is missing.
                (None, Some(trait_def)) => {
                    let trait_name = program.defs[trait_def.index()].name.clone();
                    Diagnostic::new(
                        Code::TraitNotImplemented,
                        format!("`{type_name}` does not implement `{trait_name}`, which declares `{name}`"),
                    )
                    .with_primary(span, "this method is called here")
                    .with_help(format!(
                        "write `impl {trait_name} for {type_name}` with a method `{name}`"
                    ))
                }
                (None, None) => Diagnostic::new(
                    Code::UnknownName,
                    format!("`{type_name}` has no field or method named `{name}`"),
                )
                .with_primary(span, "this field is read here"),
                (Some(_), _) => {
                    Diagnostic::new(
                        Code::UnknownName,
                        format!("`{type_name}` has no field named `{name}`"),
                    )
                    .with_primary(span, "this field is read here")
                    .with_help(format!(
                        "`{name}` is a method that takes arguments: call it with them, as `value.{name} a`"
                    ))
                }
            };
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
    if let Some(call) = st.members[index].call {
        call::dormant(st, call as usize);
    }
    let error = st.vars.with_term(Term::Err);
    let result = st.members[index].result;
    st.vars.unify(result, error, false);
    finish_member(st, index, None);
}

/// Whether a type with the constructors has a field of the name, in its one constructor.
fn has_field(program: &Program, ctors: &[DefId], field: SymbolId) -> bool {
    let [only] = ctors else {
        return false;
    };
    match &program.defs[only.index()].kind {
        DefKind::Ctor { field_index, .. } => field_index.contains_key(&field),
        _ => false,
    }
}
