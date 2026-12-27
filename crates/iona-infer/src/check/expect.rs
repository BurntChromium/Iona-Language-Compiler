//! Comparing an actual type with an expected one, and the diagnostics that come from it.

use super::*;
use iona_core::occurrence_result;

/// The unit type, as a variable.
pub(super) fn unit_var(st: &mut State, program: &Program) -> Var {
    match program.lang.get(Lang::Unit) {
        Some(unit) => st.vars.with_term(Term::Data(unit)),
        None => st.vars.with_term(Term::Err),
    }
}

/// The type a reference's place has: the type it refers to, or the type itself when it is not a
/// reference.
pub(super) fn deref_one(st: &mut State, var: Var) -> Var {
    match st.vars.term(var) {
        Some(Term::Ref(_, inner)) => inner,
        _ => var,
    }
}

/// The type a path occurrence produces, from its mode, as variables: the shared rule of
/// `iona_core::occurrence_result`, with the references made as variables. `root` is the root local's
/// declared type, `place` the place the occurrence names, and `has_fields` whether the path has fields.
pub(super) fn occurrence(
    st: &mut State,
    mode: UseMode,
    root: Var,
    place: Var,
    has_fields: bool,
) -> Var {
    let root_is_ref = matches!(st.vars.term(root), Some(Term::Ref(..)));
    occurrence_result(
        root,
        root_is_ref,
        mode,
        place,
        has_fields,
        |reference, inner| st.vars.with_term(Term::Ref(reference, inner)),
    )
}

/// The type behind any references. A reference chain is followed by a loop.
pub(super) fn strip(st: &mut State, var: Var) -> Var {
    let mut cur = var;
    while let Some(Term::Ref(_, inner)) = st.vars.term(cur) {
        cur = inner;
    }
    cur
}

/// The check of a piped value before a callee with no parameters. The value must be `()`, which
/// is passed on as no argument. Any other value is a pipe into a function that takes none, so the
/// error says that the function takes no parameters and a pipe would pass it one.
pub(super) fn pipe_into_no_parameters(
    st: &mut State,
    program: &Program,
    body: &Body,
    seq: usize,
    value: Var,
    unit: Var,
) {
    if st.vars.unify(value, unit, false) {
        return;
    }
    let callee_node = body.children(seq)[1];
    let name = match body.kind[callee_node] {
        Kind::Call | Kind::Construct => program.defs[body.payload[callee_node] as usize]
            .name
            .clone(),
        _ => "the function".to_string(),
    };
    let got = crate::show(&mut st.vars, program, value);
    st.diags.push(
        Diagnostic::new(
            Code::WrongArgumentCount,
            format!("`{name}` takes no parameters"),
        )
        .with_primary(
            body.origin[body.children(seq)[0]],
            format!("this value of type `{got}` is piped into it"),
        )
        .with_help(format!(
            "a pipe passes its value to the function as an argument, and `{name}` has none; call `{name}` on its own, and pipe only `()` into it"
        )),
    );
}

/// The union a constructor is widened to, when the constructor is written where a union is expected
/// (through references, as a `view` parameter's expectation is) and is one of the union's members.
/// The constructor's node takes the union as its type, and it is recorded as widened.
pub(super) fn widened_ctor(
    st: &mut State,
    program: &Program,
    expect: Option<Var>,
    ctor: DefId,
) -> Option<Var> {
    let union = strip(st, expect?);
    let Some(Term::Union(index)) = st.vars.term(union) else {
        return None;
    };
    let DefKind::Ctor { data, .. } = program.defs[ctor.index()].kind else {
        return None;
    };
    program
        .types
        .union_members(index)
        .binary_search(&data)
        .is_ok()
        .then_some(union)
}

/// Whether a value of type `actual` is widened to `expected`, an error union. The error of a `?`
/// (`at_exit`) is widened: a member's value, or a union's value to a union that has all its members.
/// Such a value is not unified with the union. Its node records the widening, which lowering
/// performs, and the node keeps its own type. A constructor written in a union position is widened
/// by [`widened_ctor`] instead.
pub(super) fn widens_to(
    st: &mut State,
    program: &Program,
    actual: Var,
    expected: Var,
    at_exit: bool,
) -> bool {
    let Some(Term::Union(index)) = st.vars.term(expected) else {
        return false;
    };
    let members = program.types.union_members(index);
    match st.vars.term(actual) {
        Some(Term::Data(member)) => at_exit && members.binary_search(&member).is_ok(),
        Some(Term::Union(from)) => {
            at_exit
                && from != index
                && program
                    .types
                    .union_members(from)
                    .iter()
                    .all(|m| members.binary_search(m).is_ok())
        }
        _ => false,
    }
}

/// Unifies an actual type with an expected one, reporting a mismatch at the actual's node. A loose
/// comparison looks through references on either side, since Own checks the mode.
#[allow(clippy::too_many_arguments)]
pub(super) fn expect_type(
    st: &mut State,
    program: &Program,
    actual: Var,
    expected: Var,
    at: Span,
    secondary: Option<(Span, &str)>,
    loose: bool,
    help: Option<String>,
) {
    let Some((want, got)) = st.vars.unify_reporting(actual, expected, loose, program) else {
        return;
    };
    report_mismatch(st, &want, &got, at, secondary, help);
}

/// Checks a value against its expected type. A value whose expected type is not known yet (a generic
/// parameter's, or the result of a match whose type is still open) takes the type the reference it
/// may be refers to, not the reference: the value is read as a value, which Own copies or moves from
/// the place. Any other expected type is checked loosely, as a value that meets a place.
pub(super) fn expect_value(
    st: &mut State,
    program: &Program,
    actual: Var,
    expected: Var,
    at: Span,
    secondary: Option<(Span, &str)>,
    help: Option<String>,
) {
    let actual = if st.vars.term(expected).is_none() {
        deref_one(st, actual)
    } else {
        actual
    };
    expect_type(st, program, actual, expected, at, secondary, true, help);
}

/// Reports that an actual type does not match an expected one, at the actual's node, given both
/// rendered as they were before the unification that failed.
pub(super) fn report_mismatch(
    st: &mut State,
    want: &str,
    got: &str,
    at: Span,
    secondary: Option<(Span, &str)>,
    help: Option<String>,
) {
    let mut diagnostic = Diagnostic::new(
        Code::TypeMismatch,
        format!("expected `{want}`, found `{got}`"),
    )
    .with_primary(at, format!("this has type `{got}`"));
    // A declaration in another file, such as the prelude's, is not shown by its span here.
    if let Some((span, label)) = secondary
        && span.file == at.file
    {
        diagnostic = diagnostic.with_secondary(span, label);
    }
    if let Some(help) = help {
        diagnostic = diagnostic.with_help(help);
    }
    st.diags.push(diagnostic);
}

/// The help for a mismatch in an intrinsic's operand: the operators work on `Int` only, and the
/// operator traits that would extend them are a later item.
pub(super) fn operator_help(program: &Program, callee: DefId) -> Option<String> {
    let DefKind::Intrinsic {
        prim: Some(prim), ..
    } = &program.defs[callee.index()].kind
    else {
        return None;
    };
    let op = match prim {
        Primitive::Eq => "==",
        Primitive::Lt => "<",
        Primitive::Le => "<=",
        Primitive::Add => "+",
        Primitive::Sub => "-",
        Primitive::Mul => "*",
        Primitive::Div => "/",
        Primitive::Rem => "%",
        Primitive::Neg => "-",
        _ => return None,
    };
    Some(format!(
        "`{op}` is defined on `Int` only here: other types need the operator traits (roadmap item 15)"
    ))
}
