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
use iona_core::{
    Body, DefId, DefKind, Kind, Lang, PIPED_SEQ, Primitive, Program, RefMode, UseMode,
};

use crate::vars::{Term, Var};
use crate::{BodyVars, Member, State, decl};

/// The type a node's context expects, as far as it is known.
#[derive(Clone, Copy)]
enum Expected {
    /// Nothing is known yet: the type is a variable that is still unbound.
    Unknown,
    /// The context has an error, which is already reported.
    Error,
    Data(DefId),
    Int,
}

/// Checks the body of a function, which is `def`, and records its variables under `slot`.
pub(crate) fn body(st: &mut State, program: &Program, body: &mut Body, def: DefId, slot: u32) {
    let Some(sig) = st.sigs[def.index()].clone() else {
        return;
    };
    let n = body.len();
    let mut tv: Vec<Var> = (0..n).map(|_| st.vars.new_var()).collect();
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
                let callee = DefId::new(body.payload[i] as usize);
                let params = st.sigs[callee.index()].as_ref().map(|s| s.params.clone());
                let kids = body.children(i);
                if let Some(params) = params {
                    for (&kid, &param) in kids.iter().zip(&params) {
                        exp[kid] = Some(param);
                    }
                }
            }
            Kind::CtorChoice => {
                resolve_choice(st, program, body, i, exp[i]);
                if body.kind[i] == Kind::Construct {
                    let ctor = DefId::new(body.payload[i] as usize);
                    let params = st.sigs[ctor.index()].as_ref().map(|s| s.params.clone());
                    let kids = body.children(i);
                    if let Some(params) = params {
                        for (&kid, &param) in kids.iter().zip(&params) {
                            exp[kid] = Some(param);
                        }
                    }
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
                check_pattern(st, program, body, &tv, &mut locals, i, expect);
            }
        } else {
            forward(st, program, body, slot, &mut tv, &mut locals, exp[i], i);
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
    st.bodies[slot as usize] = Some(BodyVars { nodes: tv });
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
            let help = operator_help(program, callee);
            let secondary_label = if body.kind[i] == Kind::Call {
                "the parameter is declared here"
            } else {
                "the field is declared here"
            };
            for (k, &kid) in kids.iter().enumerate() {
                if let (Some(&param), Some(&at)) =
                    (callee_sig.params.get(k), callee_sig.param_spans.get(k))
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
            st.vars.unify(tv[i], callee_sig.ret, false);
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

/// The unit type, as a variable.
fn unit_var(st: &mut State, program: &Program) -> Var {
    match program.lang.get(Lang::Unit) {
        Some(unit) => st.vars.with_term(Term::Data(unit)),
        None => st.vars.with_term(Term::Err),
    }
}

/// The type a context expects, through any references, as far as it is known.
fn expected_of(st: &mut State, expected: Option<Var>) -> Expected {
    let Some(mut cur) = expected else {
        return Expected::Unknown;
    };
    loop {
        match st.vars.term(cur) {
            None => return Expected::Unknown,
            Some(Term::Ref(_, inner)) => cur = inner,
            Some(Term::Data(def)) => return Expected::Data(def),
            Some(Term::Int) => return Expected::Int,
            Some(Term::Err) => return Expected::Error,
        }
    }
}

/// The constructor of a candidate set that belongs to a data type. The candidates are few, so
/// the scan costs what the name's number of candidates requires.
fn pick(program: &Program, candidates: &[DefId], data: DefId) -> Option<DefId> {
    candidates.iter().copied().find(|&ctor| {
        matches!(
            program.defs[ctor.index()].kind,
            DefKind::Ctor { data: owner, .. } if owner == data
        )
    })
}

/// Resolves a constructor name that several types share, by the type the context expects. A
/// resolved node becomes a construction over its fields, and its arity is checked here, since
/// desugaring could not know the constructor.
fn resolve_choice(
    st: &mut State,
    program: &Program,
    body: &mut Body,
    i: usize,
    expected: Option<Var>,
) {
    let candidates: Vec<DefId> = body
        .list(body.payload[i])
        .iter()
        .map(|&d| DefId::new(d as usize))
        .collect();
    let span = body.origin[i];
    let name = program.defs[candidates[0].index()].name.clone();
    let expected = expected_of(st, expected);
    let chosen = match expected {
        Expected::Error => return,
        Expected::Data(data) => match pick(program, &candidates, data) {
            Some(ctor) => ctor,
            None => {
                let shown = program.defs[data.index()].name.clone();
                st.diags.push(
                    ambiguous(
                        program,
                        &candidates,
                        &name,
                        span,
                        Code::AmbiguousConstructor,
                    )
                    .with_primary(span, format!("`{name}` is read as a constructor here"))
                    .with_help(format!("none of the candidates belongs to `{shown}`")),
                );
                return;
            }
        },
        Expected::Int => {
            st.diags.push(
                ambiguous(
                    program,
                    &candidates,
                    &name,
                    span,
                    Code::AmbiguousConstructor,
                )
                .with_primary(span, format!("`{name}` is read as a constructor here"))
                .with_help("none of the candidates belongs to `Int`"),
            );
            return;
        }
        Expected::Unknown => {
            st.diags.push(
                ambiguous(
                    program,
                    &candidates,
                    &name,
                    span,
                    Code::AmbiguousConstructor,
                )
                .with_primary(span, format!("`{name}` is read as a constructor here"))
                .with_help("no type is expected here, so the constructor cannot be chosen"),
            );
            return;
        }
    };
    body.kind[i] = Kind::Construct;
    body.payload[i] = chosen.raw();
    let fields = match &program.defs[chosen.index()].kind {
        DefKind::Ctor { fields, .. } => fields.len(),
        _ => 0,
    };
    let given = body.children(i).len();
    if fields != given {
        st.diags.push(iona_core::call::arity_mismatch(
            iona_core::call::Listed::Constructor,
            &name,
            fields,
            given,
            span,
            program.defs[chosen.index()].span,
        ));
    }
}

/// The diagnostic for a shared name, which lists the candidates as `Type.Ctor`: writing one of
/// those names the constructor, whatever the expected type.
fn ambiguous(
    program: &Program,
    candidates: &[DefId],
    name: &str,
    span: Span,
    code: Code,
) -> Diagnostic {
    let listed: Vec<String> = candidates
        .iter()
        .map(|&ctor| match &program.defs[ctor.index()].kind {
            DefKind::Ctor { data, .. } => {
                format!("`{}.{name}`", program.defs[data.index()].name)
            }
            _ => format!("`{name}`"),
        })
        .collect();
    Diagnostic::new(
        code,
        format!("the constructor name `{name}` is shared by several types"),
    )
    .with_primary(span, format!("`{name}` is read as a constructor here"))
    .with_help(format!(
        "write `Type.{name}` to name one constructor: the candidates are {}",
        listed.join(", ")
    ))
}

/// Checks a pattern from its root, against the type its scrutinee has. Each constructor in it is
/// checked against its type, and its sub-patterns against the fields, read through any reference
/// the scrutinee is.
#[allow(clippy::too_many_arguments)]
fn check_pattern(
    st: &mut State,
    program: &Program,
    body: &mut Body,
    tv: &[Var],
    locals: &mut [Option<Var>],
    root: usize,
    expect: Var,
) {
    // Each entry is a pattern, the type it is checked against, and the span a mismatch of its
    // constructor is reported at: the scrutinee's for a root, which is the written expression that
    // has the type, and the pattern's own for a sub-pattern.
    let root_at = body.origin[root];
    let mut stack: Vec<(usize, Var, Span)> = vec![(root, expect, root_at)];
    while let Some((node, exp, scrutinee_at)) = stack.pop() {
        let at = body.origin[node];
        match body.kind[node] {
            Kind::PVar => {
                if crate::is_known(program, body.ty[node]) {
                    let ann = decl::var_of(program, &mut st.vars, Some(body.ty[node]));
                    expect_type(st, program, exp, ann, at, None, true, None);
                }
                st.vars.unify(tv[node], exp, false);
                locals[body.payload[node] as usize] = Some(exp);
            }
            Kind::PLit => {
                let int = st.vars.with_term(Term::Int);
                // A written match looks through one reference, as a match by reference does.
                let base = if st.vars.exact {
                    deref_one(st, exp)
                } else {
                    strip(st, exp)
                };
                expect_type(st, program, int, base, at, None, false, None);
                st.vars.unify(tv[node], exp, false);
            }
            Kind::PCtor | Kind::PCtorChoice => {
                let was_choice = body.kind[node] == Kind::PCtorChoice;
                let ctor = if !was_choice {
                    Some(DefId::new(body.payload[node] as usize))
                } else {
                    choose_pattern(st, program, body, node, exp)
                };
                let subs = body.children(node);
                let Some(ctor) = ctor else {
                    let error = st.vars.with_term(Term::Err);
                    st.vars.unify(tv[node], error, false);
                    for sub in subs {
                        stack.push((sub, error, body.origin[sub]));
                    }
                    continue;
                };
                let Some(ctor_sig) = st.sigs[ctor.index()].clone() else {
                    continue;
                };
                let data = match &program.defs[ctor.index()].kind {
                    DefKind::Ctor { data, .. } => *data,
                    _ => continue,
                };
                let (field_ref, base) = match st.vars.term(exp) {
                    Some(Term::Ref(mode, inner)) => (Some(mode), inner),
                    _ => (None, exp),
                };
                let pattern_ty = st.vars.with_term(Term::Data(data));
                expect_type(
                    st,
                    program,
                    pattern_ty,
                    base,
                    scrutinee_at,
                    None,
                    false,
                    None,
                );
                st.vars.unify(tv[node], exp, false);
                // Desugaring checks the arity of a constructor it knows; a shared name is only known
                // here, so its arity is checked here.
                let fields = ctor_sig.params.len();
                if was_choice && subs.len() != fields {
                    let name = program.defs[ctor.index()].name.clone();
                    st.diags.push(iona_core::call::arity_mismatch(
                        iona_core::call::Listed::Constructor,
                        &name,
                        fields,
                        subs.len(),
                        at,
                        program.defs[ctor.index()].span,
                    ));
                }
                for (k, sub) in subs.into_iter().enumerate() {
                    let sub_ty = match ctor_sig.params.get(k) {
                        Some(&field) => match field_ref {
                            Some(mode) => st.vars.with_term(Term::Ref(mode, field)),
                            None => field,
                        },
                        None => st.vars.with_term(Term::Err),
                    };
                    stack.push((sub, sub_ty, body.origin[sub]));
                }
            }
            _ => {}
        }
    }
}

/// The type a pattern's shared constructor name denotes, by the scrutinee's type. A resolved
/// pattern becomes a constructor pattern. `None` when it could not be chosen, which is reported.
fn choose_pattern(
    st: &mut State,
    program: &Program,
    body: &mut Body,
    node: usize,
    exp: Var,
) -> Option<DefId> {
    let candidates: Vec<DefId> = body
        .list(body.payload[node])
        .iter()
        .map(|&d| DefId::new(d as usize))
        .collect();
    let span = body.origin[node];
    let name = program.defs[candidates[0].index()].name.clone();
    let chosen = match expected_of(st, Some(exp)) {
        Expected::Data(data) => match pick(program, &candidates, data) {
            Some(ctor) => Some(ctor),
            None => {
                let shown = program.defs[data.index()].name.clone();
                st.diags.push(
                    ambiguous(
                        program,
                        &candidates,
                        &name,
                        span,
                        Code::AmbiguousConstructor,
                    )
                    .with_primary(span, format!("`{name}` is matched here"))
                    .with_help(format!("none of the candidates belongs to `{shown}`")),
                );
                None
            }
        },
        Expected::Error => None,
        Expected::Int => {
            st.diags.push(
                ambiguous(
                    program,
                    &candidates,
                    &name,
                    span,
                    Code::AmbiguousConstructor,
                )
                .with_primary(span, format!("`{name}` is matched here"))
                .with_help("none of the candidates belongs to `Int`"),
            );
            None
        }
        Expected::Unknown => {
            st.diags.push(
                ambiguous(
                    program,
                    &candidates,
                    &name,
                    span,
                    Code::AmbiguousConstructor,
                )
                .with_primary(span, format!("`{name}` is matched here"))
                .with_help(
                    "the scrutinee's type is not known here, so the constructor cannot be chosen",
                ),
            );
            None
        }
    };
    if let Some(ctor) = chosen {
        body.kind[node] = Kind::PCtor;
        body.payload[node] = ctor.raw();
    }
    chosen
}

/// The type a reference's place has: the type it refers to, or the type itself when it is not a
/// reference.
fn deref_one(st: &mut State, var: Var) -> Var {
    match st.vars.term(var) {
        Some(Term::Ref(_, inner)) => inner,
        _ => var,
    }
}

/// The type a path occurrence produces, from its mode, as variables. The same rule as
/// `iona_core::occurrence_result`: `root` is the root local's declared type, `place` the place the
/// occurrence names, and `has_fields` whether the path has fields.
fn occurrence(st: &mut State, mode: UseMode, root: Var, place: Var, has_fields: bool) -> Var {
    let root_is_ref = matches!(st.vars.term(root), Some(Term::Ref(..)));
    match (root_is_ref, mode) {
        (true, UseMode::Move) if !has_fields => root,
        (_, UseMode::Move | UseMode::Copy) => place,
        (_, UseMode::View) => st.vars.with_term(Term::Ref(RefMode::View, place)),
        (_, UseMode::Edit) => st.vars.with_term(Term::Ref(RefMode::Edit, place)),
    }
}

/// The type behind any references. A reference chain is followed by a loop.
fn strip(st: &mut State, var: Var) -> Var {
    let mut cur = var;
    while let Some(Term::Ref(_, inner)) = st.vars.term(cur) {
        cur = inner;
    }
    cur
}

/// The check of a piped value before a callee with no parameters. The value must be `()`, which
/// is passed on as no argument. Any other value is a pipe into a function that takes none, so the
/// error says that the function takes no parameters and a pipe would pass it one.
fn pipe_into_no_parameters(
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

/// Unifies an actual type with an expected one, reporting a mismatch at the actual's node. A loose
/// comparison looks through references on either side, since Own checks the mode.
#[allow(clippy::too_many_arguments)]
fn expect_type(
    st: &mut State,
    program: &Program,
    actual: Var,
    expected: Var,
    at: Span,
    secondary: Option<(Span, &str)>,
    loose: bool,
    help: Option<String>,
) {
    if st.vars.unify(actual, expected, loose) {
        return;
    }
    let want = crate::show(&mut st.vars, program, expected);
    let got = crate::show(&mut st.vars, program, actual);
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
fn operator_help(program: &Program, callee: DefId) -> Option<String> {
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

/// A construct the compiler does not implement yet, reported at the node.
fn not_supported(st: &mut State, span: Span, what: &str, item: &str) {
    st.diags.push(
        Diagnostic::new(
            Code::NotSupportedYet,
            format!("{what} is not supported yet (roadmap item {item})"),
        )
        .with_primary(span, "not supported yet")
        .with_help(format!("it arrives with roadmap item {item}")),
    );
}

/// Retries the woken field reads until none is woken.
fn drain(st: &mut State, program: &Program) {
    loop {
        let woken = st.vars.take_ready();
        if woken.is_empty() {
            return;
        }
        for index in woken {
            try_member(st, program, index as usize);
        }
    }
}

/// Resolves a field read once its base type is known. A reference is read through. A base that is
/// still unknown waits on its variable.
fn try_member(st: &mut State, program: &Program, index: usize) {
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
            Some(Term::Data(data)) => {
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
                            Some(var) => var,
                            None => st.vars.with_term(Term::Err),
                        };
                        let result = st.members[index].result;
                        st.vars.unify(result, field_ty, false);
                        finish_member(st, index, Some(field));
                    }
                    None => {
                        st.diags.push(
                            Diagnostic::new(
                                Code::UnknownName,
                                format!("`{type_name}` has no field named `{name}`"),
                            )
                            .with_primary(span, "this field is read here"),
                        );
                        fail_member(st, index);
                    }
                }
                return;
            }
        }
    }
}

fn finish_member(st: &mut State, index: usize, field: Option<u32>) {
    let member = &mut st.members[index];
    member.field = field;
    member.done = true;
}

/// A field read that is an error: its result has the error type, so that it reports nothing more.
fn fail_member(st: &mut State, index: usize) {
    let error = st.vars.with_term(Term::Err);
    let result = st.members[index].result;
    st.vars.unify(result, error, false);
    finish_member(st, index, None);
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
