//! Constructor names that several types share: resolved by the type the context expects.

use super::*;

/// The type a node's context expects, as far as it is known.
pub(super) enum Expected {
    /// Nothing is known yet: the type is a variable that is still unbound.
    Unknown,
    /// The context has an error, which is already reported.
    Error,
    /// A data type, applied or not: the constructors of the candidates are compared by it.
    Data(DefId),
    /// An error union, by its index: a constructor is chosen among the members' constructors.
    Union(u32),
    /// A type that no constructor belongs to, by its name: `Int`, or a type parameter.
    Other(String),
}

/// The type a context expects, through any references, as far as it is known. An application is
/// expected as its data type.
pub(super) fn expected_of(st: &mut State, program: &Program, expected: Option<Var>) -> Expected {
    let Some(mut cur) = expected else {
        return Expected::Unknown;
    };
    loop {
        match st.vars.term(cur) {
            None => return Expected::Unknown,
            Some(Term::Ref(_, inner)) => cur = inner,
            Some(Term::Data(def)) => return Expected::Data(def),
            Some(Term::Apply(..)) => {
                let Some((head, _)) = st.vars.spine(cur) else {
                    return Expected::Error;
                };
                return match st.vars.term(head) {
                    Some(Term::Data(def)) => Expected::Data(def),
                    _ => Expected::Error,
                };
            }
            Some(Term::Int) => return Expected::Other("Int".to_string()),
            Some(Term::Proj { .. }) => return Expected::Other("this projection".to_string()),
            Some(Term::Union(index)) => return Expected::Union(index),
            Some(Term::Param { name, .. }) => {
                return Expected::Other(crate::symbol_name(program, name).to_string());
            }
            Some(Term::Err) => return Expected::Error,
            Some(Term::Fn(_)) => return Expected::Other("a function value".to_string()),
        }
    }
}

/// The constructor of a candidate set that belongs to a data type. The candidates are few, so
/// the scan costs what the name's number of candidates requires.
pub(super) fn pick(program: &Program, candidates: &[DefId], data: DefId) -> Option<DefId> {
    candidates.iter().copied().find(|&ctor| {
        matches!(
            program.defs[ctor.index()].kind,
            DefKind::Ctor { data: owner, .. } if owner == data
        )
    })
}

/// The constructor of a candidate set that belongs to one member of an error union, when exactly one
/// member has one: two members with a constructor of the name make it ambiguous, and the name must
/// then be written qualified.
pub(super) fn pick_member(program: &Program, candidates: &[DefId], union: u32) -> Option<DefId> {
    let members = program.types.union_members(union);
    let mut inside =
        candidates
            .iter()
            .copied()
            .filter(|&ctor| match program.defs[ctor.index()].kind {
                DefKind::Ctor { data, .. } => members.binary_search(&data).is_ok(),
                _ => false,
            });
    let found = inside.next()?;
    inside.next().is_none().then_some(found)
}

/// Resolves a constructor name that several types share, by the type the context expects. A
/// resolved node becomes a construction over its fields, and its arity is checked here, since
/// desugaring could not know the constructor.
pub(super) fn resolve_choice(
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
    let expected = expected_of(st, program, expected);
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
        Expected::Union(union) => match pick_member(program, &candidates, union) {
            Some(ctor) => ctor,
            None => {
                let shown = call::union_name(program, union);
                st.diags.push(
                    ambiguous(
                        program,
                        &candidates,
                        &name,
                        span,
                        Code::AmbiguousConstructor,
                    )
                    .with_primary(span, format!("`{name}` is read as a constructor here"))
                    .with_help(format!(
                        "`{name}` names a constructor of none of the members of `{shown}`, or of more than one: write it qualified, as `Type.{name}`"
                    )),
                );
                return;
            }
        },
        Expected::Other(shown) => {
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
pub(super) fn ambiguous(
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

/// The type a pattern's shared constructor name denotes, by the scrutinee's type. A resolved
/// pattern becomes a constructor pattern. `None` when it could not be chosen, which is reported.
pub(super) fn choose_pattern(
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
    let chosen = match expected_of(st, program, Some(exp)) {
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
        Expected::Union(union) => match pick_member(program, &candidates, union) {
            Some(ctor) => Some(ctor),
            None => {
                let shown = call::union_name(program, union);
                st.diags.push(
                    ambiguous(
                        program,
                        &candidates,
                        &name,
                        span,
                        Code::AmbiguousConstructor,
                    )
                    .with_primary(span, format!("`{name}` is matched here"))
                    .with_help(format!(
                        "`{name}` names a constructor of none of the members of `{shown}`, or of more than one: write it qualified, as `Type.{name}`"
                    )),
                );
                None
            }
        },
        Expected::Other(shown) => {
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
