//! Patterns: each pattern is checked from its root against the type its scrutinee has.

use super::*;
use crate::Instance;

/// Checks a pattern from its root, against the type its scrutinee has. Each constructor in it is
/// checked against its type, and its sub-patterns against the fields, read through any reference
/// the scrutinee is. A constructor of a generic type is instantiated: its type arguments are fresh
/// variables, which the scrutinee's type fixes.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_pattern(
    st: &mut State,
    program: &Program,
    body: &mut Body,
    tv: &[Var],
    locals: &mut [Option<Var>],
    root: usize,
    expect: Var,
    insts: &mut Vec<Instance>,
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
                let arity = program.defs[data.index()].arity();
                let args: Vec<Var> = (0..arity).map(|_| st.vars.new_var()).collect();
                let mut pattern_ty = st.vars.with_term(Term::Data(data));
                for &arg in &args {
                    pattern_ty = st.vars.with_term(Term::Apply(pattern_ty, arg));
                }
                if arity > 0 {
                    insts.push(Instance {
                        node: node as u32,
                        args: args.clone(),
                        callee: ctor,
                        span: at,
                    });
                }
                // A member's constructor matches an error union that has the member: the pattern's
                // value is the member, which the union's match reads as one of its members.
                let in_union = matches!(
                    st.vars.term(base),
                    Some(Term::Union(index))
                        if program.types.union_members(index).binary_search(&data).is_ok()
                );
                // The scrutinee's mismatch is reported once: a later arm of the same scrutinee
                // unifies as the first did, and is silent.
                let mismatch = if in_union {
                    None
                } else {
                    st.vars.unify_reporting(pattern_ty, base, false, program)
                };
                if let Some((want, got)) = mismatch
                    && st.reported_scrutinees.insert(scrutinee_at)
                {
                    // `?` matches on `Result`'s constructors, so a mismatch here is a `?` on another
                    // type, which is not supported yet.
                    let help = (program.lang.get(Lang::Result) == Some(data)).then(|| {
                        "`?` takes a `Result`; `?` on an `Option` is not supported yet".to_string()
                    });
                    report_mismatch(st, &want, &got, scrutinee_at, None, help);
                }
                // The pattern has the type it matches, which for a member's constructor is the union.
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
                        Some(&field) => {
                            let field = st.vars.instantiate(field, &args);
                            match field_ref {
                                Some(mode) => st.vars.with_term(Term::Ref(mode, field)),
                                None => field,
                            }
                        }
                        None => st.vars.with_term(Term::Err),
                    };
                    stack.push((sub, sub_ty, body.origin[sub]));
                }
            }
            _ => {}
        }
    }
}
