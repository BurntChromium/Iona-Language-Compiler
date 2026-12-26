//! Declared types as variables, and the write-back of inferred types into the core.
//!
//! A written type enters the table once, as a term per constructor, so the signature of each
//! definition is a set of variables. A result that is not written is a fresh variable, which the
//! body binds; the write-back then records what it bound.

use iona_base::Span;
use iona_core::{Named, Program, RefMode, Ty, TypeId};

use crate::vars::{Term, Var, Vars};
use crate::{BodyVars, Sig, State};

/// The signature of each definition, by index.
pub(crate) fn signatures(program: &Program, vars: &mut Vars) -> Vec<Option<Sig>> {
    let mut sigs = Vec::with_capacity(program.defs.len());
    for def in &program.defs {
        let sig = match &def.kind {
            iona_core::DefKind::Fn {
                params,
                ret,
                ret_span,
                ..
            }
            | iona_core::DefKind::Intrinsic {
                params,
                ret,
                ret_span,
                ..
            } => {
                let (params, param_spans) = named(program, vars, params);
                let ret = match ret {
                    Some(ty) => var_of(program, vars, Some(*ty)),
                    None => vars.new_var(),
                };
                Some(Sig {
                    params,
                    param_spans,
                    ret,
                    ret_span: *ret_span,
                })
            }
            iona_core::DefKind::Ctor { data, fields, .. } => {
                let (params, param_spans) = named(program, vars, fields);
                let ret = vars.with_term(Term::Data(*data));
                Some(Sig {
                    params,
                    param_spans,
                    ret,
                    ret_span: def.span,
                })
            }
            iona_core::DefKind::Data { .. } => None,
        };
        sigs.push(sig);
    }
    sigs
}

/// The variables of a list of named slots, with the span of each one's declared type.
fn named(program: &Program, vars: &mut Vars, slots: &[Named]) -> (Vec<Var>, Vec<Span>) {
    let mut out = Vec::with_capacity(slots.len());
    let mut spans = Vec::with_capacity(slots.len());
    for slot in slots {
        out.push(var_of(program, vars, slot.ty));
        spans.push(slot.span);
    }
    (out, spans)
}

/// The variable of a written type. A missing type is an error, which unifies with everything. A
/// reference chain is built from the inside out, by a loop.
pub(crate) fn var_of(program: &Program, vars: &mut Vars, ty: Option<TypeId>) -> Var {
    let Some(mut cur) = ty else {
        return vars.with_term(Term::Err);
    };
    let mut modes: Vec<RefMode> = Vec::new();
    let base = loop {
        match program.types.get(cur) {
            Ty::Ref(mode, inner) => {
                modes.push(mode);
                cur = inner;
            }
            Ty::Int => break Term::Int,
            Ty::Data(def) => break Term::Data(def),
            Ty::Unknown => break Term::Err,
        }
    };
    let mut var = vars.with_term(base);
    while let Some(mode) = modes.pop() {
        var = vars.with_term(Term::Ref(mode, var));
    }
    var
}

/// Writes the inferred types into the bodies: the type of each node, each field read's index, and
/// each missing result type. A node whose type is still unknown is recorded as [`Ty::Unknown`],
/// which only a program with errors keeps.
pub(crate) fn write_results(
    st: &mut State,
    program: &mut Program,
    bodies: &mut [(iona_core::DefId, Box<iona_core::Body>)],
) {
    for member in &st.members {
        if let Some(field) = member.field {
            let body = &mut bodies[member.body as usize].1;
            body.kind[member.node as usize] = iona_core::Kind::Field;
            body.payload[member.node as usize] = field;
        }
    }
    let unknown = program.types.intern(Ty::Unknown);
    for (k, (def, body)) in bodies.iter_mut().enumerate() {
        let Some(vars) = st.bodies[k].take() else {
            continue;
        };
        let BodyVars { nodes } = vars;
        for (i, &var) in nodes.iter().enumerate() {
            body.ty[i] = st.vars.freeze(var, &mut program.types).unwrap_or(unknown);
        }
        body.decide_routes();
        let ret_var = st.sigs[def.index()].as_ref().map(|sig| sig.ret);
        if let Some(ret_var) = ret_var
            && let iona_core::DefKind::Fn { ret, .. } = &mut program.defs[def.index()].kind
            && ret.is_none()
        {
            *ret = st.vars.freeze(ret_var, &mut program.types);
        }
    }
}
