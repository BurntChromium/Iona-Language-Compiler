//! The end of the program: the types that are still unknown are reported.

use super::*;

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
