//! Type inference: the desugared core becomes the typed core.
//!
//! [`infer`] takes a program whose nodes have no types, and fills in the `ty` column of every
//! node, the type of every binder and each missing result type. It resolves each field read
//! ([`Kind::Member`]) to a field access by its index, and each constructor name that several sum
//! types share ([`Kind::CtorChoice`], [`Kind::PCtorChoice`]) to the constructor the expected type
//! picks. The result is the same form for both front ends, and nothing else: no node of it has an
//! unknown type, and no later pass sees a selector.
//!
//! A textual program is typed by the same rules, but its types are written in full, so its
//! comparisons are exact: [`Program::form`] sets this once, before any unification. Its occurrences
//! carry the use modes the form writes, and its field reads are resolved here by name.
//!
//! Types are unified over the union-find table in [`vars`]. Declared types enter it as terms, and
//! a private function's result without a written type is a variable that its body binds. Bodies
//! are checked bottom-up over the call graph's strongly connected components, so a callee's result
//! is known before its callers use it; within a body the work is one postorder pass, with the
//! expected types computed by one pass in the other direction, and each pattern is checked from
//! its root once its scrutinee's type is known. Field reads whose base type is not yet known wait
//! on its variable and are retried when it is bound.
//!
//! Infer decides no use mode and no ownership. A reference is typed as a reference, and where a
//! value meets a reference, the comparison looks through the reference on both sides and leaves
//! the mode to Own.

#![forbid(unsafe_code)]

mod check;
mod decl;
mod order;
mod vars;

use iona_base::{Diagnostic, FileId, SourceMap, Span};
use iona_core::{Body, DefId, DefKind, Form, Program, Ty};

pub use vars::Var;
use vars::Vars;

/// The variables of a definition's signature: its parameters, and its result. A constructor's
/// parameters are its fields, and its result is its data type.
#[derive(Clone)]
pub(crate) struct Sig {
    pub params: Vec<Var>,
    /// The span of each parameter's declared type, which a mismatch points at.
    pub param_spans: Vec<Span>,
    pub ret: Var,
    /// The span of the declared result type, or of the name when there is none written.
    pub ret_span: Span,
}

/// A field read whose base type is not known yet. It waits on the base's variable.
pub(crate) struct Member {
    /// The index of the body it is in, among the bodies that are checked.
    pub body: u32,
    pub node: u32,
    pub symbol: u32,
    pub base: Var,
    pub result: Var,
    pub span: Span,
    /// The index of the field, once the base type is known and has the field.
    pub field: Option<u32>,
    pub done: bool,
}

/// The variables of one body: the type of each node.
pub(crate) struct BodyVars {
    pub nodes: Vec<Var>,
}

/// What inference shares across the bodies of a program.
#[derive(Default)]
pub(crate) struct State {
    pub vars: Vars,
    pub diags: Vec<Diagnostic>,
    /// The signature of each definition, by index; `None` for a data type and for a definition
    /// without one.
    pub sigs: Vec<Option<Sig>>,
    pub members: Vec<Member>,
    /// Each checked body's variables, by the body's index in the checking order's table.
    pub bodies: Vec<Option<BodyVars>>,
}

/// Infers the types of a desugared program, in place. Returns the diagnostics, sorted by nothing:
/// the driver sorts them against the source. A program with errors has nodes whose types are
/// [`Ty::Unknown`], which is only ever read to report those errors.
pub fn infer(program: &mut Program) -> Vec<Diagnostic> {
    let mut st = State::default();
    // A textual program's types are written in full, so its comparisons are exact; set once here.
    st.vars.exact = program.form == Form::Textual;
    entry(program, &mut st.diags);
    st.sigs = decl::signatures(program, &mut st.vars);

    // The bodies are taken out of the program, so that they can be written while the program is
    // read, and put back at the end.
    let mut bodies: Vec<(DefId, Box<Body>)> = Vec::new();
    for index in 0..program.defs.len() {
        if let DefKind::Fn { body, .. } = &mut program.defs[index].kind
            && let Some(body) = body.take()
        {
            bodies.push((DefId::new(index), body));
        }
    }
    st.bodies = (0..bodies.len()).map(|_| None).collect();

    let slot_of = slots(program, &bodies);
    for k in order::bottom_up(&bodies, &slot_of) {
        let def = bodies[k].0;
        check::body(&mut st, program, &mut bodies[k].1, def, k as u32);
    }

    check::finish(&mut st, program, &bodies);
    decl::write_results(&mut st, program, &mut bodies);
    for (def, body) in bodies {
        if let DefKind::Fn { body: slot, .. } = &mut program.defs[def.index()].kind {
            *slot = Some(body);
        }
    }
    for index in 0..program.defs.len() {
        if let DefKind::Fn {
            body: Some(body), ..
        } = &program.defs[index].kind
        {
            let diagnostics = iona_core::exhaust::check_body(program, body);
            st.diags.extend(diagnostics);
        }
    }
    dedupe(st.diags)
}

/// Reads textual `.core` files: the reader makes the program, and inference types it. Every caller
/// that reads `.core` goes through this function, so the two passes always run together and in
/// this order.
pub fn read_textual(map: &mut SourceMap, files: &[FileId]) -> iona_core::Read {
    let mut out = iona_core::read(map, files);
    out.diagnostics.extend(infer(&mut out.program));
    out
}

/// Keeps the first of each diagnostic that has the same code, message and primary span. A
/// mistake that several checks reach, such as a scrutinee against each arm, is reported once.
fn dedupe(diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let mut seen = std::collections::HashSet::new();
    diagnostics
        .into_iter()
        .filter(|d| {
            let at = d
                .primary
                .as_ref()
                .map(|l| format!("{:?}", l.span))
                .unwrap_or_default();
            seen.insert(format!("{}|{}|{}", d.code.name(), d.message, at))
        })
        .collect()
}

/// The main declaration of the entry module, which both front ends leave for this check.
fn entry(program: &Program, diags: &mut Vec<Diagnostic>) {
    let Some(main) = program.entry_main else {
        return;
    };
    let def = &program.defs[main.index()];
    match &def.kind {
        DefKind::Fn { params, .. } if !params.is_empty() => {
            diags.push(iona_core::call::main_takes_parameters(def.span));
        }
        DefKind::Fn { .. } => {}
        _ => diags.push(iona_core::call::main_not_function(def.span)),
    }
}

/// The index in the bodies of each definition that has one, by definition index. Other
/// definitions map to `u32::MAX`.
fn slots(program: &Program, bodies: &[(DefId, Box<Body>)]) -> Vec<u32> {
    let mut slot_of = vec![u32::MAX; program.defs.len()];
    for (k, (def, _)) in bodies.iter().enumerate() {
        slot_of[def.index()] = k as u32;
    }
    slot_of
}

/// Renders a type variable for a message, naming data types by their definitions.
pub(crate) fn show(vars: &mut Vars, program: &Program, var: Var) -> String {
    let names = |def: DefId| program.defs[def.index()].name.clone();
    vars.show(var, &names)
}

/// Whether a written type is known: the `Unknown` placeholder means it is not.
pub(crate) fn is_known(program: &Program, ty: iona_core::TypeId) -> bool {
    program.types.get(ty) != Ty::Unknown
}
