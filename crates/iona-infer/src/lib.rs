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
//!
//! ```
//! use iona_base::{SourceMap, has_errors};
//! use iona_infer::read_textual;
//!
//! let mut map = SourceMap::default();
//! let file = map.add("main.core", "(fn main () Int 42)\n").unwrap();
//! let out = read_textual(&mut map, &[file]);
//! assert!(!has_errors(&out.diagnostics));
//! assert!(out.bugs.is_empty());
//! ```

#![forbid(unsafe_code)]

mod check;
mod decl;
mod effects;
mod order;
mod rows;
mod vars;

use iona_base::{Diagnostic, FileId, SourceMap, Span};
use iona_core::{Body, DefId, DefKind, Form, Program, SymbolId, Ty, TypeId};

pub use vars::Var;
use vars::{FreezeMemo, Vars};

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
    /// The call the read is, when its name is a method of some type: it is a call of that method
    /// when the base type has no field of the name.
    pub call: Option<u32>,
}

/// The variables of one body: the type of each node, and the instantiations of its uses of generic
/// definitions and constructors.
pub(crate) struct BodyVars {
    pub nodes: Vec<Var>,
    pub insts: Vec<Instance>,
    /// The nodes whose value is widened to an error union, in node order, with the union.
    pub widen: Vec<(u32, Var)>,
}

/// A use of a generic definition or constructor, or a pattern that matches one: the node, the
/// variables of its type arguments, and where it is written.
pub(crate) struct Instance {
    pub node: u32,
    pub args: Vec<Var>,
    pub callee: DefId,
    pub span: Span,
}

/// A use of a definition of the same recursive group, at type arguments that its caller must
/// pass on as its own parameters. Checked once the body is read.
pub(crate) struct GroupUse {
    pub args: Vec<Var>,
    pub callee: DefId,
    pub span: Span,
    /// The number of parameters of the caller, whose own parameters the arguments may be.
    pub caller_arity: u32,
}

/// What inference shares across the bodies of a program.
#[derive(Default)]
pub(crate) struct State {
    /// The module whose body is being checked: a field of a type `opaque` in another module is hidden.
    pub module: u32,
    pub vars: Vars,
    pub diags: Vec<Diagnostic>,
    /// The signature of each definition, by index; `None` for a data type and for a definition
    /// without one.
    pub sigs: Vec<Option<Sig>>,
    pub members: Vec<Member>,
    /// Each checked body's variables, by the body's index in the checking order's table.
    pub bodies: Vec<Option<BodyVars>>,
    /// The scrutinees whose constructor pattern has been reported as the wrong type. A match checks
    /// its scrutinee against each arm's pattern, and a desugared `if` gives both of its arms the
    /// condition's span, so the one mistake is reported once, at that span.
    pub reported_scrutinees: std::collections::HashSet<iona_base::Span>,
    /// The body each definition is, by definition index; `u32::MAX` for a definition with none.
    pub slot_of: Vec<u32>,
    /// The recursive group of each body, by body index.
    pub component: Vec<u32>,
    /// The uses of a group member at type arguments, which are checked at the end.
    pub group_uses: Vec<GroupUse>,
    /// The method calls and pipe stages that may be method calls, by the order they are met.
    pub calls: Vec<check::call::PendingCall>,
    /// The names of all methods, which a field read of one of them may be a call of.
    pub method_names: std::collections::HashSet<SymbolId>,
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
    let methods = methods_by_name(program);
    st.method_names = methods.keys().copied().collect();
    let (order, component) = order::bottom_up(&bodies, &slot_of, &methods);
    st.slot_of = slot_of;
    st.component = component;
    for &k in &order {
        let def = bodies[k].0;
        check::body(&mut st, program, &mut bodies[k].1, def, k as u32);
    }

    check::finish(&mut st, program, &bodies);
    decl::write_results(&mut st, program, &mut bodies);
    effects::resolve_with_providers(program, &mut bodies, &mut st.diags);
    effects::check(
        program,
        &bodies,
        &order,
        &st.component,
        &st.slot_of,
        &mut st.diags,
    );
    decl::impl_supers(program, &mut st.diags);
    for (def, body) in bodies {
        if let DefKind::Fn { body: slot, .. } = &mut program.defs[def.index()].kind {
            *slot = Some(body);
        }
    }
    // The capabilities of the types the checker interned, the applied ones included.
    iona_core::capability::compute(program);
    for index in 0..program.defs.len() {
        if let DefKind::Fn {
            body: Some(body), ..
        } = &program.defs[index].kind
        {
            let diagnostics = iona_core::exhaust::check_body(program, body);
            st.diags.extend(diagnostics);
        }
    }
    st.diags
}

/// Reads textual `.core` files: the reader makes the program, and inference types it. Every caller
/// that reads `.core` goes through this function, so the two passes always run together and in
/// this order.
pub fn read_textual(map: &mut SourceMap, files: &[FileId]) -> iona_core::Read {
    let mut out = iona_core::read(map, files);
    out.diagnostics.extend(infer(&mut out.program));
    out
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

/// The methods of each name, over every data type, in definition order. A method call whose receiver
/// is not typed yet may be any of them, so the call graph has an edge to each.
fn methods_by_name(program: &Program) -> std::collections::HashMap<SymbolId, Vec<DefId>> {
    let mut named: std::collections::HashMap<SymbolId, Vec<DefId>> = Default::default();
    for (&(_, name), &method) in &program.methods {
        named.entry(name).or_default().push(method);
    }
    // A required method of a trait is named by its declaration, so a call of the name may be a call of it.
    for (&(_, name), &method) in &program.trait_methods {
        named.entry(name).or_default().push(method);
    }
    // An implementation's methods are the bodies a trait method call reaches, so a call of the name
    // may call them.
    for implementation in program.impls.values() {
        let DefKind::Impl { methods, .. } = &program.defs[implementation.index()].kind else {
            continue;
        };
        for &method in methods.iter().flatten() {
            if let Some(name) = program.find_symbol(&program.defs[method.index()].name) {
                named.entry(name).or_default().push(method);
            }
        }
    }
    for methods in named.values_mut() {
        methods.sort_unstable();
    }
    named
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
    vars.show(var, program)
}

/// Whether a written type is known: the `Unknown` placeholder means it is not.
pub(crate) fn is_known(program: &Program, ty: TypeId) -> bool {
    program.types.get(ty) != Ty::Unknown
}

/// The memo of the type reads of one program's bodies, so that each variable is read once.
pub(crate) type Memo = FreezeMemo;

/// The name of a symbol, for a message.
pub(crate) fn symbol_name(program: &Program, symbol: SymbolId) -> &str {
    &program.symbols[symbol.index()]
}
