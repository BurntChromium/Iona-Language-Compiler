//! Method calls, and pipe stages whose name may be a method. The receiver's type decides which
//! method a call is: its head's data type and the name are one lookup in the program's method
//! table. Once resolved, the node is a call of the method, as a direct call is.
//!
//! A call is resolved in the forward pass, as soon as its receiver is typed: the node before its
//! arguments. Its arguments are then checked against the method's parameters once the node itself
//! is reached, when they are all typed. A receiver whose type is not known yet waits on its
//! variable, as a field read does.

use iona_base::suggest::closest;
use iona_core::{Lang, NO_CANDIDATE, SymbolId};

use super::*;

/// The wake token of a waiting call: the bit above the indices of the field reads.
pub(crate) const CALL_WAIT: u32 = 1 << 31;

/// A method call (`x.f args`), or a pipe stage whose bare name may be a method (`x |> f args`),
/// before its callee is known. Its node is a [`Kind::Method`] or [`Kind::PipeName`]; its first
/// child is the receiver, and the rest are the arguments.
pub(crate) struct PendingCall {
    pub slot: u32,
    pub node: u32,
    pub name: SymbolId,
    pub name_span: Span,
    pub receiver: Var,
    pub receiver_span: Span,
    pub arg_nodes: Vec<u32>,
    pub arg_vars: Vec<Var>,
    pub arg_spans: Vec<Span>,
    /// The node's own type.
    pub result: Var,
    /// The free function a pipe stage names, which it calls when no method of the value matches.
    pub candidate: Option<DefId>,
    /// The trailing `()` of a method call whose method takes no parameter but the receiver: the
    /// `()` is passed as no argument, so the node is removed.
    pub unit_leaf: Option<u32>,
    /// The receiver of a pipe stage, when it is a `()` literal: a free function with no parameters
    /// takes it as no argument, as a pipe of `()` into it does, and the node is removed.
    pub unit_receiver: Option<u32>,
    /// The parameters of the body the call is in, which a recursive group's use is checked against.
    pub caller_arity: u32,
    pub state: CallState,
    /// Whether the forward pass has reached the node, so that its arguments are typed.
    pub closed: bool,
    pub checked: bool,
}

/// Where a call stands.
pub(crate) enum CallState {
    Waiting,
    Failed,
    Resolved(Resolved),
}

/// A resolved call: its callee, the callee's parameters and result at this use, and the type
/// arguments of the use.
pub(crate) struct Resolved {
    pub callee: DefId,
    pub params: Vec<Var>,
    pub param_spans: Vec<Span>,
    pub inst: Vec<Var>,
    pub drop_unit: bool,
    /// Whether the receiver `()` is removed: a pipe into a free function with no parameters.
    pub drop_receiver: bool,
}

/// The data type a receiver's head is, or what the receiver is when it is not one.
enum Receiver {
    Wait,
    Failed,
    Data(DefId, Vec<Var>),
    Other(String),
}

/// Builds the pending call of a method or pipe-stage node, from its children.
pub(super) fn pending(
    program: &Program,
    body: &Body,
    slot: u32,
    node: usize,
    tv: &[Var],
    caller_arity: u32,
) -> PendingCall {
    let kids = body.children(node);
    let (receiver_node, arg_nodes) = (kids[0], kids[1..].to_vec());
    let (name, candidate) = if body.kind[node] == Kind::Method {
        (SymbolId::new(body.payload[node] as usize), None)
    } else {
        let offset = body.payload[node] as usize;
        let name = SymbolId::new(body.extra[offset] as usize);
        let candidate = match body.extra[offset + 1] {
            NO_CANDIDATE => None,
            def => Some(DefId::new(def as usize)),
        };
        (name, candidate)
    };
    let unit_leaf = arg_nodes
        .last()
        .copied()
        .filter(|&last| is_unit_leaf(program, body, last))
        .map(|last| last as u32);
    PendingCall {
        slot,
        node: node as u32,
        name,
        name_span: body.origin[node],
        receiver: tv[receiver_node],
        receiver_span: body.origin[receiver_node],
        arg_vars: arg_nodes.iter().map(|&k| tv[k]).collect(),
        arg_spans: arg_nodes.iter().map(|&k| body.origin[k]).collect(),
        arg_nodes: arg_nodes.iter().map(|&k| k as u32).collect(),
        result: tv[node],
        candidate,
        unit_leaf,
        unit_receiver: is_unit_leaf(program, body, receiver_node).then_some(receiver_node as u32),
        caller_arity,
        state: CallState::Waiting,
        closed: false,
        checked: false,
    }
}

/// Whether a node is a `()` literal: a leaf that builds the unit value.
fn is_unit_leaf(program: &Program, body: &Body, node: usize) -> bool {
    if body.kind[node] != Kind::Construct || body.size[node] != 1 {
        return false;
    }
    let Some(unit) = unit_data(program) else {
        return false;
    };
    matches!(
        program.defs[body.payload[node] as usize].kind,
        DefKind::Ctor { data, .. } if data == unit
    )
}

/// The data type of the unit type, when the standard library declares it.
fn unit_data(program: &Program) -> Option<DefId> {
    program.lang.get(Lang::Unit)
}

/// Resolves a call as the forward pass reaches its receiver's end, once the call's arguments are
/// known to be its own. Returns whether it is resolved, so that the caller can give the arguments
/// their expected types before they are checked.
pub(super) fn start(st: &mut State, program: &Program, index: usize) -> bool {
    try_resolve(st, program, index);
    matches!(st.calls[index].state, CallState::Resolved(_))
}

/// The expected type of each argument node of a resolved call, the parameter it is passed to. A
/// call that is not resolved gives none.
pub(super) fn expected_args(st: &State, index: usize) -> Vec<(u32, Var)> {
    let call = &st.calls[index];
    let CallState::Resolved(resolved) = &call.state else {
        return Vec::new();
    };
    call.arg_nodes
        .iter()
        .enumerate()
        .filter(|&(k, _)| !is_dropped(call, resolved, k))
        .map(|(k, &node)| (node, resolved.params[k + 1]))
        .collect()
}

/// Whether argument `k` of a resolved call is removed: the `()` of a method that takes no argument.
fn is_dropped(call: &PendingCall, resolved: &Resolved, k: usize) -> bool {
    resolved.drop_unit && Some(call.arg_nodes[k]) == call.unit_leaf
}

/// The forward pass reaches the call's node: its arguments are typed, so they are checked against
/// the callee's parameters, if the call is resolved. An unresolved call is checked when it is.
pub(super) fn close(st: &mut State, program: &Program, index: usize) {
    st.calls[index].closed = true;
    check_args(st, program, index);
}

/// Retries a waiting call once the variable its receiver waits on is bound.
pub(crate) fn wake(st: &mut State, program: &Program, index: usize) {
    try_resolve(st, program, index);
    check_args(st, program, index);
}

/// Each call whose receiver's type never became known is reported, asking for an annotation.
pub(crate) fn finish_unresolved(st: &mut State) {
    let waiting: Vec<Span> = st
        .calls
        .iter()
        .filter(|call| matches!(call.state, CallState::Waiting))
        .map(|call| call.receiver_span)
        .collect();
    for span in waiting {
        st.diags.push(
            Diagnostic::new(
                Code::TypeAnnotationNeeded,
                "the type of the value this method is called on cannot be inferred",
            )
            .with_primary(span, "this value's type is not known here")
            .with_help("write a type annotation on the parameter or result it comes from"),
        );
    }
}

/// Resolves a waiting call if its receiver's type is known now.
fn try_resolve(st: &mut State, program: &Program, index: usize) {
    if !matches!(st.calls[index].state, CallState::Waiting) {
        return;
    }
    let receiver = st.calls[index].receiver;
    let (data, recv_args, receiver_shown) = match receiver_head(st, program, receiver, index) {
        Receiver::Wait => return,
        Receiver::Failed => return fail(st, index),
        Receiver::Data(data, args) => (Some(data), args, String::new()),
        Receiver::Other(shown) => (None, Vec::new(), shown),
    };
    let method = data.and_then(|data| program.methods.get(&(data, st.calls[index].name)).copied());
    let (callee, inst, is_method) = match (method, st.calls[index].candidate, data) {
        (Some(method), _, Some(data)) => {
            let inherited = program.defs[data.index()].params.len();
            let own = program.defs[method.index()]
                .arity()
                .saturating_sub(inherited);
            let mut inst = if recv_args.len() == inherited {
                recv_args
            } else {
                (0..inherited).map(|_| st.vars.new_var()).collect()
            };
            inst.extend((0..own).map(|_| st.vars.new_var()));
            (method, inst, true)
        }
        (_, Some(function), _) => {
            let arity = program.defs[function.index()].arity();
            let inst = (0..arity).map(|_| st.vars.new_var()).collect();
            (function, inst, false)
        }
        (_, None, _) => {
            let shown = match data {
                Some(data) => program.defs[data.index()].name.clone(),
                None => receiver_shown.clone(),
            };
            return missing(st, program, index, data, &shown);
        }
    };
    let Some(sig) = st.sigs[callee.index()].clone() else {
        return fail(st, index);
    };
    let params: Vec<Var> = sig
        .params
        .iter()
        .map(|&param| st.vars.instantiate(param, &inst))
        .collect();
    let ret = st.vars.instantiate(sig.ret, &inst);
    let call = &st.calls[index];
    let written = call.arg_nodes.len();
    let name_span = call.name_span;
    // A method's parameters include its receiver, which is not written, and a method's arity is
    // stated without it. A pipe's candidate takes the piped value as its first parameter.
    let drop_unit = is_method && params.len() == 1 && written == 1 && call.unit_leaf.is_some();
    let drop_receiver =
        !is_method && params.is_empty() && written == 0 && call.unit_receiver.is_some();
    let (expected, given) = match (is_method, drop_unit, drop_receiver) {
        (true, true, _) => (0, 0),
        (true, false, _) => (params.len() - 1, written),
        (false, _, true) => (0, 0),
        (false, _, false) => (params.len(), written + 1),
    };
    if expected != given {
        let owner = program.defs[callee.index()].name.clone();
        let message = if is_method {
            format!(
                "`{owner}` takes {expected} arguments besides its receiver, but {given} are given"
            )
        } else {
            format!("`{owner}` takes {expected} parameters, but {given} are given")
        };
        st.diags.push(
            Diagnostic::new(Code::WrongArgumentCount, message)
                .with_primary(name_span, format!("called with {given} values here"))
                .with_secondary(sig.ret_span, "the callee's declaration is here"),
        );
        return fail(st, index);
    }
    // A callee of the caller's own recursive group is used at its parameters, as a direct call is.
    let callee_slot = st.slot_of[callee.index()];
    let caller = st.calls[index].slot;
    let in_group = callee_slot != u32::MAX
        && st.component[callee_slot as usize] == st.component[caller as usize];
    let generic = program.defs[callee.index()].arity() > 0;
    if generic && in_group && st.vars.term(sig.ret).is_none() {
        let name = program.defs[callee.index()].name.clone();
        st.diags.push(
            Diagnostic::new(
                Code::TypeAnnotationNeeded,
                format!(
                    "the result type of `{name}` is not known where its recursive group uses it"
                ),
            )
            .with_primary(name_span, "this use needs the result type")
            .with_help(format!(
                "write the result type of `{name}`, such as `-> Int`"
            )),
        );
    }
    if generic && in_group {
        st.group_uses.push(crate::GroupUse {
            args: inst.clone(),
            callee,
            span: name_span,
            caller_arity: st.calls[index].caller_arity,
        });
    }
    let call = &mut st.calls[index];
    let result = call.result;
    call.state = CallState::Resolved(Resolved {
        callee,
        params,
        param_spans: sig.param_spans.clone(),
        inst,
        drop_unit,
        drop_receiver,
    });
    st.vars.unify(result, ret, false);
}

/// Checks a resolved call's receiver and arguments against the callee's parameters, once the
/// forward pass has typed them. Done once.
fn check_args(st: &mut State, program: &Program, index: usize) {
    let call = &st.calls[index];
    if !call.closed || call.checked {
        return;
    }
    let resolved = match &call.state {
        CallState::Resolved(resolved) => resolved,
        CallState::Waiting => return,
        CallState::Failed => {
            st.calls[index].checked = true;
            return;
        }
    };
    let label = "the parameter is declared here";
    // A dropped receiver is a `()` literal, which has no parameter to be checked against.
    let mut checks: Vec<(Var, Var, Span, Span)> = if resolved.drop_receiver {
        Vec::new()
    } else {
        vec![(
            call.receiver,
            resolved.params[0],
            call.receiver_span,
            resolved.param_spans[0],
        )]
    };
    for k in 0..call.arg_nodes.len() {
        if is_dropped(call, resolved, k) {
            continue;
        }
        checks.push((
            call.arg_vars[k],
            resolved.params[k + 1],
            call.arg_spans[k],
            resolved.param_spans[k + 1],
        ));
    }
    st.calls[index].checked = true;
    for (actual, expected, at, declared) in checks {
        expect_type(
            st,
            program,
            actual,
            expected,
            at,
            Some((declared, label)),
            true,
            None,
        );
    }
}

/// A call whose receiver or callee is an error: its result is the error type, which reports nothing
/// more.
fn fail(st: &mut State, index: usize) {
    let error = st.vars.with_term(Term::Err);
    let result = st.calls[index].result;
    st.vars.unify(result, error, false);
    st.calls[index].state = CallState::Failed;
    st.calls[index].checked = true;
}

/// The head of a receiver's type, through its references. A head that is still unknown waits on
/// its variable.
fn receiver_head(st: &mut State, program: &Program, receiver: Var, index: usize) -> Receiver {
    let mut cur = receiver;
    loop {
        match st.vars.term(cur) {
            None => {
                st.vars.wait(cur, CALL_WAIT | index as u32);
                return Receiver::Wait;
            }
            Some(Term::Ref(_, inner)) => cur = inner,
            Some(Term::Err) => return Receiver::Failed,
            Some(Term::Data(data)) => return Receiver::Data(data, Vec::new()),
            Some(Term::Apply(..)) => {
                let Some((head, args)) = st.vars.spine(cur) else {
                    return Receiver::Failed;
                };
                return match st.vars.term(head) {
                    Some(Term::Data(data)) => Receiver::Data(data, args),
                    None => {
                        st.vars.wait(head, CALL_WAIT | index as u32);
                        Receiver::Wait
                    }
                    _ => Receiver::Other("this type".to_string()),
                };
            }
            Some(Term::Int) => return Receiver::Other("Int".to_string()),
            Some(Term::Param { name, .. }) => {
                return Receiver::Other(crate::symbol_name(program, name).to_string());
            }
        }
    }
}

/// The diagnostic for a method that the receiver's type does not have. A field of that name, or a
/// function of that name, is named as the likely intent; otherwise the closest method is suggested.
fn missing(st: &mut State, program: &Program, index: usize, data: Option<DefId>, shown: &str) {
    let call = &st.calls[index];
    let name_text = program.symbols[call.name.index()].clone();
    let span = call.name_span;
    let mut diagnostic = match data {
        None => Diagnostic::new(
            Code::UnknownName,
            format!("`{shown}` has no method named `{name_text}`"),
        ),
        Some(data) => {
            let owner = program.defs[data.index()].name.clone();
            if has_field(program, data, &name_text) {
                Diagnostic::new(
                    Code::UnknownName,
                    format!("`{name_text}` is a field of `{owner}`, not a method"),
                )
                .with_help(format!(
                    "read the field without arguments: `value.{name_text}`"
                ))
            } else if associated_function(program, data, &name_text) {
                Diagnostic::new(
                    Code::UnknownName,
                    format!("`{name_text}` is a function of `{owner}` that takes no receiver"),
                )
                .with_help(format!(
                    "call it through the type: `{owner}.{name_text} ...`"
                ))
            } else if let Some(function) = free_function(program, &name_text) {
                Diagnostic::new(
                    Code::UnknownName,
                    format!("`{owner}` has no method named `{name_text}`"),
                )
                .with_help(format!(
                    "`{name_text}` is a function, not a method: call it as `{function} value`"
                ))
            } else {
                let methods: Vec<String> = program
                    .methods
                    .keys()
                    .filter(|(owner_data, _)| *owner_data == data)
                    .map(|(_, sym)| program.symbols[sym.index()].clone())
                    .collect();
                let mut diagnostic = Diagnostic::new(
                    Code::UnknownName,
                    format!("`{owner}` has no method named `{name_text}`"),
                );
                if let Some(near) = closest(&name_text, methods.iter().map(String::as_str)) {
                    diagnostic = diagnostic.with_help(format!("did you mean `{near}`?"));
                }
                diagnostic
            }
        }
    };
    diagnostic = diagnostic.with_primary(span, format!("no method `{name_text}` here"));
    st.diags.push(diagnostic);
    fail(st, index);
}

/// Whether a data type has a field of this name, in its constructors.
fn has_field(program: &Program, data: DefId, name: &str) -> bool {
    let DefKind::Data { ctors } = &program.defs[data.index()].kind else {
        return false;
    };
    ctors.iter().any(|ctor| {
        matches!(
            &program.defs[ctor.index()].kind,
            DefKind::Ctor { field_index, .. } if field_index.contains_key(name)
        )
    })
}

/// A free function of this name, for a message: one that a type body does not declare.
fn free_function(program: &Program, name: &str) -> Option<String> {
    program
        .defs
        .iter()
        .enumerate()
        .find(|(index, def)| {
            def.name == name
                && matches!(def.kind, DefKind::Fn { .. })
                && !program.declared_in.contains_key(&DefId::new(*index))
        })
        .map(|(_, def)| def.name.clone())
}

/// The data type that declares a function of this name without a `self` parameter, if it is one.
fn associated_function(program: &Program, data: DefId, name: &str) -> bool {
    program.declared_in.iter().any(|(function, owner)| {
        *owner == data
            && program.defs[function.index()].name == name
            && !program.methods.values().any(|m| m == function)
    })
}
