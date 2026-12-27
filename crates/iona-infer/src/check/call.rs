//! Method calls, and pipe stages whose name may be a method. The receiver's type decides which
//! method a call is: its head's data type and the name are one lookup in the program's method
//! table. Once resolved, the node is a call of the method, as a direct call is.
//!
//! A call is resolved in the forward pass, as soon as its receiver is typed: the node before its
//! arguments. Its arguments are then checked against the method's parameters once the node itself
//! is reached, when they are all typed. A receiver whose type is not known yet waits on its
//! variable, as a field read does.

use iona_base::suggest::closest;
use iona_core::{DefKind, Lang, NO_CANDIDATE, Owner, SymbolId};

use super::*;

/// The wake token of a waiting call: the bit above the indices of the field reads.
pub(crate) const CALL_WAIT: u32 = 1 << 31;

/// A method call (`x.f args`), or a pipe stage whose bare name may be a method (`x |> f args`),
/// before its callee is known. Its node is a [`Kind::Method`] or [`Kind::PipeName`]; its first
/// child is the receiver, and the rest are the arguments.
pub(crate) struct PendingCall {
    pub slot: u32,
    /// The definition whose body the call is in; its bounds are the evidence a bounded receiver has.
    pub caller: DefId,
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
    /// The receiver of a pipe stage, when it is a `()` literal: a free function with no parameters
    /// takes it as no argument, as a pipe of `()` into it does, and the node is removed.
    pub unit_receiver: Option<u32>,
    /// The recursive callee whose result this use waits for, while it is in its group.
    pub group_wait: Option<DefId>,
    /// The call of the candidate, which a pipe stage whose candidate takes no parameter has as its
    /// last child, with its type: the stage is a method call, which removes it, or a sequence of
    /// the value and the call.
    pub trailing: Option<(u32, Var)>,
    /// The field read this call is, when the node is a field read whose name is a method: the read
    /// decides whether it is the field or the method, once its base type is known.
    pub member: Option<u32>,
    /// The data type and arguments of a field read's base, once the read has decided it is a call,
    /// so that the call can be resolved again when its result is bound.
    pub member_base: Option<(DefId, Vec<Var>)>,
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
    /// A field read that named a field, so it is not a call.
    Dormant,
    Resolved(Resolved),
}

/// A resolved call: its callee, the callee's parameters and result at this use, and the type
/// arguments of the use.
pub(crate) struct Resolved {
    pub callee: DefId,
    pub params: Vec<Var>,
    pub param_spans: Vec<Span>,
    pub inst: Vec<Var>,
    /// Whether the receiver `()` is removed: a pipe into a free function with no parameters.
    pub drop_receiver: bool,
    /// Whether the trailing call of the candidate is removed, because a method takes the value, or
    /// the value is the `()` the candidate takes as no argument.
    pub remove_trailing: bool,
    /// Whether the node is a sequence of the value and the candidate's call: a pipe of a value
    /// that is not `()` into a function with no parameters.
    pub sequenced: bool,
}

/// The data type a receiver's head is, or what the receiver is when it is not one.
enum Receiver {
    Wait,
    Failed,
    Data(DefId, Vec<Var>),
    /// A type parameter of the caller, by its index and name.
    Param(u32, SymbolId),
    Other(String),
}

/// Builds the pending call of a method or pipe-stage node, from its children.
pub(super) fn pending(
    program: &Program,
    body: &Body,
    caller: Caller,
    node: usize,
    tv: &[Var],
) -> PendingCall {
    let kids = body.children(node);
    let (name, candidate, trailing) = if body.kind[node] == Kind::Method {
        (SymbolId::new(body.payload[node] as usize), None, false)
    } else {
        let offset = body.payload[node] as usize;
        let name = SymbolId::new(body.extra[offset] as usize);
        let candidate = match body.extra[offset + 1] {
            NO_CANDIDATE => None,
            def => Some(DefId::new(def as usize)),
        };
        (name, candidate, body.extra[offset + 2] == 1)
    };
    let receiver_node = kids[0];
    let (arg_nodes, trailing) = match trailing.then(|| kids.split_last()).flatten() {
        Some((&last, rest)) => (rest[1..].to_vec(), Some((last as u32, tv[last]))),
        None => (kids[1..].to_vec(), None),
    };
    PendingCall {
        slot: caller.slot,
        caller: caller.def,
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
        trailing,
        unit_receiver: is_unit_leaf(program, body, receiver_node).then_some(receiver_node as u32),
        group_wait: None,
        member: None,
        member_base: None,
        caller_arity: caller.arity,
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
        .map(|(k, &node)| (node, resolved.params[k + 1]))
        .collect()
}

/// The forward pass reaches the call's node: its arguments are typed, so they are checked against
/// the callee's parameters, if the call is resolved. An unresolved call is checked when it is.
pub(super) fn close(st: &mut State, program: &Program, index: usize) {
    st.calls[index].closed = true;
    check_args(st, program, index);
}

/// Retries a waiting call once the variable its receiver waits on is bound.
pub(crate) fn wake(st: &mut State, program: &Program, index: usize) {
    match st.calls[index].member_base.clone() {
        Some((data, args)) => choose(st, program, index, Some(data), args, String::new(), None),
        None => try_resolve(st, program, index),
    }
    check_args(st, program, index);
}

/// Each call whose receiver's type never became known is reported, asking for an annotation.
pub(crate) fn finish_unresolved(st: &mut State, program: &Program) {
    let waiting: Vec<(Span, Option<(DefId, Span)>)> = st
        .calls
        .iter()
        .filter(|call| matches!(call.state, CallState::Waiting))
        .map(|call| {
            (
                call.receiver_span,
                call.group_wait.map(|c| (c, call.name_span)),
            )
        })
        .collect();
    for (span, group) in waiting {
        if let Some((callee, name_span)) = group {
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
            continue;
        }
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

/// Resolves a waiting call if its receiver's type is known now. A field read that may be a method
/// is decided by the read, which knows the type, so it is not resolved here.
fn try_resolve(st: &mut State, program: &Program, index: usize) {
    if !matches!(st.calls[index].state, CallState::Waiting) || st.calls[index].member.is_some() {
        return;
    }
    let receiver = st.calls[index].receiver;
    let (data, recv_args, receiver_shown, param) = match receiver_head(st, program, receiver, index)
    {
        Receiver::Wait => return,
        Receiver::Failed => return fail(st, index),
        Receiver::Data(data, args) => (Some(data), args, String::new(), None),
        Receiver::Param(param, name) => (
            None,
            Vec::new(),
            crate::symbol_name(program, name).to_string(),
            Some((param, name)),
        ),
        Receiver::Other(shown) => (None, Vec::new(), shown, None),
    };
    choose(st, program, index, data, recv_args, receiver_shown, param);
}

/// The field read `call` is, once its base type is known to be `data` applied to `args`, is a call
/// of the method of that name: a method with no parameter besides self.
pub(super) fn member_call(
    st: &mut State,
    program: &Program,
    index: usize,
    data: DefId,
    args: Vec<Var>,
) {
    st.calls[index].member_base = Some((data, args.clone()));
    choose(st, program, index, Some(data), args, String::new(), None);
    check_args(st, program, index);
}

/// The field read `call` is not a call, because the type has a field of its name.
pub(super) fn dormant(st: &mut State, index: usize) {
    if matches!(st.calls[index].state, CallState::Waiting) {
        st.calls[index].state = CallState::Dormant;
    }
}

/// The call of a field read whose name may be a method, waiting on its base. Its receiver is the
/// base, and it has no arguments.
pub(super) fn member(
    st: &mut State,
    body: &Body,
    caller: Caller,
    node: usize,
    base: Var,
    result: Var,
) -> u32 {
    // The read is the next one pushed, which is the one it is recorded in.
    let member = st.members.len() as u32;
    let index = st.calls.len() as u32;
    st.calls.push(PendingCall {
        slot: caller.slot,
        caller: caller.def,
        node: node as u32,
        name: SymbolId::new(body.payload[node] as usize),
        name_span: body.origin[node],
        receiver: base,
        receiver_span: body.origin[body.children(node)[0]],
        arg_nodes: Vec::new(),
        arg_vars: Vec::new(),
        arg_spans: Vec::new(),
        result,
        candidate: None,
        trailing: None,
        unit_receiver: None,
        group_wait: None,
        member: Some(member),
        member_base: None,
        caller_arity: caller.arity,
        state: CallState::Waiting,
        closed: true,
        checked: false,
    });
    index
}

/// Resolves a call whose callee is known from its receiver's data type and arguments: a method of
/// the type, or the candidate function of a pipe stage that no method of the value matches.
fn choose(
    st: &mut State,
    program: &Program,
    index: usize,
    data: Option<DefId>,
    recv_args: Vec<Var>,
    receiver_shown: String,
    param: Option<(u32, SymbolId)>,
) {
    if !matches!(st.calls[index].state, CallState::Waiting) {
        return;
    }
    let name = st.calls[index].name;
    let inherent = data.and_then(|data| {
        program
            .methods
            .get(&(data, name))
            .map(|&method| (data, method))
    });
    // A method of a trait: of an implementation of the receiver's type, or of a bound of the caller on
    // the receiver's type parameter. The trait method takes the receiver's type as its `Self`.
    let (trait_method, self_term) = match (inherent, data, param) {
        (Some(_), Some(data), _) => {
            // A name that is both an inherent method and a trait method of the type is ambiguous, rather
            // than one hiding the other.
            if matches!(
                trait_method_of_type(program, data, name),
                Ok(Some(_)) | Err(())
            ) {
                let shown = program.defs[data.index()].name.clone();
                ambiguous_method(st, program, index, &shown, true);
                return fail(st, index);
            }
            (None, None)
        }
        (Some(_), None, _) => (None, None),
        (None, Some(data), _) => match trait_method_of_type(program, data, name) {
            Ok(found) => (found, Some(Term::Data(data))),
            Err(()) => {
                let shown = program.defs[data.index()].name.clone();
                ambiguous_method(st, program, index, &shown, false);
                return fail(st, index);
            }
        },
        (None, None, Some((param, param_name))) => {
            let caller = st.calls[index].caller;
            match trait_method_of_bounds(program, caller, param, name) {
                Ok(found) => (
                    found,
                    Some(Term::Param {
                        index: param,
                        name: param_name,
                    }),
                ),
                Err(()) => {
                    ambiguous_method(st, program, index, &receiver_shown, false);
                    return fail(st, index);
                }
            }
        }
        (None, None, None) => (None, None),
    };
    let trait_recv = recv_args.clone();
    let (callee, inst, is_method) = match (inherent, trait_method, st.calls[index].candidate) {
        (Some((data, method)), _, _) => {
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
        (None, Some(method), _) => {
            let self_term = self_term.expect("a trait method is found with its receiver's type");
            let self_var = match self_term {
                Term::Data(data) => applied_data(st, program, data, &recv_args),
                term => st.vars.with_term(term),
            };
            (method, vec![self_var], true)
        }
        (None, None, Some(function)) => {
            let arity = program.defs[function.index()].arity();
            let inst = (0..arity).map(|_| st.vars.new_var()).collect();
            (function, inst, false)
        }
        (None, None, None) => {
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
    // A pipe into a function with no parameters passes its value on only if the value is `()`:
    // the `()` is then removed; any other value is sequenced before the call, as a `seq` is.
    let no_parameters = !is_method && params.is_empty() && written == 0;
    let drop_receiver = no_parameters && call.trailing.is_some() && call.unit_receiver.is_some();
    let sequenced = no_parameters && call.trailing.is_some() && !drop_receiver;
    let unit = sequenced.then(|| unit_var(st, program));
    let (expected, given) = match (is_method, drop_receiver || sequenced) {
        (true, _) => (params.len() - 1, written),
        (false, true) => (0, 0),
        (false, false) => (params.len(), written + 1),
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
        let mut diagnostic = Diagnostic::new(Code::WrongArgumentCount, message)
            .with_primary(name_span, format!("called with {given} values here"))
            .with_secondary(sig.ret_span, "the callee's declaration is here");
        if is_method && expected == 0 {
            diagnostic = diagnostic.with_help(format!(
                "`{owner}` has no parameters besides self: write it as a field read, `value.{owner}`, without `()`"
            ));
        }
        st.diags.push(diagnostic);
        return fail(st, index);
    }
    if let Some(unit) = unit {
        let value = st.calls[index].receiver;
        let receiver_span = st.calls[index].receiver_span;
        if !st.vars.unify(value, unit, false) {
            let got = crate::show(&mut st.vars, program, value);
            let owner = program.defs[callee.index()].name.clone();
            st.diags.push(
                Diagnostic::new(
                    Code::WrongArgumentCount,
                    format!("`{owner}` takes no parameters"),
                )
                .with_primary(
                    receiver_span,
                    format!("this value of type `{got}` is piped into it"),
                )
                .with_help(format!(
                    "a pipe passes its value to the function as an argument, and `{owner}` has none; call `{owner}` on its own, and pipe only `()` into it"
                )),
            );
        }
    }
    // A callee of the caller's own recursive group is used at its parameters, as a direct call is.
    // A trait method has no body: a call of it on a type that has an implementation is a call of that
    // implementation's method, which is what recurses. That method is used at the implementation's
    // parameters, which the receiver's arguments give.
    let (group_callee, group_args) = match program.defs[callee.index()].owner {
        Some(Owner::Trait { of, slot }) => {
            match data.and_then(|data| program.impls.get(&(of, data))) {
                Some(&implementation) => match &program.defs[implementation.index()].kind {
                    DefKind::Impl {
                        methods,
                        head_params,
                        ..
                    } => match methods.get(slot as usize).copied().flatten() {
                        Some(method) if head_params.len() == trait_recv.len() => {
                            let mut args =
                                vec![None; program.defs[implementation.index()].params.len()];
                            for (&p, &v) in head_params.iter().zip(trait_recv.iter()) {
                                args[p as usize] = Some(v);
                            }
                            match args.into_iter().collect::<Option<Vec<Var>>>() {
                                Some(args) => (method, args),
                                None => (callee, inst.clone()),
                            }
                        }
                        _ => (callee, inst.clone()),
                    },
                    _ => (callee, inst.clone()),
                },
                None => (callee, inst.clone()),
            }
        }
        _ => (callee, inst.clone()),
    };
    let callee_slot = st.slot_of[group_callee.index()];
    let caller = st.calls[index].slot;
    let in_group = callee_slot != u32::MAX
        && st.component[callee_slot as usize] == st.component[caller as usize];
    let generic = program.defs[callee.index()].arity() > 0;
    // The groups hold every callee a method name may reach, so a use may be in a group it does not
    // really recur in: such a use waits for the callee's result, which its body binds. A use that
    // is really recursive never gets it, and is reported at the end.
    if generic && in_group && st.vars.term(sig.ret).is_none() {
        st.calls[index].group_wait = Some(callee);
        st.vars.wait(sig.ret, CALL_WAIT | index as u32);
        return;
    }
    st.calls[index].group_wait = None;
    if generic && in_group {
        st.group_uses.push(crate::GroupUse {
            args: group_args,
            callee: group_callee,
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
        drop_receiver,
        remove_trailing: call.trailing.is_some() && (is_method || drop_receiver),
        sequenced,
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
        CallState::Failed | CallState::Dormant => {
            st.calls[index].checked = true;
            return;
        }
    };
    let label = "the parameter is declared here";
    // A pipe into a function with no parameters checked its value against `()` when it resolved, and
    // has no parameter for it here.
    let mut checks: Vec<(Var, Var, Span, Span)> = if resolved.drop_receiver || resolved.sequenced {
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
        checks.push((
            call.arg_vars[k],
            resolved.params[k + 1],
            call.arg_spans[k],
            resolved.param_spans[k + 1],
        ));
    }
    st.calls[index].checked = true;
    for (actual, expected, at, declared) in checks {
        expect_value(
            st,
            program,
            actual,
            expected,
            at,
            Some((declared, label)),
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
            // `Int` is the head its implementations are keyed by; it has no fields and no inherent methods.
            Some(Term::Int) => {
                return match program.int_head {
                    Some(head) => Receiver::Data(head, Vec::new()),
                    None => Receiver::Other("Int".to_string()),
                };
            }
            Some(Term::Union(index)) => {
                return Receiver::Other(union_name(program, index));
            }
            Some(Term::Param { index: param, name }) => return Receiver::Param(param, name),
            // A projection of a parameter has no fields and no methods of its own: its bounds are not
            // yet read for it.
            Some(Term::Proj { .. }) => return Receiver::Other("this projection".to_string()),
        }
    }
}

/// The name of an error union as a type, its members in canonical order.
pub(crate) fn union_name(program: &Program, index: u32) -> String {
    let names: Vec<&str> = program
        .types
        .union_members(index)
        .iter()
        .map(|m| program.defs[m.index()].name.as_str())
        .collect();
    names.join(" | ")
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
            if has_field(program, data, call.name) {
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
            } else if let Some(trait_def) = trait_declaring(program, call.name) {
                // A trait declares the method, and this type does not implement the trait.
                let trait_name = program.defs[trait_def.index()].name.clone();
                Diagnostic::new(
                    Code::TraitNotImplemented,
                    format!(
                        "`{owner}` does not implement `{trait_name}`, which declares `{name_text}`"
                    ),
                )
                .with_help(format!(
                    "write `impl {trait_name} for {owner}` with a method `{name_text}`"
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
fn has_field(program: &Program, data: DefId, name: SymbolId) -> bool {
    let DefKind::Data { ctors } = &program.defs[data.index()].kind else {
        return false;
    };
    ctors.iter().any(|ctor| {
        matches!(
            &program.defs[ctor.index()].kind,
            DefKind::Ctor { field_index, .. } if field_index.contains_key(&name)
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

/// The method of a trait that a type has, by its name: the trait method of an implementation of the
/// type. Two traits that the type implements with a method of the name are ambiguous.
pub(super) fn trait_method_of_type(
    program: &Program,
    data: DefId,
    name: SymbolId,
) -> Result<Option<DefId>, ()> {
    let mut found = None;
    for &implementation in program.impls_of.get(&data).into_iter().flatten() {
        let DefKind::Impl { trait_def, .. } = program.defs[implementation.index()].kind else {
            continue;
        };
        let Some(&method) = program.trait_methods.get(&(trait_def, name)) else {
            continue;
        };
        if found.is_some_and(|first| first != method) {
            return Err(());
        }
        found = Some(method);
    }
    Ok(found)
}

/// The method of a bound of the caller on the type parameter `param` that has the name. Two bounds
/// that declare the name are ambiguous.
fn trait_method_of_bounds(
    program: &Program,
    caller: DefId,
    param: u32,
    name: SymbolId,
) -> Result<Option<DefId>, ()> {
    let mut found = None;
    for bound in &program.defs[caller.index()].bounds {
        if bound.param != param {
            continue;
        }
        let Some(&method) = program.trait_methods.get(&(bound.trait_def, name)) else {
            continue;
        };
        if found.is_some_and(|first| first != method) {
            return Err(());
        }
        found = Some(method);
    }
    Ok(found)
}

/// The type of a receiver whose data type takes arguments, applied to the receiver's arguments: `Box`
/// at `Int` is `Box[Int]`. A receiver with the wrong number of arguments keeps the bare data type.
fn applied_data(st: &mut State, program: &Program, data: DefId, args: &[Var]) -> Var {
    // The head of `Int`'s implementations is the type `Int`, not a data type.
    let term = if program.is_int_head(data) {
        Term::Int
    } else {
        Term::Data(data)
    };
    let mut var = st.vars.with_term(term);
    if args.len() != program.defs[data.index()].params.len() {
        return var;
    }
    for &arg in args {
        var = st.vars.with_term(Term::Apply(var, arg));
    }
    var
}

/// Reports a method name that two traits declare for one receiver.
fn ambiguous_method(st: &mut State, program: &Program, index: usize, shown: &str, clash: bool) {
    let call = &st.calls[index];
    let name = program.symbols[call.name.index()].clone();
    let span = call.name_span;
    let (message, primary, help) = if clash {
        (
            format!("`{name}` is both an inherent method and a trait method of `{shown}`"),
            "this method name is declared twice",
            "rename one of the two methods",
        )
    } else {
        (
            format!("`{name}` is a method of more than one trait for `{shown}`"),
            "this method name is declared by two traits",
            "a method name must be declared by one trait the type implements",
        )
    };
    st.diags.push(
        Diagnostic::new(Code::AmbiguousMethod, message)
            .with_primary(span, primary)
            .with_help(help),
    );
}

/// The method a name is on a data type: an inherent method, or else the trait method of an
/// implementation of the type. Used where a field read may be a call of the method.
pub(super) fn method_named(program: &Program, data: DefId, name: SymbolId) -> Option<DefId> {
    program
        .methods
        .get(&(data, name))
        .copied()
        .or_else(|| trait_method_of_type(program, data, name).ok().flatten())
}

/// The trait that declares a method of the name, the first in definition order when several do.
/// Used only to explain a call that no implementation the type has can answer.
pub(super) fn trait_declaring(program: &Program, name: SymbolId) -> Option<DefId> {
    program
        .trait_methods
        .keys()
        .filter(|&&(_, method)| method == name)
        .map(|&(trait_def, _)| trait_def)
        .min()
}

/// The body a call is in: its slot among the bodies, its definition, and its number of parameters.
#[derive(Clone, Copy)]
pub(super) struct Caller {
    pub slot: u32,
    pub def: DefId,
    pub arity: u32,
}

/// The call of a method that a bound of the caller declares on the type parameter `param`, as a field
/// read that names it is a call of it.
pub(super) fn member_param(
    st: &mut State,
    program: &Program,
    index: usize,
    param: u32,
    name: SymbolId,
) {
    let shown = crate::symbol_name(program, name).to_string();
    choose(
        st,
        program,
        index,
        None,
        Vec::new(),
        shown,
        Some((param, name)),
    );
    check_args(st, program, index);
}

/// Whether a bound of the caller on the type parameter `param` declares a method of the name.
pub(super) fn bound_declares(program: &Program, caller: DefId, param: u32, name: SymbolId) -> bool {
    trait_method_of_bounds(program, caller, param, name).is_ok_and(|found| found.is_some())
}
