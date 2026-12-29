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

use iona_core::{Body, DefId, DefKind, Kind, Lang, PIPED_SEQ, Program, SymbolId, Ty, UseMode};

use crate::vars::{Term, Var};

use crate::{BodyVars, GroupUse, Instance, Member, State, decl};

pub(crate) mod call;
mod choice;
mod expect;
mod finish;
mod member;
mod pattern;
mod projection;

pub(crate) use call::CALL_WAIT;
use choice::*;
use expect::*;
pub(crate) use finish::finish;
use member::*;
use pattern::*;

/// A use of a definition, instantiated: the variables of its parameters and result at this use.
pub(crate) struct Inst {
    pub params: Vec<Var>,
    pub ret: Var,
}

/// Checks the body of a function, which is `def`, and records its variables under `slot`.
///
/// The expectations flow down from the root, except through the arguments of a method call: their
/// types are the method's parameters, which are known only once the receiver is typed. Those
/// subtrees are skipped here and swept when the forward pass reaches the receiver's end, in
/// [`Frame::range`].
pub(crate) fn body(st: &mut State, program: &Program, body: &mut Body, def: DefId, slot: u32) {
    st.module = body.module;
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
    let mut frame = Frame::new(n, slot);
    if n > 0 {
        frame.exp[n - 1] = Some(sig.ret);
    }
    // The value of an early exit is the function's result, so its constructor is expected to be it:
    // that is how an error of `?` meets the union in the result's error position.
    for i in 0..n {
        if body.kind[i] == Kind::Exit {
            frame.exp[body.children(i)[0]] = Some(sig.ret);
        } else if body.kind[i] == Kind::For {
            let kids = body.children(i);
            let local = body.payload[i] as usize;
            let int_v = st.vars.with_term(Term::Int);
            let unit_v = unit_var(st, program);
            if local < locals.len() {
                locals[local] = Some(int_v);
            }
            frame.exp[kids[0]] = Some(int_v);
            frame.exp[kids[1]] = Some(int_v);
            frame.exp[kids[2]] = Some(unit_v);
        }
    }
    // The arguments widened to a union, as (node, the union's variable), in node order.
    let mut widen: Vec<(u32, Var)> = Vec::new();
    // The constructors of early exits: the error of a `?` is widened at them.
    let mut exit_ctor = vec![false; n];
    for i in 0..n {
        if body.kind[i] == Kind::Exit {
            exit_ctor[body.children(i)[0]] = true;
        }
    }

    // The method calls of the body: each one's arguments start after its receiver, so the node
    // after the receiver is where the call is resolved.
    let mut call_at: Vec<Option<usize>> = vec![None; n];
    let mut resolve_at: Vec<Option<usize>> = vec![None; n];
    for i in 0..n {
        if matches!(body.kind[i], Kind::Method | Kind::PipeName) {
            let index = st.calls.len();
            let caller = call::Caller {
                slot,
                def,
                arity: body.param_count,
            };
            st.calls.push(call::pending(program, body, caller, i, &tv));
            call_at[i] = Some(index);
            let start = body.children(i)[0] + 1;
            resolve_at[start] = Some(index);
            frame.args_start[i] = start as u32;
        }
    }
    frame.range(st, program, body, &tv, 0, n);

    // The types, in evaluation order.
    for i in 0..n {
        if let Some(index) = resolve_at[i] {
            if call::start(st, program, index) {
                for (node, param) in call::expected_args(st, index) {
                    frame.exp[node as usize] = Some(param);
                }
            }
            let end = st.calls[index].node as usize;
            frame.range(st, program, body, &tv, i, end);
        }
        if frame.is_pat[i] {
            if frame.pat_root[i] {
                let expect = frame.exp[i].unwrap_or_else(|| st.vars.new_var());
                check_pattern(
                    st,
                    program,
                    body,
                    &tv,
                    &mut locals,
                    i,
                    expect,
                    &mut frame.insts,
                );
            }
        } else if let Some(index) = call_at[i] {
            call::close(st, program, index);
        } else if body.kind[i] == Kind::Exit {
            // The value of an early exit is the function's result, so it is checked against the
            // declared result. The exit itself has no type of its own: its match gives it one.
            let value = body.children(i)[0];
            expect_value(
                st,
                program,
                tv[value],
                sig.ret,
                body.origin[value],
                Some((sig.ret_span, "the result type is declared here")),
                Some(
                    "`?` returns its error from the function, so the function must return a `Result` whose error type holds that error"
                        .to_string(),
                ),
            );
            drain(st, program);
        } else {
            forward(
                st,
                program,
                body,
                def,
                slot,
                &mut tv,
                &mut locals,
                frame.exp[i],
                i,
                &frame.calls,
                &mut widen,
                exit_ctor[i],
            );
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
    st.bodies[slot as usize] = Some(BodyVars {
        nodes: tv,
        insts: frame.insts,
        widen,
    });
}

/// The side tables of one body's backward pass, which its ranges share.
struct Frame {
    slot: u32,
    exp: Vec<Option<Var>>,
    is_pat: Vec<bool>,
    pat_root: Vec<bool>,
    calls: Vec<Option<Inst>>,
    insts: Vec<Instance>,
    /// For each method call or pipe stage, the first node of its arguments; `u32::MAX` otherwise.
    args_start: Vec<u32>,
}

impl Frame {
    fn new(n: usize, slot: u32) -> Self {
        Frame {
            slot,
            exp: vec![None; n],
            is_pat: vec![false; n],
            pat_root: vec![false; n],
            calls: (0..n).map(|_| None).collect(),
            insts: Vec::new(),
            args_start: vec![u32::MAX; n],
        }
    }

    /// The expectations of the nodes in `lo..hi`, from the root of the range down. A method call's
    /// arguments are skipped: they are swept when the call is resolved.
    fn range(
        &mut self,
        st: &mut State,
        program: &Program,
        body: &mut Body,
        tv: &[Var],
        lo: usize,
        hi: usize,
    ) {
        let mut i = hi;
        while i > lo {
            i -= 1;
            if self.is_pat[i] {
                continue;
            }
            if self.args_start[i] != u32::MAX {
                i = self.args_start[i] as usize;
                continue;
            }
            self.node(st, program, body, tv, i);
        }
    }

    /// The expectation one node gives its children, from the node's own type.
    fn node(&mut self, st: &mut State, program: &Program, body: &mut Body, tv: &[Var], i: usize) {
        match body.kind[i] {
            Kind::Let => {
                let kids = body.children(i);
                let (value, pattern, rest) = (kids[1], kids[2], kids[3]);
                mark_pattern(body, pattern, &mut self.is_pat, &mut self.pat_root);
                self.exp[value] = annotation(st, program, body, pattern);
                self.exp[pattern] = Some(tv[value]);
                self.exp[rest] = self.exp[i];
            }
            Kind::Match => {
                let kids = body.children(i);
                let scrutinee = kids[0];
                for &arm in &kids[1..] {
                    let parts = body.children(arm);
                    let (pattern, arm_body) = (parts[1], parts[2]);
                    mark_pattern(body, pattern, &mut self.is_pat, &mut self.pat_root);
                    self.exp[pattern] = Some(tv[scrutinee]);
                    self.exp[arm_body] = self.exp[i];
                }
            }
            Kind::Seq => {
                let kids = body.children(i);
                self.exp[kids[1]] = self.exp[i];
            }
            Kind::Call | Kind::Construct => {
                let slot = self.slot;
                instantiate_call(
                    st,
                    program,
                    body,
                    slot,
                    i,
                    &mut self.calls,
                    &mut self.exp,
                    &mut self.insts,
                );
                // A constructor expected to be an error union (`Err` in `Result[T, A | B]`) has its
                // result known before its fields are read, so an error of a member meets the union.
                if body.kind[i] == Kind::Construct
                    && let Some(expected) = self.exp[i]
                    && let Some(inst) = self.calls[i].as_ref()
                    && let Some((_, args)) = st.vars.spine(expected)
                    && args
                        .iter()
                        .any(|&arg| matches!(st.vars.term(arg), Some(Term::Union(_))))
                {
                    st.vars.unify(inst.ret, expected, true);
                }
            }
            Kind::CtorChoice => {
                resolve_choice(st, program, body, i, self.exp[i]);
                if body.kind[i] == Kind::Construct {
                    let slot = self.slot;
                    instantiate_call(
                        st,
                        program,
                        body,
                        slot,
                        i,
                        &mut self.calls,
                        &mut self.exp,
                        &mut self.insts,
                    );
                }
            }
            _ => {}
        }
    }
}

/// Instantiates a use of a function or a constructor: fresh variables for its type parameters, and
/// the parameters and result instantiated with them. The parameters' types are the expectations of
/// the arguments. A use of a generic member of the caller's own recursive group is recorded, since
/// the group uses its members at its own parameters only.
#[allow(clippy::too_many_arguments)]
fn instantiate_call(
    st: &mut State,
    program: &Program,
    body: &Body,
    slot: u32,
    i: usize,
    calls: &mut [Option<Inst>],
    exp: &mut [Option<Var>],
    insts: &mut Vec<Instance>,
) {
    let callee = DefId::new(body.payload[i] as usize);
    let Some(sig) = st.sigs[callee.index()].clone() else {
        return;
    };
    let arity = program.defs[callee.index()].arity();
    let span = body.origin[i];
    let args: Vec<Var> = (0..arity).map(|_| st.vars.new_var()).collect();
    let callee_slot = st.slot_of[callee.index()];
    let in_group = callee_slot != u32::MAX
        && st.component[callee_slot as usize] == st.component[slot as usize];
    if arity > 0 && in_group && st.vars.term(sig.ret).is_none() {
        let name = program.defs[callee.index()].name.clone();
        st.diags.push(
            Diagnostic::new(
                Code::TypeAnnotationNeeded,
                format!(
                    "the result type of `{name}` is not known where its recursive group uses it"
                ),
            )
            .with_primary(span, "this use needs the result type")
            .with_help(format!(
                "write the result type of `{name}`, such as `-> Int`"
            )),
        );
    }
    let params: Vec<Var> = sig
        .params
        .iter()
        .map(|&param| st.vars.instantiate(param, &args))
        .collect();
    let ret = st.vars.instantiate(sig.ret, &args);
    if arity > 0 {
        insts.push(Instance {
            node: i as u32,
            args: args.clone(),
            callee,
            span,
        });
        if in_group {
            st.group_uses.push(GroupUse {
                args: args.clone(),
                callee,
                span,
                caller_arity: body.param_count,
            });
        }
    }
    for (&kid, &param) in body.children(i).iter().zip(&params) {
        exp[kid] = Some(param);
    }
    calls[i] = Some(Inst { params, ret });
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
    def: DefId,
    slot: u32,
    tv: &mut [Var],
    locals: &mut [Option<Var>],
    expect: Option<Var>,
    i: usize,
    calls: &[Option<Inst>],
    widen: &mut Vec<(u32, Var)>,
    at_exit: bool,
) {
    let kids = body.children(i);
    let span = body.origin[i];
    match body.kind[i] {
        Kind::Lit => {
            // An integer literal is a `Byte` where a `Byte` is expected and its value fits in 8 bits.
            // Otherwise it is an `Int`, so a value out of the byte range fails the expectation as any
            // other `Int` does: a literal is never truncated to a byte.
            let value = body.literals[body.payload[i] as usize];
            let expected_byte = match (expect, program.lang.get(Lang::Byte)) {
                (Some(e), Some(byte)) => {
                    matches!(st.vars.term(e), Some(Term::Data(d)) if d == byte)
                        && (0..=255).contains(&value)
                }
                _ => false,
            };
            let expected_nonzero = match (expect, program.lang.get(Lang::NonZeroInt)) {
                (Some(e), Some(nz)) => {
                    matches!(st.vars.term(e), Some(Term::Data(d)) if d == nz) && value != 0
                }
                _ => false,
            };
            if let (true, Some(e)) = (expected_byte || expected_nonzero, expect) {
                st.vars.unify(tv[i], e, false);
            } else {
                let int = st.vars.with_term(Term::Int);
                st.vars.unify(tv[i], int, false);
            }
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
            let call = st
                .method_names
                .contains(&SymbolId::new(body.payload[i] as usize))
                .then(|| {
                    call::member(
                        st,
                        body,
                        call::Caller {
                            slot,
                            def,
                            arity: body.param_count,
                        },
                        i,
                        tv[kids[0]],
                        result,
                    )
                });
            st.members.push(Member {
                body: slot,
                node: i as u32,
                symbol: body.payload[i],
                base: tv[kids[0]],
                result,
                span,
                field: None,
                done: false,
                call,
            });
            try_member(st, program, index);
            if let Some(mode) = mode {
                let out = occurrence(st, mode, result, result, true);
                st.vars.unify(tv[i], out, false);
            }
        }
        // A method call or a pipe stage that may name one is resolved and checked by its
        // [`call`], which the body's loop reaches instead of this arm.
        Kind::Method | Kind::PipeName => {}
        Kind::Call | Kind::Construct => {
            let callee = DefId::new(body.payload[i] as usize);
            let Some(callee_sig) = st.sigs[callee.index()].clone() else {
                return;
            };
            let Some(inst) = calls[i].as_ref() else {
                return;
            };
            let widened = if body.kind[i] == Kind::Construct {
                widened_ctor(st, program, expect, callee)
            } else {
                None
            };
            let secondary_label = if body.kind[i] == Kind::Call {
                "the parameter is declared here"
            } else {
                "the field is declared here"
            };
            for (k, &kid) in kids.iter().enumerate() {
                if let (Some(&param), Some(&at)) =
                    (inst.params.get(k), callee_sig.param_spans.get(k))
                {
                    // The error of a `?` is widened to the union it is returned as.
                    if widens_to(st, program, tv[kid], param, at_exit) {
                        widen.push((kid as u32, param));
                        continue;
                    }
                    // A field of a constructor keeps a reference it is given: a view or edit parameter
                    // in a field's position is a reference use, and the sum that holds it is checked
                    // where it is used. A call's argument of a value parameter reads through it.
                    // A field the context gives a reference keeps the reference it is given: a view or
                    // edit parameter in that position is a reference use. Elsewhere it is read.
                    if body.kind[i] == Kind::Construct
                        && let Some(expected) = expect
                        && field_is_reference(st, program, callee, k, expected)
                    {
                        expect_type(
                            st,
                            program,
                            tv[kid],
                            param,
                            body.origin[kid],
                            Some((at, secondary_label)),
                            true,
                            None,
                        );
                    } else {
                        expect_value(
                            st,
                            program,
                            tv[kid],
                            param,
                            body.origin[kid],
                            Some((at, secondary_label)),
                            None,
                        );
                    }
                }
            }
            // A constructor written where a union is expected is one of the union's members, widened
            // to it: its node has the union as its type, and lowering performs the widening.
            match widened {
                Some(union) => {
                    st.vars.unify(tv[i], union, false);
                    widen.push((i as u32, union));
                }
                None => {
                    st.vars.unify(tv[i], inst.ret, false);
                }
            }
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
                expect_value(st, program, tv[arm_body], result, at, secondary, None);
            }
        }
        // Checked against the function's result in [`body`], which has the result type.
        Kind::Exit => {}
        Kind::For => {
            let int_v = st.vars.with_term(Term::Int);
            let unit_v = unit_var(st, program);
            expect_type(
                st,
                program,
                tv[kids[0]],
                int_v,
                body.origin[kids[0]],
                None,
                false,
                Some("the start of a range must have type `Int`".to_string()),
            );
            expect_type(
                st,
                program,
                tv[kids[1]],
                int_v,
                body.origin[kids[1]],
                None,
                false,
                Some("the end of a range must have type `Int`".to_string()),
            );
            expect_type(
                st,
                program,
                tv[kids[2]],
                unit_v,
                body.origin[kids[2]],
                None,
                false,
                Some("the body of a `for` loop must have type `()`".to_string()),
            );
            st.vars.unify(tv[i], unit_v, false);
        }
        Kind::With => {
            st.vars.unify(tv[i], tv[kids[1]], false);
        }
        Kind::FnRef => {
            let target = DefId::new(body.payload[i] as usize);
            let Some(sig) = st.sigs.get(target.index()).and_then(|s| s.clone()) else {
                let error = st.vars.with_term(Term::Err);
                st.vars.unify(tv[i], error, false);
                return;
            };
            let tdef = &program.defs[target.index()];
            let (params, ret) = if tdef.params.is_empty() {
                (sig.params, sig.ret)
            } else {
                let fresh: Vec<Var> = (0..tdef.params.len()).map(|_| st.vars.new_var()).collect();
                let params = sig
                    .params
                    .iter()
                    .map(|&p| st.vars.instantiate(p, &fresh))
                    .collect();
                let ret = st.vars.instantiate(sig.ret, &fresh);
                (params, ret)
            };
            // Koka-style open function-value instantiation: closed `! {ℓ̄}` becomes `{ℓ̄ | ?e}`.
            let closed_atoms = match &tdef.effects.declared {
                iona_core::Declared::Written(row) => row.atoms().to_vec(),
                iona_core::Declared::Empty => tdef.effects.row.atoms().to_vec(),
                iona_core::Declared::Inferred => tdef.effects.row.atoms().to_vec(),
            };
            let (row, _tail) = st.vars.rows.open(closed_atoms);
            let fn_var = st.vars.fn_term(crate::vars::FnTerm {
                params,
                ret,
                row,
                once: false,
                partial: tdef.partial,
            });
            expect_type(
                st,
                program,
                tv[i],
                fn_var,
                span,
                None,
                false,
                Some("this function value has a different type or effect row than expected".into()),
            );
        }
        Kind::Closure => {
            let target = DefId::new(body.payload[i] as usize);
            let Some(sig) = st.sigs.get(target.index()).and_then(|s| s.clone()) else {
                let error = st.vars.with_term(Term::Err);
                st.vars.unify(tv[i], error, false);
                return;
            };
            let cap_count = kids.len();
            let explicit_count = sig.params.len().saturating_sub(cap_count);
            for (c, &cap_node) in kids.iter().enumerate() {
                if let Some(&cap_param) = sig.params.get(explicit_count + c) {
                    st.vars.unify(tv[cap_node], cap_param, true);
                }
            }
            let explicit_params = sig.params[..explicit_count].to_vec();
            let (row, _tail) = st.vars.rows.open(Vec::new());
            let fn_var = st.vars.fn_term(crate::vars::FnTerm {
                params: explicit_params,
                ret: sig.ret,
                row,
                once: false,
                partial: program.defs[target.index()].partial,
            });
            expect_type(
                st,
                program,
                tv[i],
                fn_var,
                span,
                None,
                false,
                Some("this closure has a different type or effect row than expected".into()),
            );
        }
        Kind::CallValue => {
            let callee_node = kids[0];
            let arg_nodes = &kids[1..];
            let (once, partial) = match st.vars.term(tv[callee_node]) {
                Some(Term::Fn(id)) => {
                    let ft = st.vars.get_fn(id);
                    (ft.once, ft.partial)
                }
                _ => (false, false),
            };
            let (row, _tail) = st.vars.rows.open(Vec::new());
            let expected_fn = st.vars.fn_term(crate::vars::FnTerm {
                params: arg_nodes.iter().map(|&a| tv[a]).collect(),
                ret: tv[i],
                row,
                once,
                partial,
            });
            expect_type(
                st,
                program,
                tv[callee_node],
                expected_fn,
                span,
                None,
                false,
                Some("expected a function value with matching arguments and result".into()),
            );
        }
        Kind::Field | Kind::PVar | Kind::PLit | Kind::PCtor | Kind::PCtorChoice => {
            // Patterns are checked from their roots, and a field read is produced here, so these
            // are not reached from the input.
            let error = st.vars.with_term(Term::Err);
            st.vars.unify(tv[i], error, false);
        }
    }
}

/// Whether field `k` of constructor `ctor` has a type the context gives as a reference: its declared
/// type is a type parameter, and the expected type applies the constructor's data type to a
/// reference at that parameter's position. Only the expected type is read; nothing is unified, so a
/// failed comparison leaves no binding behind.
fn field_is_reference(
    st: &mut State,
    program: &Program,
    ctor: DefId,
    k: usize,
    expected: Var,
) -> bool {
    let DefKind::Ctor { data, fields, .. } = &program.defs[ctor.index()].kind else {
        return false;
    };
    let Some(field_ty) = fields.get(k).and_then(|f| f.ty) else {
        return false;
    };
    let Ty::Param { index, .. } = program.types.get(field_ty) else {
        return false;
    };
    let mut args = Vec::new();
    let mut current = expected;
    loop {
        match st.vars.term(current) {
            Some(Term::Apply(head, arg)) => {
                args.push(arg);
                current = head;
            }
            Some(Term::Data(d)) if d == *data => break,
            _ => return false,
        }
    }
    args.reverse();
    args.get(index as usize)
        .is_some_and(|&arg| matches!(st.vars.term(arg), Some(Term::Ref(..))))
}
