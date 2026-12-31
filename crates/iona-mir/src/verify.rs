//! The verifier: what makes a module a MIR module, before anything is emitted.
//!
//! It checks, per function and in time near-linear in its size:
//!
//! - **Dominance.** Every use of a value is dominated by its definition, and within one block
//!   the definition comes first. Dominance is an `O(1)` query on the dominator tree
//!   ([`crate::cfg`]).
//! - **Types.** Operands, results, block arguments and returned values have the types their
//!   operations give them. The type of a call or intrinsic result that was not written comes
//!   from its callee, and a written one must agree.
//! - **Arities and signatures.** Block-argument counts, call and tail-call arguments and results,
//!   intrinsic signatures, and the drop function of a `release`.
//! - **Frames.** A function's parameters, call windows and return values fit in the 256
//!   registers, with the registers the emitter reserves for itself.
//! - **Slot escape.** A pointer derived from one of the function's own stack slots is not passed
//!   by a `tail`, carried around a back-edge, or returned. The frame that holds the slot is gone
//!   or reused by then. The taint is a flow analysis over pointer values: it follows
//!   `ptr.add`, block arguments, and call and intrinsic results of pointer type that are given a
//!   tainted argument (a direct callee that returns no reference gives none). A load gives a
//!   tainted pointer only from a slot that a tainted pointer was stored into. The slot each
//!   pointer may point into is tracked per value, so the analysis stays conservative but precise.
//! - **Structure.** Every block is reachable, the entry block has no predecessors, and switch
//!   keys are distinct.
//!
//! The verifier takes the module by value because it fixes the types of results whose types a
//! callee gives. The verified form keeps the module and the control-flow facts the emitter
//! reads.

use crate::cfg::Cfg;
use crate::model::{
    BlockId, Callee, Effect, Function, Module, Op, SpanId, Target, Term, Ty, ValueId, inst_operands,
};

/// The class of a verification error. Each has a short name for tests and reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    Layout,
    Frame,
    Unreachable,
    EntryPredecessor,
    Slot,
    Dominance,
    Type,
    Arity,
    Signature,
    Const,
    Drop,
    ResultType,
    Switch,
    SlotEscape,
    Irreducible,
    Descriptor,
}

impl Code {
    /// The class's name.
    pub fn name(self) -> &'static str {
        match self {
            Code::Layout => "layout",
            Code::Frame => "frame",
            Code::Unreachable => "unreachable-block",
            Code::EntryPredecessor => "entry-predecessor",
            Code::Slot => "slot",
            Code::Dominance => "dominance",
            Code::Type => "type",
            Code::Arity => "arity",
            Code::Signature => "signature",
            Code::Const => "const",
            Code::Drop => "drop",
            Code::ResultType => "result-type",
            Code::Switch => "switch",
            Code::SlotEscape => "slot-escape",
            Code::Irreducible => "irreducible",
            Code::Descriptor => "descriptor",
        }
    }
}

/// A verification error: its class, the function, the span of the offending instruction when
/// the source has one, and a message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyError {
    pub code: Code,
    pub function: Option<u32>,
    pub span: Option<SpanId>,
    /// The byte offset in the source file where the span starts. Set by [`verify`].
    pub offset: Option<u32>,
    pub message: String,
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "[{}] {}", self.code.name(), self.message)
    }
}

impl std::error::Error for VerifyError {}

/// A verified module: the module itself (with the types of callee-typed results filled in), and
/// the control-flow facts of each function.
#[derive(Clone, Debug)]
pub struct Verified {
    pub module: Module,
    /// One entry per function, in the module's order.
    pub cfgs: Vec<Cfg>,
}

/// The signature of a function or intrinsic, as the checks use it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sig {
    params: Vec<Ty>,
    results: Vec<Ty>,
}

fn signatures(module: &Module) -> (Vec<Sig>, Vec<Sig>) {
    let functions = module
        .functions
        .iter()
        .map(|function| Sig {
            params: function
                .params()
                .iter()
                .map(|&v| function.values[v.ix()].ty)
                .collect(),
            results: function.results.clone(),
        })
        .collect();
    let intrinsics = module
        .intrinsics
        .iter()
        .map(|decl| Sig {
            params: decl.params.clone(),
            results: decl.results.clone(),
        })
        .collect();
    (functions, intrinsics)
}

/// Verifies a module. The module is consumed, and the verified form keeps it.
pub fn verify(mut module: Module) -> Result<Verified, VerifyError> {
    match check_module(&mut module) {
        Ok(cfgs) => Ok(Verified { module, cfgs }),
        Err(mut error) => {
            error.offset = error.span.map(|s| module.spans[s.ix()].start);
            Err(error)
        }
    }
}

fn check_module(module: &mut Module) -> Result<Vec<Cfg>, VerifyError> {
    check_layouts(module)?;
    check_descriptors(module)?;
    let (sigs, intrinsics) = signatures(module);
    for f in 0..module.functions.len() {
        fix_results(module, f, &sigs, &intrinsics)?;
    }
    let mut cfgs = Vec::with_capacity(module.functions.len());
    for f in 0..module.functions.len() {
        cfgs.push(check_function(module, f, &sigs, &intrinsics)?);
    }
    Ok(cfgs)
}

fn check_layouts(module: &Module) -> Result<(), VerifyError> {
    for layout in &module.layouts {
        let problem = if layout.align == 0 || !layout.align.is_power_of_two() {
            Some("the alignment is not a power of two")
        } else if layout
            .pointers
            .iter()
            .any(|&o| o % 8 != 0 || o + 8 > layout.size)
        {
            Some("a pointer word does not fit the object")
        } else {
            None
        };
        if let Some(problem) = problem {
            return Err(VerifyError {
                code: Code::Layout,
                function: None,
                span: None,
                offset: None,
                message: format!("layout `{}`: {problem}", module.name(layout.name)),
            });
        }
    }
    Ok(())
}

/// Checks that every layout, data type and type named by the type table or an entry exists.
fn check_descriptors(module: &Module) -> Result<(), VerifyError> {
    let fail = |message: String| VerifyError {
        code: Code::Descriptor,
        function: None,
        span: None,
        offset: None,
        message,
    };
    let check_ty = |ty: crate::model::DescTy| match ty {
        crate::model::DescTy::Data(id) if id as usize >= module.types.len() => {
            Err(fail(format!("type {id} is not in the module")))
        }
        _ => Ok(()),
    };
    for ty in &module.types {
        for ctor in &ty.constructors {
            if let Some(layout) = ctor.layout
                && layout.ix() >= module.layouts.len()
            {
                return Err(fail(format!(
                    "constructor `{}` names layout {}, which is not in the module",
                    module.name(ctor.name),
                    layout.0
                )));
            }
            for field in &ctor.fields {
                check_ty(field.ty)?;
            }
        }
    }
    for entry in &module.entries {
        if let Some(result) = entry.result {
            check_ty(result)?;
        }
    }
    Ok(())
}

/// Gives each call and intrinsic result its type from the callee, or checks a written type
/// against it, and checks the number of results.
fn fix_results(
    module: &mut Module,
    f: usize,
    sigs: &[Sig],
    intrinsics: &[Sig],
) -> Result<(), VerifyError> {
    let function = &mut module.functions[f];
    for i in 0..function.insts.len() {
        let inst = function.insts[i];
        let expected: Vec<Ty> = match inst.op {
            Op::Call {
                callee: Callee::Direct(g),
                ..
            } => sigs[g.ix()].results.clone(),
            Op::Intrinsic { id, .. } => intrinsics[id.ix()].results.clone(),
            Op::Call {
                callee: Callee::Indirect { sig, .. },
                ..
            } => function.sigs[sig.ix()].results.clone(),
            _ => continue,
        };
        let results = function.list(inst.results).to_vec();
        if results.len() != expected.len() {
            return Err(VerifyError {
                code: Code::Arity,
                function: Some(f as u32),
                span: inst.span,
                offset: None,
                message: format!(
                    "{} results are named, but the callee gives {}",
                    results.len(),
                    expected.len()
                ),
            });
        }
        for (v, ty) in results.iter().zip(expected) {
            let def = &mut function.values[v.ix()];
            if def.annotated && def.ty != ty {
                return Err(VerifyError {
                    code: Code::Type,
                    function: Some(f as u32),
                    span: inst.span,
                    offset: None,
                    message: format!(
                        "a result is written as {} but the callee gives {}",
                        def.ty.name(),
                        ty.name()
                    ),
                });
            }
            def.ty = ty;
        }
    }
    Ok(())
}

/// The per-function checks. Returns the function's control-flow facts.
struct Checker<'a> {
    module: &'a Module,
    func: &'a Function,
    f: u32,
    cfg: &'a Cfg,
    sigs: &'a [Sig],
    intrinsics: &'a [Sig],
    /// The block that defines each value, and its position in that block: 0 for a block
    /// parameter, and 1 + the instruction's index in the block for a result.
    def_block: Vec<u32>,
    def_pos: Vec<u32>,
}

/// The position of a use that is not an instruction, such as a terminator's operand.
const AT_TERMINATOR: u32 = u32::MAX;

impl<'a> Checker<'a> {
    fn err<T>(&self, code: Code, span: Option<SpanId>, message: String) -> Result<T, VerifyError> {
        Err(VerifyError {
            code,
            function: Some(self.f),
            span,
            offset: None,
            message,
        })
    }

    fn name(&self, v: ValueId) -> &str {
        self.module.name(self.func.values[v.ix()].name)
    }

    fn ty(&self, v: ValueId) -> Ty {
        self.func.values[v.ix()].ty
    }

    fn expect_ty(&self, v: ValueId, ty: Ty, span: Option<SpanId>) -> Result<(), VerifyError> {
        if self.ty(v) == ty {
            Ok(())
        } else {
            self.err(
                Code::Type,
                span,
                format!(
                    "`%{}` is {}, but {} is needed",
                    self.name(v),
                    self.ty(v).name(),
                    ty.name()
                ),
            )
        }
    }

    /// A use of `v` at position `pos` of block `block` must be dominated by its definition.
    fn use_at(
        &self,
        v: ValueId,
        block: BlockId,
        pos: u32,
        span: Option<SpanId>,
    ) -> Result<(), VerifyError> {
        let def = self.def_block[v.ix()];
        let ok = def != u32::MAX
            && self.cfg.dominates(BlockId(def), block)
            && (def != block.0 || self.def_pos[v.ix()] < pos);
        if ok {
            Ok(())
        } else {
            self.err(
                Code::Dominance,
                span,
                format!(
                    "`%{}` is used where its definition does not dominate",
                    self.name(v)
                ),
            )
        }
    }

    /// The arguments of a jump to a target, from `block`: their count, types and dominance.
    fn target(
        &self,
        target: &Target,
        block: BlockId,
        span: Option<SpanId>,
    ) -> Result<(), VerifyError> {
        let params = self.func.list(self.func.blocks[target.block.ix()].params);
        let args = self.func.list(target.args);
        if params.len() != args.len() {
            return self.err(
                Code::Arity,
                span,
                format!(
                    "a jump to a block with {} parameters passes {} values",
                    params.len(),
                    args.len()
                ),
            );
        }
        for (&arg, &param) in args.iter().zip(params) {
            self.use_at(arg, block, AT_TERMINATOR, span)?;
            self.expect_ty(arg, self.ty(param), span)?;
        }
        Ok(())
    }

    fn check_inst(&self, inst: &crate::model::Inst) -> Result<(), VerifyError> {
        let span = inst.span;
        let results = self.func.list(inst.results);
        let one_result = |expected: Ty| -> Result<(), VerifyError> {
            if results.len() != 1 {
                return self.err(Code::Arity, span, "one value is named".to_owned());
            }
            if self.ty(results[0]) == expected {
                Ok(())
            } else {
                self.err(
                    Code::Type,
                    span,
                    format!(
                        "`%{}` is {}, but the operation gives {}",
                        self.name(results[0]),
                        self.ty(results[0]).name(),
                        expected.name()
                    ),
                )
            }
        };
        match inst.op {
            Op::Const { ty, bits } => {
                if ty == Ty::Ptr && bits != 0 {
                    return self.err(
                        Code::Const,
                        span,
                        "a pointer constant must be null".to_owned(),
                    );
                }
                one_result(ty)
            }
            Op::FuncAddr(_) => one_result(Ty::I64),
            Op::Bin { op, a, b } => {
                self.expect_ty(a, op.operand_ty(), span)?;
                self.expect_ty(b, op.operand_ty(), span)?;
                one_result(op.result_ty())
            }
            Op::Ovf { a, b, .. } => {
                self.expect_ty(a, Ty::I64, span)?;
                self.expect_ty(b, Ty::I64, span)?;
                if results.len() != 2 {
                    return self.err(Code::Arity, span, "two values are named".to_owned());
                }
                self.expect_ty(results[0], Ty::I64, span)?;
                self.expect_ty(results[1], Ty::I64, span)
            }
            Op::Un { op, a } => {
                self.expect_ty(a, op.operand_ty(), span)?;
                one_result(op.result_ty())
            }
            Op::PtrAdd { p, n } => {
                self.expect_ty(p, Ty::Ptr, span)?;
                self.expect_ty(n, Ty::I64, span)?;
                one_result(Ty::Ptr)
            }
            Op::SlotAddr(_) => one_result(Ty::Ptr),
            Op::Alloc(_) => one_result(Ty::Ptr),
            Op::Load { width, base, .. } => {
                self.expect_ty(base, Ty::Ptr, span)?;
                if results.len() != 1 {
                    return self.err(Code::Arity, span, "one value is named".to_owned());
                }
                let ty = self.ty(results[0]);
                if width != crate::model::Width::W64 && ty != Ty::I64 {
                    return self.err(Code::Type, span, "a narrow load gives an i64".to_owned());
                }
                Ok(())
            }
            Op::Store {
                width, base, value, ..
            } => {
                self.expect_ty(base, Ty::Ptr, span)?;
                if width != crate::model::Width::W64 {
                    self.expect_ty(value, Ty::I64, span)?;
                }
                Ok(())
            }
            Op::Free(x) | Op::Retain(x) => self.expect_ty(x, Ty::Ptr, span),
            Op::Cow(x) | Op::Reuse { value: x, .. } => {
                self.expect_ty(x, Ty::Ptr, span)?;
                one_result(Ty::Ptr)
            }
            Op::Release { value, drop } => {
                self.expect_ty(value, Ty::Ptr, span)?;
                let sig = &self.sigs[drop.ix()];
                if sig.params != [Ty::Ptr] || !sig.results.is_empty() {
                    return self.err(
                        Code::Drop,
                        span,
                        format!(
                            "`{}` cannot drop an object: a drop takes one pointer and gives nothing",
                            self.module.name(self.module.functions[drop.ix()].name)
                        ),
                    );
                }
                Ok(())
            }
            Op::Call {
                callee,
                args,
                effect,
            } => {
                let _: Effect = effect;
                let args = self.func.list(args);
                match callee {
                    Callee::Direct(g) => {
                        let sig = &self.sigs[g.ix()];
                        self.check_call(args, &sig.params, &sig.results, results, span)
                    }
                    Callee::Indirect { value, sig } => {
                        self.expect_ty(value, Ty::I64, span)?;
                        let sig = &self.func.sigs[sig.ix()];
                        self.check_call(args, &sig.params, &sig.results, results, span)
                    }
                }
            }
            Op::Intrinsic { id, args } => {
                let sig = &self.intrinsics[id.ix()];
                self.check_args(self.func.list(args), &sig.params, span, "an intrinsic")?;
                if results.len() != sig.results.len() {
                    return self.err(
                        Code::Arity,
                        span,
                        format!(
                            "an intrinsic gives {} results, not {}",
                            sig.results.len(),
                            results.len()
                        ),
                    );
                }
                for (v, ty) in results.iter().zip(&sig.results) {
                    self.expect_ty(*v, *ty, span)?;
                }
                Ok(())
            }
            Op::PushProv { table, provider } => {
                if (table as usize) >= self.module.providers.len() {
                    return self.err(
                        Code::Type,
                        span,
                        "provider table index out of bounds".to_string(),
                    );
                }
                let _ = provider;
                if !results.is_empty() {
                    return self.err(
                        Code::Arity,
                        span,
                        "pushprov produces no results".to_string(),
                    );
                }
                Ok(())
            }
            Op::PopProv => {
                if !results.is_empty() {
                    return self.err(Code::Arity, span, "popprov produces no results".to_string());
                }
                Ok(())
            }
            Op::HostCall { .. } => {
                if results.len() != 1 {
                    return self.err(
                        Code::Arity,
                        span,
                        "hostcall produces one result".to_string(),
                    );
                }
                Ok(())
            }
            Op::MakeClosure { .. } => {
                if results.len() != 1 {
                    return self.err(Code::Arity, span, "mkclo produces one result".to_string());
                }
                Ok(())
            }
            Op::CallClo { .. } => {
                if results.len() != 1 {
                    return self.err(Code::Arity, span, "callclo produces one result".to_string());
                }
                Ok(())
            }
        }
    }

    /// A call's arguments against its parameters, and its results against its result types.
    fn check_call(
        &self,
        args: &[ValueId],
        params: &[Ty],
        rets: &[Ty],
        results: &[ValueId],
        span: Option<SpanId>,
    ) -> Result<(), VerifyError> {
        self.check_args(args, params, span, "a call")?;
        if results.len() != rets.len() {
            return self.err(
                Code::Arity,
                span,
                format!("a call gives {} results, not {}", rets.len(), results.len()),
            );
        }
        for (v, ty) in results.iter().zip(rets) {
            self.expect_ty(*v, *ty, span)?;
        }
        Ok(())
    }

    fn check_args(
        &self,
        args: &[ValueId],
        params: &[Ty],
        span: Option<SpanId>,
        what: &str,
    ) -> Result<(), VerifyError> {
        if args.len() != params.len() {
            return self.err(
                Code::Arity,
                span,
                format!(
                    "{what} takes {} arguments, not {}",
                    params.len(),
                    args.len()
                ),
            );
        }
        for (arg, ty) in args.iter().zip(params) {
            self.expect_ty(*arg, *ty, span)?;
        }
        Ok(())
    }

    fn check_term(&self, block: BlockId) -> Result<(), VerifyError> {
        let data = &self.func.blocks[block.ix()];
        let span = data.term_span;
        match data.term {
            Term::Jump(t) => self.target(&t, block, span),
            Term::Branch {
                cond,
                then,
                otherwise,
            } => {
                self.use_at(cond, block, AT_TERMINATOR, span)?;
                self.expect_ty(cond, Ty::I64, span)?;
                self.target(&then, block, span)?;
                self.target(&otherwise, block, span)
            }
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                self.use_at(sel, block, AT_TERMINATOR, span)?;
                self.expect_ty(sel, Ty::I64, span)?;
                let cases = &self.func.cases[cases.ix()];
                let mut keys: Vec<i64> = cases.iter().map(|c| c.key).collect();
                keys.sort_unstable();
                if keys.windows(2).any(|w| w[0] == w[1]) {
                    return self.err(Code::Switch, span, "a switch names a key twice".to_owned());
                }
                for case in cases {
                    self.target(&case.target, block, span)?;
                }
                self.target(&default, block, span)
            }
            Term::Return(values) => {
                let values = self.func.list(values);
                if values.len() != self.func.results.len() {
                    return self.err(
                        Code::Arity,
                        span,
                        format!(
                            "a return gives {} values, but the function gives {}",
                            values.len(),
                            self.func.results.len()
                        ),
                    );
                }
                for (&v, &ty) in values.iter().zip(&self.func.results) {
                    self.use_at(v, block, AT_TERMINATOR, span)?;
                    self.expect_ty(v, ty, span)?;
                }
                Ok(())
            }
            Term::Tail { callee, args } => {
                let args = self.func.list(args);
                for &v in args {
                    self.use_at(v, block, AT_TERMINATOR, span)?;
                }
                match callee {
                    Callee::Direct(g) => {
                        let sig = &self.sigs[g.ix()];
                        if sig.results != self.func.results {
                            return self.err(
                                Code::Signature,
                                span,
                                format!(
                                    "a tail call to `{}` must give the same results",
                                    self.module.name(self.module.functions[g.ix()].name)
                                ),
                            );
                        }
                        self.check_args(args, &sig.params, span, "a tail call")
                    }
                    Callee::Indirect { value, sig } => {
                        self.use_at(value, block, AT_TERMINATOR, span)?;
                        self.expect_ty(value, Ty::I64, span)?;
                        let sig = &self.func.sigs[sig.ix()];
                        if sig.results != self.func.results {
                            return self.err(
                                Code::Signature,
                                span,
                                "an indirect tail call must give the function's results".to_owned(),
                            );
                        }
                        self.check_args(args, &sig.params, span, "a tail call")
                    }
                }
            }
            Term::Unreachable => Ok(()),
        }
    }
}

/// Checks one function and returns its control-flow facts.
fn check_function(
    module: &Module,
    f: usize,
    sigs: &[Sig],
    intrinsics: &[Sig],
) -> Result<Cfg, VerifyError> {
    let func = &module.functions[f];
    let fid = f as u32;
    let fail = |code: Code, span: Option<SpanId>, message: String| VerifyError {
        code,
        function: Some(fid),
        span,
        offset: None,
        message,
    };
    if func.blocks.is_empty() {
        return Err(fail(
            Code::Frame,
            None,
            "a function has no blocks".to_owned(),
        ));
    }

    // The frame: the parameters, then the scratch registers, then the widest window any
    // instruction or terminator needs, must fit in the frame's registers. The front end checks
    // this for every accepted program, so a failure here is a compiler bug.
    let params = func.params().len();
    let mut window = func.results.len();
    for inst in &func.insts {
        window = window.max(inst.window_width());
    }
    for block in &func.blocks {
        match block.term {
            Term::Return(values) => window = window.max(values.count()),
            Term::Tail { args, .. } => window = window.max(args.count()),
            _ => {}
        }
    }
    if !iona_base::limits::frame_fits(params, window) {
        return Err(fail(
            Code::Frame,
            None,
            format!(
                "the function needs {} registers, and only {} are available",
                params + iona_base::limits::SCRATCH_REGISTERS + window.max(1),
                iona_base::limits::FRAME_REGISTERS
            ),
        ));
    }

    for slot in &func.slots {
        if slot.align == 0 || !slot.align.is_power_of_two() {
            return Err(fail(
                Code::Slot,
                None,
                format!(
                    "slot `${}` has an alignment that is not a power of two",
                    module.name(slot.name)
                ),
            ));
        }
    }

    let cfg = Cfg::build(func);
    for (b, block) in func.blocks.iter().enumerate() {
        if !cfg.reachable(BlockId(b as u32)) {
            return Err(fail(
                Code::Unreachable,
                block.term_span,
                format!(
                    "block `^{}` cannot be reached from the entry",
                    module.name(block.name)
                ),
            ));
        }
    }
    if let Some(source) = cfg.loops.irreducible_edge {
        return Err(fail(
            Code::Irreducible,
            func.blocks[source.ix()].term_span,
            "the control flow is irreducible: a loop has more than one entry".to_owned(),
        ));
    }
    if !cfg.preds_of(BlockId(0)).is_empty() {
        return Err(fail(
            Code::EntryPredecessor,
            func.blocks[0].term_span,
            "the entry block cannot be the target of a jump".to_owned(),
        ));
    }

    // Definitions: the block and position of every value.
    let nvals = func.values.len();
    let mut def_block = vec![u32::MAX; nvals];
    let mut def_pos = vec![0u32; nvals];
    for (b, block) in func.blocks.iter().enumerate() {
        for &p in func.list(block.params) {
            def_block[p.ix()] = b as u32;
            def_pos[p.ix()] = 0;
        }
        for (k, inst) in func.block_insts(BlockId(b as u32)).iter().enumerate() {
            for &r in func.list(inst.results) {
                def_block[r.ix()] = b as u32;
                def_pos[r.ix()] = 1 + k as u32;
            }
        }
    }

    let checker = Checker {
        module,
        func,
        f: fid,
        cfg: &cfg,
        sigs,
        intrinsics,
        def_block,
        def_pos,
    };
    let mut ops = Vec::new();
    for b in 0..func.blocks.len() {
        let block_id = BlockId(b as u32);
        for (k, inst) in func.block_insts(block_id).iter().enumerate() {
            ops.clear();
            inst_operands(func, &inst.op, &mut ops);
            for &v in &ops {
                checker.use_at(v, block_id, 1 + k as u32, inst.span)?;
            }
            checker.check_inst(inst)?;
        }
        checker.check_term(block_id)?;
    }

    check_escape(&checker, &cfg)?;
    Ok(cfg)
}

/// The slot-escape analysis. See the module documentation.
///
/// A pointer derived from one of the function's own slots is tainted. The taint flows through
/// `ptr.add`, block arguments, and the pointer results of an intrinsic or of a call that is given a
/// tainted argument, unless the direct callee returns no reference ([`Function::borrows`]). A load
/// gives a tainted pointer only from a slot that a tainted pointer was stored into: until then the
/// slot holds none. A tainted pointer may be stored only into a tainted address, which is a slot. It may not be returned, passed by a
/// tail call, or carried around a back edge, because the frame that holds the slot is gone or
/// reused by then.
/// The origin of a pointer that points into no slot: a heap pointer.
const ORIGIN_NONE: u32 = u32::MAX;
/// The origin of a pointer that may point into any slot of the function.
const ORIGIN_ANY: u32 = u32::MAX - 1;

/// The origin of a value that can point where either origin points.
fn merge_origin(a: u32, b: u32) -> u32 {
    if a == ORIGIN_NONE || a == b {
        b
    } else if b == ORIGIN_NONE {
        a
    } else {
        ORIGIN_ANY
    }
}

/// The origin of a pointer loaded from memory addressed by a value of the given origin: a loaded
/// pointer may be any pointer the memory holds, so a slot-derived one may point into any slot.
fn loaded_origin(base: u32) -> u32 {
    if base == ORIGIN_NONE {
        ORIGIN_NONE
    } else {
        ORIGIN_ANY
    }
}

fn check_escape(checker: &Checker<'_>, cfg: &Cfg) -> Result<(), VerifyError> {
    let func = checker.func;
    let nvals = func.values.len();
    let fail = |span: Option<SpanId>, message: String| VerifyError {
        code: Code::SlotEscape,
        function: Some(checker.f),
        span,
        offset: None,
        message,
    };

    // The flow edges: `(from, to, through_load)`. A load's edge is followed only once the
    // function stores a tainted pointer.
    let mut edges: Vec<(u32, u32, bool)> = Vec::new();
    // Each slot address, with its slot.
    let mut sources: Vec<(u32, u32)> = Vec::new();
    let ptr_result =
        |edges: &mut Vec<(u32, u32, bool)>, from: ValueId, result: ValueId, load: bool| {
            if func.values[result.ix()].ty == Ty::Ptr {
                edges.push((from.0, result.0, load));
            }
        };
    for inst in &func.insts {
        let results = func.list(inst.results);
        match inst.op {
            Op::SlotAddr(slot) => sources.extend(results.iter().map(|v| (v.0, slot.0))),
            Op::PtrAdd { p, .. } => ptr_result(&mut edges, p, results[0], false),
            Op::Load { base, .. } => {
                for &r in results {
                    ptr_result(&mut edges, base, r, true);
                }
            }
            // A direct callee that returns no reference returns nothing derived from its arguments.
            Op::Call {
                callee: Callee::Direct(g),
                ..
            } if !checker.module.functions[g.ix()].borrows => {}
            Op::Call { args, .. } | Op::Intrinsic { args, .. } => {
                for &a in func.list(args) {
                    for &r in results {
                        ptr_result(&mut edges, a, r, false);
                    }
                }
            }
            _ => {}
        }
    }
    for block in &func.blocks {
        let mut pass = |target: &Target| {
            let params = func.list(func.blocks[target.block.ix()].params);
            for (&arg, &param) in func.list(target.args).iter().zip(params) {
                edges.push((arg.0, param.0, false));
            }
        };
        match block.term {
            Term::Jump(t) => pass(&t),
            Term::Branch {
                then, otherwise, ..
            } => {
                pass(&then);
                pass(&otherwise);
            }
            Term::Switch { cases, default, .. } => {
                for case in &func.cases[cases.ix()] {
                    pass(&case.target);
                }
                pass(&default);
            }
            _ => {}
        }
    }

    // Compressed adjacency from each value.
    let mut start = vec![0u32; nvals + 1];
    for &(from, _, _) in &edges {
        start[from as usize + 1] += 1;
    }
    for i in 0..nvals {
        start[i + 1] += start[i];
    }
    let mut fill = start.clone();
    let mut adjacent = vec![(0u32, false); edges.len()];
    for &(from, to, load) in &edges {
        adjacent[fill[from as usize] as usize] = (to, load);
        fill[from as usize] += 1;
    }

    // Where each pointer value points: into one slot, into some slot, or nowhere (a heap pointer).
    // A value that can point into two slots points into some slot, and so does a loaded pointer.
    let mut origin = vec![ORIGIN_NONE; nvals];
    let mut work: Vec<u32> = Vec::new();
    for &(v, slot) in &sources {
        origin[v as usize] = merge_origin(origin[v as usize], slot);
        work.push(v);
    }
    while let Some(v) = work.pop() {
        let from = origin[v as usize];
        for &(to, load) in &adjacent[start[v as usize] as usize..start[v as usize + 1] as usize] {
            let arriving = if load { loaded_origin(from) } else { from };
            let merged = merge_origin(origin[to as usize], arriving);
            if merged != origin[to as usize] {
                origin[to as usize] = merged;
                work.push(to);
            }
        }
    }

    // One worklist over the values. A slot is held once a tainted pointer is stored into it, and a
    // store into a pointer of unknown slot holds every slot. A load gives a tainted pointer only
    // from a held slot: a load whose slot is not held yet waits in that slot's list, and is
    // released when the slot becomes held. The list at index `nslots` holds the loads through a
    // pointer of unknown slot, which are released once any slot is held. Each value is tainted
    // once, each edge is followed once, and each waiting load is released once: linear.
    let nslots = func.slots.len();
    let any_list = nslots;
    let mut stores_of: Vec<Vec<u32>> = vec![Vec::new(); nvals];
    for inst in &func.insts {
        if let Op::Store { base, value, .. } = inst.op {
            stores_of[value.ix()].push(base.0);
        }
    }
    let mut tainted = vec![false; nvals];
    let mut held = vec![false; nslots];
    let (mut all_held, mut any_held) = (false, false);
    let mut waiting: Vec<Vec<u32>> = vec![Vec::new(); nslots + 1];
    let mut work: Vec<u32> = Vec::new();
    fn mark(tainted: &mut [bool], work: &mut Vec<u32>, value: u32) {
        if !tainted[value as usize] {
            tainted[value as usize] = true;
            work.push(value);
        }
    }
    for &(v, _) in &sources {
        mark(&mut tainted, &mut work, v);
    }
    while let Some(v) = work.pop() {
        for &base in &stores_of[v as usize] {
            match origin[base as usize] {
                ORIGIN_NONE => {}
                ORIGIN_ANY if !all_held => {
                    all_held = true;
                    any_held = true;
                    for list in &mut waiting {
                        for to in std::mem::take(list) {
                            mark(&mut tainted, &mut work, to);
                        }
                    }
                }
                ORIGIN_ANY => {}
                slot if !held[slot as usize] && !all_held => {
                    held[slot as usize] = true;
                    let mut released = std::mem::take(&mut waiting[slot as usize]);
                    if !any_held {
                        any_held = true;
                        released.extend(std::mem::take(&mut waiting[any_list]));
                    }
                    for to in released {
                        mark(&mut tainted, &mut work, to);
                    }
                }
                _ => {}
            }
        }
        let from = origin[v as usize];
        for &(to, load) in &adjacent[start[v as usize] as usize..start[v as usize + 1] as usize] {
            if !load {
                mark(&mut tainted, &mut work, to);
                continue;
            }
            let open = match from {
                ORIGIN_NONE => continue,
                ORIGIN_ANY => all_held || any_held,
                slot => all_held || held[slot as usize],
            };
            if open {
                mark(&mut tainted, &mut work, to);
            } else {
                let list = if from == ORIGIN_ANY {
                    any_list
                } else {
                    from as usize
                };
                waiting[list].push(to);
            }
        }
    }

    for inst in &func.insts {
        if let Op::Store { base, value, .. } = inst.op
            && tainted[value.ix()]
            && !tainted[base.ix()]
        {
            return Err(fail(
                inst.span,
                "a slot pointer is stored outside the function's slots".to_owned(),
            ));
        }
    }
    for (b, block) in func.blocks.iter().enumerate() {
        let block_id = BlockId(b as u32);
        let span = block.term_span;
        let targets_of = |term: &Term| -> Vec<Target> {
            match term {
                Term::Jump(t) => vec![*t],
                Term::Branch {
                    then, otherwise, ..
                } => vec![*then, *otherwise],
                Term::Switch { cases, default, .. } => {
                    let mut out: Vec<Target> =
                        func.cases[cases.ix()].iter().map(|c| c.target).collect();
                    out.push(*default);
                    out
                }
                _ => Vec::new(),
            }
        };
        for target in targets_of(&block.term) {
            if !cfg.dominates(target.block, block_id) {
                continue;
            }
            // A back edge: the loop's parameters must not carry a slot pointer around it.
            if func.list(target.args).iter().any(|a| tainted[a.ix()]) {
                return Err(fail(
                    span,
                    "a slot pointer is carried around a loop, which reuses the slot".to_owned(),
                ));
            }
        }
        match block.term {
            Term::Tail { args, .. } => {
                if func.list(args).iter().any(|v| tainted[v.ix()]) {
                    return Err(fail(
                        span,
                        "a tail call passes a pointer into the function's own slots".to_owned(),
                    ));
                }
            }
            Term::Return(values) if func.list(values).iter().any(|v| tainted[v.ix()]) => {
                return Err(fail(
                    span,
                    "the function returns a pointer into its own slots".to_owned(),
                ));
            }
            _ => {}
        }
    }
    Ok(())
}
