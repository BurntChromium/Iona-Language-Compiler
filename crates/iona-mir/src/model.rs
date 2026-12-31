//! The data model of MIR: a module of functions, each a flat set of arrays.
//!
//! Nothing is boxed. A function's blocks, instructions, value lists and switch cases are each a
//! `Vec`, and a node refers to a run of another array by a [`Range`] or to a value by a
//! [`ValueId`]. A block's instructions are contiguous in the function's instruction array, which
//! the parser guarantees by building blocks in order.
//!
//! Ids are indices. [`ValueId`], [`BlockId`], [`FuncId`] and [`SlotId`] index their function's
//! arrays; [`Sym`], [`LayoutId`], [`IntrinsicId`] and [`SpanId`] index the module's.

/// Defines an id type: a `u32` index into some array.
macro_rules! index_id {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);

        impl $name {
            /// The index as a `usize`, for indexing a vector.
            pub fn ix(self) -> usize {
                self.0 as usize
            }
        }
    };
}

index_id!(
    /// A function of the module, by its position in [`Module::functions`].
    FuncId
);
index_id!(
    /// A block of one function, by its position in [`Function::blocks`]. The first is the entry.
    BlockId
);
index_id!(
    /// An SSA value of one function, by its position in [`Function::values`].
    ValueId
);
index_id!(
    /// A stack slot of one function, by its position in [`Function::slots`].
    SlotId
);
index_id!(
    /// A layout of the module, by its position in [`Module::layouts`].
    LayoutId
);
index_id!(
    /// An intrinsic of the module, by its position in [`Module::intrinsics`].
    IntrinsicId
);
index_id!(
    /// A signature of an indirect call, by its position in [`Function::sigs`].
    SigId
);
index_id!(
    /// An interned name, by its position in [`Module::symbols`].
    Sym
);
index_id!(
    /// A source span, by its position in [`Module::spans`].
    SpanId
);
index_id!(
    /// A data type of the module, by its position in [`Module::types`].
    TypeDescId
);

/// A run of entries of an array: `start` and `len`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Range {
    pub start: u32,
    pub len: u32,
}

impl Range {
    /// The run as an index range over the array it refers to.
    pub fn ix(self) -> std::ops::Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }

    /// The number of entries.
    pub fn count(self) -> usize {
        self.len as usize
    }
}

/// The type of a value. Booleans and tags are `I64`; narrow integers exist only in memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    I64,
    F64,
    Ptr,
}

impl Ty {
    /// The type's name in the textual form.
    pub fn name(self) -> &'static str {
        match self {
            Ty::I64 => "i64",
            Ty::F64 => "f64",
            Ty::Ptr => "ptr",
        }
    }

    /// The type with the given name.
    pub fn from_name(name: &str) -> Option<Ty> {
        match name {
            "i64" => Some(Ty::I64),
            "f64" => Some(Ty::F64),
            "ptr" => Some(Ty::Ptr),
            _ => None,
        }
    }
}

/// A binary operator. Each operator has a fixed operand and result type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Sar,
    Eq,
    Ne,
    Lt,
    Le,
    Ltu,
    Leu,
    FAdd,
    FSub,
    FMul,
    FDiv,
    FEq,
    FLt,
    FLe,
}

impl BinOp {
    /// Every binary operator.
    pub const ALL: &'static [BinOp] = &[
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Sar,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Ltu,
        BinOp::Leu,
        BinOp::FAdd,
        BinOp::FSub,
        BinOp::FMul,
        BinOp::FDiv,
        BinOp::FEq,
        BinOp::FLt,
        BinOp::FLe,
    ];

    /// The operator's mnemonic.
    pub fn name(self) -> &'static str {
        match self {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            BinOp::Rem => "rem",
            BinOp::And => "and",
            BinOp::Or => "or",
            BinOp::Xor => "xor",
            BinOp::Shl => "shl",
            BinOp::Shr => "shr",
            BinOp::Sar => "sar",
            BinOp::Eq => "eq",
            BinOp::Ne => "ne",
            BinOp::Lt => "lt",
            BinOp::Le => "le",
            BinOp::Ltu => "ltu",
            BinOp::Leu => "leu",
            BinOp::FAdd => "fadd",
            BinOp::FSub => "fsub",
            BinOp::FMul => "fmul",
            BinOp::FDiv => "fdiv",
            BinOp::FEq => "feq",
            BinOp::FLt => "flt",
            BinOp::FLe => "fle",
        }
    }

    /// The operator with the given mnemonic.
    pub fn from_name(name: &str) -> Option<BinOp> {
        BinOp::ALL.iter().copied().find(|op| op.name() == name)
    }

    /// The type of the result: floats for the float arithmetic, `I64` for the rest, which
    /// includes the comparisons (booleans are `I64`).
    pub fn result_ty(self) -> Ty {
        match self {
            BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv => Ty::F64,
            _ => Ty::I64,
        }
    }

    /// The type of both operands.
    pub fn operand_ty(self) -> Ty {
        match self {
            BinOp::FAdd
            | BinOp::FSub
            | BinOp::FMul
            | BinOp::FDiv
            | BinOp::FEq
            | BinOp::FLt
            | BinOp::FLe => Ty::F64,
            _ => Ty::I64,
        }
    }
}

/// An overflow-reporting operator: two results, the wrapped value and the overflow flag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OvfOp {
    Add,
    Sub,
    Mul,
}

impl OvfOp {
    /// The operator's mnemonic, after `ovf`.
    pub fn name(self) -> &'static str {
        match self {
            OvfOp::Add => "add",
            OvfOp::Sub => "sub",
            OvfOp::Mul => "mul",
        }
    }
}

/// A unary operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
    FNeg,
    I2F,
    F2I,
    FBits,
    BitsF,
}

impl UnOp {
    /// Every unary operator.
    pub const ALL: &'static [UnOp] = &[
        UnOp::Neg,
        UnOp::Not,
        UnOp::FNeg,
        UnOp::I2F,
        UnOp::F2I,
        UnOp::FBits,
        UnOp::BitsF,
    ];

    /// The operator's mnemonic.
    pub fn name(self) -> &'static str {
        match self {
            UnOp::Neg => "neg",
            UnOp::Not => "not",
            UnOp::FNeg => "fneg",
            UnOp::I2F => "i2f",
            UnOp::F2I => "f2i",
            UnOp::FBits => "fbits",
            UnOp::BitsF => "bitsf",
        }
    }

    /// The operator with the given mnemonic.
    pub fn from_name(name: &str) -> Option<UnOp> {
        UnOp::ALL.iter().copied().find(|op| op.name() == name)
    }

    /// The type of the operand.
    pub fn operand_ty(self) -> Ty {
        match self {
            UnOp::FNeg | UnOp::F2I | UnOp::FBits => Ty::F64,
            _ => Ty::I64,
        }
    }

    /// The type of the result.
    pub fn result_ty(self) -> Ty {
        match self {
            UnOp::FNeg | UnOp::BitsF | UnOp::I2F => Ty::F64,
            _ => Ty::I64,
        }
    }
}

/// The width of a memory access. Narrow loads extend to `I64`, and narrow stores truncate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    U8,
    I8,
    U16,
    I16,
    U32,
    I32,
    W64,
}

impl Width {
    /// Every width.
    pub const ALL: &'static [Width] = &[
        Width::U8,
        Width::I8,
        Width::U16,
        Width::I16,
        Width::U32,
        Width::I32,
        Width::W64,
    ];

    /// The width's name in the textual form.
    pub fn name(self) -> &'static str {
        match self {
            Width::U8 => "u8",
            Width::I8 => "i8",
            Width::U16 => "u16",
            Width::I16 => "i16",
            Width::U32 => "u32",
            Width::I32 => "i32",
            Width::W64 => "64",
        }
    }

    /// The width with the given name.
    pub fn from_name(name: &str) -> Option<Width> {
        Width::ALL.iter().copied().find(|w| w.name() == name)
    }

    /// The access size in bytes.
    pub fn bytes(self) -> u32 {
        match self {
            Width::U8 | Width::I8 => 1,
            Width::U16 | Width::I16 => 2,
            Width::U32 | Width::I32 => 4,
            Width::W64 => 8,
        }
    }

    /// Whether a narrow load sign-extends.
    pub fn signed(self) -> bool {
        matches!(self, Width::I8 | Width::I16 | Width::I32)
    }
}

/// The class of memory effects of a call, from the callee's row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Pure,
    /// Reads the alias classes in the range of [`Function::aliases`].
    Reads(Range),
    /// Writes the alias classes in the range of [`Function::aliases`].
    Writes(Range),
    Host,
}

/// What a call names: a function of the module, or a function value (its index as an `i64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    Direct(FuncId),
    /// A function value, with the signature the call is checked against.
    Indirect {
        value: ValueId,
        sig: SigId,
    },
}

/// The types of an indirect call's arguments and results.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<Ty>,
    pub results: Vec<Ty>,
}

/// An operation. Each variant carries its operands; result types are on the values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// A constant. Its bits are the value's bits: for `F64`, the float's bit pattern.
    Const {
        ty: Ty,
        bits: u64,
    },
    /// The index of a function, as an `i64`.
    FuncAddr(FuncId),
    Bin {
        op: BinOp,
        a: ValueId,
        b: ValueId,
    },
    /// Two results: the wrapped value and the overflow flag, both `I64`.
    Ovf {
        op: OvfOp,
        a: ValueId,
        b: ValueId,
    },
    Un {
        op: UnOp,
        a: ValueId,
    },
    /// A pointer plus a byte count.
    PtrAdd {
        p: ValueId,
        n: ValueId,
    },
    /// The address of a stack slot of the function.
    SlotAddr(SlotId),
    /// A load at `base + offset` bytes. `alias` names the root the access goes through.
    Load {
        width: Width,
        base: ValueId,
        offset: u32,
        alias: Option<Sym>,
    },
    /// A store of `value` at `base + offset` bytes.
    Store {
        width: Width,
        base: ValueId,
        offset: u32,
        alias: Option<Sym>,
        value: ValueId,
    },
    /// A new heap object of a layout.
    Alloc(LayoutId),
    Free(ValueId),
    Retain(ValueId),
    /// Returns a unique handle (`rc == 1`): `x` itself when unique, or a fresh clone when shared.
    Cow(ValueId),
    /// Reuses `value` in place if `rc == 1` and its layout matches `layout`; otherwise decrements
    /// `value` (freeing if zero, assuming a trivial destructor) and allocates a fresh `layout`.
    Reuse {
        value: ValueId,
        layout: LayoutId,
    },
    /// Releases one reference; at zero, calls `drop` with the object.
    Release {
        value: ValueId,
        drop: FuncId,
    },
    /// A call. Its arguments are in the function's value lists.
    Call {
        callee: Callee,
        args: Range,
        effect: Effect,
    },
    /// A runtime service. Its arguments are in the function's value lists.
    Intrinsic {
        id: IntrinsicId,
        args: Range,
    },
    /// Installs a host resource provider on the VM's dynamic provider stack.
    PushProv {
        table: u32,
        provider: ValueId,
    },
    /// Pops the top provider from the VM's dynamic provider stack.
    PopProv,
    /// Dispatches a host resource operation to the active provider on the VM's provider stack.
    HostCall {
        resource: u32,
        op: u32,
        args: Range,
    },
    /// Allocates a closure handle for `func` capturing `captures`.
    MakeClosure {
        func: FuncId,
        captures: Range,
    },
    /// Calls a closure value `callee` with explicit `args`.
    CallClo {
        callee: ValueId,
        args: Range,
    },
}

/// An instruction: its operation, the values it defines (a run of the value lists), and its span.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst {
    pub op: Op,
    pub results: Range,
    pub span: Option<SpanId>,
}

impl Inst {
    /// The registers a call or intrinsic needs for its window: as many as its arguments, or its
    /// results when there are more. The verifier checks that the results are the callee's, so
    /// this is the one width the verifier and the allocator both use. Other instructions need no
    /// window.
    pub fn window_width(&self) -> usize {
        match self.op {
            Op::Call { args, .. } | Op::Intrinsic { args, .. } => {
                args.count().max(self.results.count())
            }
            Op::HostCall { args, .. } => (args.count() + 1).max(self.results.count()),
            Op::MakeClosure { captures, .. } => (captures.count() + 1).max(self.results.count()),
            Op::CallClo { args, .. } => (args.count() + 1).max(self.results.count()),
            _ => 0,
        }
    }
}

/// A jump target: a block and the values passed to its parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub block: BlockId,
    pub args: Range,
}

/// One arm of a switch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Case {
    pub key: i64,
    pub target: Target,
}

/// A block's terminator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Jump(Target),
    Branch {
        cond: ValueId,
        then: Target,
        otherwise: Target,
    },
    /// The cases are in the function's case array, in the given run.
    Switch {
        sel: ValueId,
        cases: Range,
        default: Target,
    },
    /// The returned values, in the function's value lists.
    Return(Range),
    Tail {
        callee: Callee,
        args: Range,
    },
    Unreachable,
}

/// A block: its name, its parameters, its instructions and its terminator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub name: Sym,
    pub params: Range,
    pub insts: Range,
    pub term: Term,
    pub term_span: Option<SpanId>,
}

/// A value: its type, its name, and whether its type was written in the source. The type of a
/// call or intrinsic result that was not written is taken from its callee by the verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValueDef {
    pub ty: Ty,
    pub name: Sym,
    pub annotated: bool,
}

/// A stack slot of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotDef {
    pub name: Sym,
    pub size: u32,
    pub align: u32,
}

/// A function: its results, its slots, its values, blocks and instructions.
///
/// The parameters are the entry block's parameters, which the header declares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: Sym,
    pub results: Vec<Ty>,
    /// Whether a result is a reference: a pointer into one of the arguments, which the caller's
    /// slots may hold. A function whose results are not references returns what it made or copied,
    /// so no result points into its arguments, and the verifier follows a call's results only for a
    /// callee that borrows.
    pub borrows: bool,
    pub slots: Vec<SlotDef>,
    pub values: Vec<ValueDef>,
    pub blocks: Vec<Block>,
    pub insts: Vec<Inst>,
    /// Value lists: block parameters, call and intrinsic arguments, target arguments and
    /// returned values. Every [`Range`] over values refers to this array.
    pub lists: Vec<ValueId>,
    pub cases: Vec<Case>,
    /// The alias classes named by effects.
    pub aliases: Vec<Sym>,
    /// The signatures of indirect calls, which [`Callee::Indirect`] names by position.
    pub sigs: Vec<Signature>,
}

impl Function {
    /// The parameters: the entry block's parameter values.
    pub fn params(&self) -> &[ValueId] {
        match self.blocks.first() {
            Some(block) => &self.lists[block.params.ix()],
            None => &[],
        }
    }

    /// The values of a range of the value lists.
    pub fn list(&self, range: Range) -> &[ValueId] {
        &self.lists[range.ix()]
    }

    /// The instructions of a block.
    pub fn block_insts(&self, block: BlockId) -> &[Inst] {
        &self.insts[self.blocks[block.ix()].insts.ix()]
    }
}

/// A layout of heap objects: its size, alignment and the offsets of its pointer words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub name: Sym,
    pub size: u32,
    pub align: u32,
    pub pointers: Vec<u32>,
}

/// An intrinsic: its name and signature. Intrinsics are runtime services, so the emitter knows
/// only their name and signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrinsicDecl {
    pub name: Sym,
    pub params: Vec<Ty>,
    pub results: Vec<Ty>,
}

/// A MIR span: the shared span definition, naming its file by MIR's symbol.
pub type Span = iona_sir::SpanOf<Sym>;

/// The type of a value, as the printer needs it: the back end's type, which the emitter takes as it
/// is. A `Data` type is an index into [`Module::types`].
pub use iona_bc::unit::DescTy;

/// A field of a constructor: its name and its type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldDesc {
    pub name: Sym,
    pub ty: DescTy,
}

/// A constructor of a data type. Its position among the type's constructors is its tag. Its
/// layout is `None` exactly when the data type is a tag type, whose values are the tag word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorDesc {
    pub name: Sym,
    pub layout: Option<LayoutId>,
    pub fields: Vec<FieldDesc>,
}

/// A data type, for printing its values: its name and its constructors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDesc {
    pub name: Sym,
    pub constructors: Vec<CtorDesc>,
}

/// An entry point: a function the host may call, by name. `result` is the type its single
/// result is printed at, or `None` when the result is not printed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub name: Sym,
    pub function: FuncId,
    pub result: Option<DescTy>,
}

/// A host resource provider vtable in MIR, emitted to [`iona_bc::unit::ProviderTable`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProviderTable {
    pub resource: u32,
    pub methods: Vec<FuncId>,
}

/// A MIR module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub symbols: Vec<String>,
    pub spans: Vec<Span>,
    pub layouts: Vec<Layout>,
    /// The data types, by [`TypeDescId`]. The printer reads them, so a unit carries them too.
    pub types: Vec<TypeDesc>,
    pub intrinsics: Vec<IntrinsicDecl>,
    pub functions: Vec<Function>,
    pub entries: Vec<Entry>,
    pub providers: Vec<ProviderTable>,
    pub resources: Vec<ResourceDesc>,
}

/// A host resource descriptor carried from SIR to bytecode.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceDesc {
    pub name: String,
    pub ops: Vec<String>,
}

impl Module {
    /// The text of an interned name.
    pub fn name(&self, sym: Sym) -> &str {
        &self.symbols[sym.ix()]
    }
}

/// Pushes the operands of an instruction (not its results) onto `out`.
pub fn inst_operands(func: &Function, op: &Op, out: &mut Vec<ValueId>) {
    match *op {
        Op::Const { .. } | Op::FuncAddr(_) | Op::SlotAddr(_) | Op::Alloc(_) | Op::PopProv => {}
        Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => out.extend([a, b]),
        Op::Un { a, .. } => out.push(a),
        Op::PtrAdd { p, n } => out.extend([p, n]),
        Op::Load { base, .. } => out.push(base),
        Op::Store { base, value, .. } => out.extend([base, value]),
        Op::Free(x)
        | Op::Retain(x)
        | Op::Cow(x)
        | Op::Reuse { value: x, .. }
        | Op::PushProv { provider: x, .. } => out.push(x),
        Op::Release { value, .. } => out.push(value),
        Op::Call { callee, args, .. } => {
            if let Callee::Indirect { value: v, .. } = callee {
                out.push(v);
            }
            out.extend_from_slice(func.list(args));
        }
        Op::Intrinsic { args, .. }
        | Op::HostCall { args, .. }
        | Op::MakeClosure { captures: args, .. } => {
            out.extend_from_slice(func.list(args));
        }
        Op::CallClo { callee, args } => {
            out.push(callee);
            out.extend_from_slice(func.list(args));
        }
    }
}
