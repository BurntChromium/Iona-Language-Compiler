//! The data model of SIR: a module of data types, intrinsics and functions, each function a set
//! of flat arrays.
//!
//! Nothing is boxed. A function's regions, statements, arms, operands, locals and path steps are
//! each an array, and a node refers to a run of another array by a [`Range`]. The statements of a
//! region are contiguous in the function's statement array, and so are the locals, operands and
//! arms of one node, so every walk over the function is a scan of an array.
//!
//! Names are interned once. Types are interned once, so a type is one `u32` and equal types share
//! an id. Data types are referred to by id, which makes recursive types ordinary.

use std::collections::HashMap;

use iona_core::{Lang, Primitive};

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
    /// An interned name, by its position in [`Module::names`].
    Sym
);
index_id!(
    /// A type, by its position in [`Module::types`].
    TyId
);
index_id!(
    /// A data type, by its position in [`Module::datas`].
    DataId
);
index_id!(
    /// A constructor, by its position in [`Module::ctors`]. A data type's constructors are a run
    /// of that array.
    CtorId
);
index_id!(
    /// A global name: a function or an intrinsic, by its position in [`Module::globals`].
    GlobalId
);
index_id!(
    /// A function, by its position in [`Module::fns`].
    FnId
);
index_id!(
    /// A local of one function, by its position in [`Function::locals`]. Local 0 is the result.
    LocalId
);
index_id!(
    /// A region of one function, by its position in [`Function::regions`]. Region 0 is the body.
    RegionId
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

pub use iona_core::RefMode;

/// A type. A reference's target is never a reference: references are not stored in data, and a
/// reference to a reference has no use in the first-order core.
///
/// A generic declaration's type parameters are [`Ty::Param`], by their position in the declaration.
/// A data type with parameters is applied to its arguments by [`Ty::Apply`], a spine as in the core:
/// `Pair[Int, Bool]` is `Apply(Apply(Data(Pair), Int), Bool)`. A parameter is rigid, and the
/// ownership of a value of a parameter's type is the one the generic body was checked with: owned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int,
    Data(DataId),
    Param {
        index: u32,
    },
    Apply(TyId, TyId),
    Ref(RefMode, TyId),
    /// The associated type `slot` of the trait `trait_def` (the core definition's index) at `of`, a
    /// projection of a parameter in a generic body. Monomorphization replaces it by the type of the
    /// implementation for `of`'s head, read from [`Module::assoc_values`].
    Proj {
        trait_def: u32,
        slot: u32,
        of: TyId,
    },
    /// A first-class function value / closure handle (lowered to `mir::Ty::Ptr`).
    Fn,
}

/// The type an implementation gives an associated type of its trait, for one data head: the type
/// in the implementation's parameters, and the parameter of each argument of its head. Built by
/// lowering from the core's `assoc_value`, once for each implementation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssocEntry {
    pub head_params: Vec<u32>,
    pub params: usize,
    pub value: TyId,
}

/// How a match takes its scrutinee: by move, which consumes it, or by reference, which binds
/// references to the fields of each arm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchMode {
    Move,
    Ref(RefMode),
}

/// A data type. Its constructors are a run of [`Module::ctors`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Data {
    pub name: Sym,
    /// The capability: whether the type is owned (it has no copy). Decided by the core, once, and
    /// given to the module; the verifier checks it is consistent with the fields.
    pub owned: bool,
    /// Whether the type is `Cap::Strict` (linear, move-only, no copy). `Cap::Value` types are
    /// `owned: true, strict: false` (Perceus-retainable).
    pub strict: bool,
    /// The recursive group the type belongs to: the representative of its strongly connected
    /// component in the field graph, which is a data type of the same group and is its own group.
    /// Decided by the core, once, and given to the module; the verifier checks it. A type that is
    /// in no cycle is its own group.
    pub group: DataId,
    /// Whether every constructor is nullary, so a value is one word: its constructor's tag. Set
    /// once, from the constructors, by [`Module::seal_data`]; the verifier checks it.
    pub tag: bool,
    pub ctors: Range,
    /// The lang role the type plays, if the prelude marks it. Set by the core's reader and given
    /// to the module; the rules that depend on a role read it here, never the name.
    pub lang: Option<Lang>,
    /// The arguments of an instance of a generic declaration, in order: the instance is the declared
    /// type at these types. Empty for a type that is not an instance. A buffer owns one word per
    /// element, at its fill mark, so its element is its one argument.
    pub args: Vec<TyId>,
    /// The names of the type parameters the declaration has, in order: a type with parameters is
    /// used only applied to that many arguments. A parameter's type is `Ty::Param` of its position.
    pub param_names: Vec<Sym>,
}

/// An applied type, declared with its capability and, once [`Module::seal_applied`] has run, the
/// types of its fields: one run per constructor of its data type, in declaration order, each
/// field with the arguments substituted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied {
    /// Whether a value of the type is owned. Decided by the core, once, and given to the module;
    /// the verifier checks it agrees with the fields.
    pub owned: bool,
    pub fields: Vec<Vec<TyId>>,
}

/// A constructor: its name, its data type, its tag (its index among the data type's
/// constructors), and its fields, a run of [`Module::fields`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ctor {
    pub name: Sym,
    pub data: DataId,
    pub tag: u32,
    pub fields: Range,
}

/// A field of a constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: Sym,
    pub ty: TyId,
}

/// An intrinsic: the primitive it is, with its parameter and result types, and the element type of
/// the buffer it works on. The primitive is the reader's decision; its name is its display form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Intrinsic {
    pub prim: Primitive,
    pub params: Vec<TyId>,
    pub ret: TyId,
    /// The element type of the buffer or slice the intrinsic works on: the element of its first
    /// parameter, or of its result for `buf_new`, which makes the buffer. Decided once, when the
    /// intrinsic is pushed, by [`Module::push_intrinsic`]; `None` when it works on no buffer.
    pub elem: Option<TyId>,
}

/// What a global name refers to. A name used but never defined is an error at the end of parsing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalDef {
    Undefined,
    Fn(FnId),
    Intrinsic(u32),
    /// A required method of a trait, by its slot among the trait's methods. It has no body: a call of it
    /// takes its implementation from the call's first witness, and monomorphization makes it a call of
    /// that implementation's method.
    Method(u32),
}

/// The evidence of one bound of a call: the implementation of the bound's trait for the type it is
/// on, or the caller's witness of the same bound, by its index among the caller's bounds. An
/// implementation is named by its index in [`Module::impls`], applied to the types its parameters
/// take (`args`), with the witnesses of its own bounds (`subs`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Witness {
    Param(u32),
    Impl {
        index: u32,
        args: Vec<TyId>,
        subs: Vec<Witness>,
    },
}

/// An implementation of a trait for a data type: its name, the data type, and the method at each
/// slot of the trait's methods.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplDef {
    /// The index of the trait in [`Module::traits`].
    pub trait_index: u32,
    pub head: DataId,
    pub methods: Vec<GlobalId>,
    /// Whether the method at each slot is the trait's default, which is a function of the trait's
    /// `Self` (its first parameter) and takes this implementation as its evidence, rather than a
    /// method of the implementation.
    pub defaulted: Vec<bool>,
    /// The witnesses of the default methods' bounds after the first: the implementation's evidence for
    /// each supertrait, in the implementation's own parameters and bounds.
    pub supers: Vec<Witness>,
}

/// A global name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Global {
    pub name: Sym,
    pub def: GlobalDef,
}

/// Where a local comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    /// The result, `_0`. It is declared by the signature and filled on every path.
    Result,
    /// A parameter. It is full on entry, and the caller gave up ownership of it.
    Param,
    /// A local declared by a `let` in a region.
    Decl,
    /// A binder of a match arm.
    Binder,
}

/// The roots of a reference local: the locals it borrows from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Roots {
    /// No roots. Only an owned local, or a reference parameter (which is its own root), has none.
    None,
    /// Named roots, a run of [`Function::lists`].
    List(Range),
    /// A binder of a reference match takes the roots of the local it matches through: the local
    /// itself when it is owned, or its own roots when it is a reference.
    Inherit(LocalId),
    /// Unknown roots, from an origin Own summarized past its cap. The reference is dead after
    /// any consumption of an owned local or a reference parameter. It is written `of *`.
    Unknown,
}

/// A local: its name, its type, its kind, the region that declares it and its roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Sym,
    pub ty: TyId,
    pub kind: LocalKind,
    pub region: RegionId,
    pub roots: Roots,
}

/// A region: the locals it declares (a run of [`Function::lists`]) and its statements (a run of
/// [`Function::stmts`]). A region ends when its statements end, and then its locals must be empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub locals: Range,
    pub stmts: Range,
}

/// One arm of a match: its constructor, its binders (a run of [`Function::lists`]), and the region
/// of its body. The binders are also in the body's locals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub key: ArmKey,
    pub binders: Range,
    pub body: RegionId,
}

/// What an arm matches: a constructor of a data type, an integer literal of an `Int` match, or
/// the default arm of a match, which must come last. The default arm of a data match takes every
/// constructor no other arm names, and binds nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArmKey {
    Ctor(CtorId),
    Int(i64),
    Default,
}

/// A span: a byte range of a file. Each layer that keeps spans names the file by its own symbol,
/// so one definition serves both SIR and MIR, each with its symbol type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpanOf<F> {
    pub file: F,
    pub start: u32,
    pub end: u32,
}

/// A SIR span, named by SIR's symbol for its file. A stop reports the span of the statement that
/// caused it.
pub type Span = SpanOf<Sym>;

/// A place: a local, or the target of a reference local (`deref`), followed by field steps. The
/// steps are a run of [`Function::steps`], each a field index of the record reached so far.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    pub deref: bool,
    pub local: LocalId,
    pub path: Range,
}

/// An operand: a place read by move or copy, or an integer constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Move(Place),
    Copy(Place),
    Const(i64),
}

/// A widening: a value of a member data type as a value of the error union that has the member. The
/// union's constructor for the member's constructor `k` is its `base + k`th, with the same fields, so
/// the value keeps its fields and only its tag changes (by `base`); a value of a tag-only member
/// becomes a one-word object when the union is a heap object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Widening {
    pub src: Operand,
    /// The member data type of `src`.
    pub from: DataId,
    /// The union data type the value is widened to.
    pub to: DataId,
    /// The tag of the member's first constructor among the union's (used when `remap` is empty).
    pub base: u32,
    /// Optional run of `(from_base, count, to_base)` entries in `Module::tag_remaps` for
    /// non-contiguous union-to-union widenings. Empty for contiguous widenings.
    pub remap: Range,
}

/// The right-hand side of an assignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    Borrow(RefMode, Place),
    /// A member's value widened to an error union, see [`Widening`].
    Widen(Widening),
    /// A constructor applied to operands, a run of [`Function::operands`]. The first range is the
    /// type arguments of its data type, a run of [`Function::type_args`], empty when it has none.
    Construct(CtorId, Range, Range),
    /// A call of a global with operands, a run of [`Function::operands`]. The first range is the
    /// type arguments of the callee, a run of [`Function::type_args`].
    /// The third range is its witnesses, a run of [`Function::witness_pool`].
    Call(GlobalId, Range, Range, Range),
    /// A call to a declared host resource operation: `(resource, op, args)`.
    HostCall(u32, u32, Range),
    /// Builds a closure value referencing `global` with captured operands.
    MakeClosure(GlobalId, Range),
    /// Indirect call through a closure value: `(callee, explicit_args)`.
    CallValue(Operand, Range),
}

/// A resolved provider vtable for a [`Stmt::WithProvider`]: the resource id and the provider
/// type's inherent method globals in resource operation order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderSpec {
    pub resource: u32,
    pub methods: Vec<GlobalId>,
}

/// A statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// Fills an empty place.
    Assign { dst: Place, rv: Rvalue },
    /// Writes a full place, moving its old value into the empty local `old`.
    Replace {
        dst: Place,
        src: Operand,
        old: LocalId,
    },
    /// Consumes a full place and drops its value.
    Drop(Place),
    /// Drops the value of a local if it still holds one. It is the only statement that may act on
    /// a maybe-full local.
    Release(LocalId),
    /// A nested region, which scopes its locals. A region that some `Exit` names is a labelled
    /// block: the path continues after this statement when the block ends or is exited.
    Block(RegionId),
    /// Leaves the enclosing labelled block: the path ends here and contributes its state to the
    /// block's end, and the statements after the block run with the join of those states. The
    /// regions it leaves may hold references but no owned value. It is the way a match tries its
    /// arms in turn: a failed test exits to the next arm's block. A block may be exited only from
    /// inside it.
    Exit(RegionId),
    /// A match. Its arms are a run of [`Function::arms`].
    Match {
        scrut: Place,
        mode: MatchMode,
        arms: Range,
    },
    /// A total counted loop over `[start, end)`. Binds `var : Int` inside `body`.
    For {
        var: LocalId,
        start: Operand,
        end: Operand,
        body: RegionId,
    },
    /// Scoped dynamic host provider override: installs `provider` with vtable
    /// `Function::providers[spec]` for the dynamic extent of `body`.
    WithProvider {
        spec: u32,
        provider: LocalId,
        body: RegionId,
    },
    /// The path ends here, and reaching it is a fault. It ends the innermost arm (or the function):
    /// the regions it ends are not checked to be empty, and the arm contributes nothing to the
    /// states its match leaves. A match whose constructor is not covered by an arm uses it.
    Unreachable,
}

/// A function: its name, result type, parameters and body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: Sym,
    pub ret: TyId,
    /// The parameters, in order. They are locals, declared by the header.
    pub params: Vec<LocalId>,
    pub locals: Vec<Local>,
    pub regions: Vec<Region>,
    pub stmts: Vec<Stmt>,
    pub arms: Vec<Arm>,
    /// Local lists: region locals, binders and named roots.
    pub lists: Vec<LocalId>,
    pub operands: Vec<Operand>,
    /// Field indices of place paths.
    pub steps: Vec<u32>,
    /// The source span of each statement, parallel to `stmts`. A statement with no source, such as
    /// a glue statement or a statement of textual SIR, has none.
    pub spans: Vec<Option<Span>>,
    /// Whether each statement is in tail position: nothing that matters runs after it on its path
    /// before the function returns. Decided once, by [`Module::seal`], and read by the back end.
    pub tail: Vec<bool>,
    /// The names of the type parameters the function declares, in order. Its types may mention them.
    pub type_names: Vec<Sym>,
    /// The labelled block that holds the body of a function with early exits, if it has any. Its
    /// exits leave it for the exit chain that follows, which releases every owned local, so the
    /// state an exit delivers beyond the result is never read. Not printed: a parsed function has
    /// none, and its exits are checked the general way.
    pub exit_block: Option<RegionId>,
    /// Type arguments of calls and constructions, a run of this array per node.
    pub type_args: Vec<TyId>,
    /// The number of bounds the function declares: each call of it takes one witness per bound, and its
    /// body refers to them by index.
    pub witnesses: u32,
    /// Witnesses of calls, a run of this array per call.
    pub witness_pool: Vec<Witness>,
    /// Per-local static uniqueness carried from V2 `Own` (`Body::local_uniq`). When `true`, MIR
    /// skips the runtime `rc == 1` CoW check on `BufPush`/`BufPop`/`BufGrow`.
    pub uniq_locals: Vec<bool>,
    /// Resolved provider tables referenced by [`Stmt::WithProvider`].
    pub providers: Vec<ProviderSpec>,
}

impl Function {
    /// A function with its result local, `_0`. Its regions are added as they open, the body first.
    pub fn new(name: Sym, ret: TyId, ret_name: Sym) -> Function {
        Function {
            name,
            ret,
            params: Vec::new(),
            locals: vec![Local {
                name: ret_name,
                ty: ret,
                kind: LocalKind::Result,
                region: RegionId(0),
                roots: Roots::None,
            }],
            regions: Vec::new(),
            stmts: Vec::new(),
            arms: Vec::new(),
            lists: Vec::new(),
            operands: Vec::new(),
            steps: Vec::new(),
            spans: Vec::new(),
            tail: Vec::new(),
            type_names: Vec::new(),
            exit_block: None,
            type_args: Vec::new(),
            witnesses: 0,
            witness_pool: Vec::new(),
            uniq_locals: Vec::new(),
            providers: Vec::new(),
        }
    }

    /// The result local.
    pub fn result(&self) -> LocalId {
        LocalId(0)
    }

    /// The locals of a region, in declaration order.
    pub fn region_locals(&self, region: RegionId) -> &[LocalId] {
        &self.lists[self.regions[region.ix()].locals.ix()]
    }

    /// The statements of a region.
    pub fn region_stmts(&self, region: RegionId) -> &[Stmt] {
        &self.stmts[self.regions[region.ix()].stmts.ix()]
    }

    /// The operands of a run.
    pub fn operands_of(&self, range: Range) -> &[Operand] {
        &self.operands[range.ix()]
    }

    /// The arms of a match.
    pub fn arms_of(&self, range: Range) -> &[Arm] {
        &self.arms[range.ix()]
    }

    /// The binders of an arm.
    pub fn binders_of(&self, arm: &Arm) -> &[LocalId] {
        &self.lists[arm.binders.ix()]
    }

    /// The field steps of a place.
    pub fn steps_of(&self, place: &Place) -> &[u32] {
        &self.steps[place.path.ix()]
    }
}

/// A trait: its name, and its methods in slot order, each a global of its own with a
/// [`GlobalDef::Method`] definition. An implementation refers to its trait by index in [`Module::traits`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitDef {
    pub name: Sym,
    pub methods: Vec<GlobalId>,
}

/// A SIR module.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub names: Vec<String>,
    pub name_ids: HashMap<String, Sym>,
    pub types: Vec<Ty>,
    pub type_ids: HashMap<Ty, TyId>,
    pub datas: Vec<Data>,
    pub ctors: Vec<Ctor>,
    pub fields: Vec<Field>,
    pub globals: Vec<Global>,
    pub intrinsics: Vec<Intrinsic>,
    pub fns: Vec<Function>,
    /// The applied types, by id: each is declared before use with its capability, and sealed with
    /// its field types. An applied type that is interned but not declared is an error.
    pub applied: HashMap<TyId, Applied>,
    /// The traits, by index.
    pub traits: Vec<TraitDef>,
    /// The implementations of traits for data types, by index.
    pub impls: Vec<ImplDef>,
    /// The associated types of the implementations, by the trait's core index, the slot, and the core
    /// index of the head (the data type, or the `Int` head). See [`AssocEntry`].
    pub assoc_values: HashMap<(u32, u32, u32), AssocEntry>,
    /// The host resource declarations, indexed by resource id.
    pub resources: Vec<ResourceDesc>,
    /// Contiguous tag-remap runs `(from_base, count, to_base)` referenced by `Widening::remap`.
    pub tag_remaps: Vec<(u32, u32, u32)>,
}

/// A host resource declaration carried through SIR to bytecode for default backend resolution.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceDesc {
    pub name: String,
    pub ops: Vec<String>,
}

impl Module {
    /// An empty module.
    pub fn new() -> Module {
        Module::default()
    }

    /// The interned name for a string, adding it on first use.
    pub fn sym(&mut self, text: &str) -> Sym {
        if let Some(&s) = self.name_ids.get(text) {
            return s;
        }
        let s = Sym(self.names.len() as u32);
        self.names.push(text.to_owned());
        self.name_ids.insert(text.to_owned(), s);
        s
    }

    /// The text of an interned name.
    pub fn name(&self, sym: Sym) -> &str {
        &self.names[sym.ix()]
    }

    /// The type with the given id.
    pub fn ty(&self, id: TyId) -> Ty {
        self.types[id.ix()]
    }

    /// The id of a type, adding it on first use.
    pub fn intern(&mut self, ty: Ty) -> TyId {
        if let Some(&id) = self.type_ids.get(&ty) {
            return id;
        }
        let id = TyId(self.types.len() as u32);
        self.types.push(ty);
        self.type_ids.insert(ty, id);
        id
    }

    /// The constructors of a data type.
    pub fn ctors_of(&self, data: DataId) -> &[Ctor] {
        &self.ctors[self.datas[data.ix()].ctors.ix()]
    }

    /// The fields of a constructor.
    pub fn fields_of(&self, ctor: CtorId) -> &[Field] {
        &self.fields[self.ctors[ctor.ix()].fields.ix()]
    }

    /// Whether a type is a heap object: a data type, or an application of one, with a field in some
    /// constructor. A parameter is not decided until monomorphization gives it a type.
    pub fn is_heap(&self, ty: TyId) -> bool {
        match self.ty(ty) {
            Ty::Data(d) => !self.is_tag_type(d),
            Ty::Apply(..) => self.data_head(ty).is_some_and(|d| !self.is_tag_type(d)),
            _ => false,
        }
    }

    /// Whether a type is a reference: `ref[mode] T`, which owns nothing.
    pub fn is_ref(&self, ty: TyId) -> bool {
        matches!(self.ty(ty), Ty::Ref(..))
    }

    /// Whether a type is owned: a data type that is owned, an applied type declared owned, or a
    /// parameter, which the generic body was checked as. Never a scalar or a reference.
    pub fn is_owned(&self, ty: TyId) -> bool {
        match self.ty(ty) {
            Ty::Data(d) => self.datas[d.ix()].owned,
            Ty::Apply(..) => self.applied.get(&ty).is_some_and(|a| a.owned),
            Ty::Param { .. } | Ty::Proj { .. } => true,
            Ty::Int | Ty::Ref(..) | Ty::Fn => false,
        }
    }

    /// Whether a type is `Cap::Strict` (linear, move-only, no copy). `Cap::Value` types are
    /// Perceus-retainable and return `false`.
    pub fn is_strict(&self, ty: TyId) -> bool {
        match self.ty(ty) {
            Ty::Data(d) => self.datas[d.ix()].strict,
            Ty::Apply(..) => false,
            Ty::Param { .. } | Ty::Proj { .. } => {
                // Textual generic reject tests have no non-strict `value` types; surface lowering
                // uses `owned: true, strict: false` for Perceus-retainable `Cap::Value` types.
                !self.datas.iter().any(|d| d.owned && !d.strict)
            }
            Ty::Int | Ty::Ref(..) | Ty::Fn => false,
        }
    }

    /// The head of an application spine and its arguments, from the left. A type that is not an
    /// application is its own head, with none.
    pub fn spine(&self, ty: TyId) -> (TyId, Vec<TyId>) {
        let mut args = Vec::new();
        let mut head = ty;
        while let Ty::Apply(f, arg) = self.ty(head) {
            args.push(arg);
            head = f;
        }
        args.reverse();
        (head, args)
    }

    /// The data type a value of a type is an instance of: a declared type, or the head of an
    /// application. `None` for `Int`, a reference and a parameter.
    pub fn data_head(&self, ty: TyId) -> Option<DataId> {
        match self.ty(self.spine(ty).0) {
            Ty::Data(d) => Some(d),
            _ => None,
        }
    }

    /// Whether a data type has no field in any constructor, so that its values are tags.
    /// Whether a data type is the runtime's buffer, whose instances are built by the buffer operations.
    /// Whether a type is an instance whose arguments hold a reference: a sum or record that holds
    /// references, which only a call may return and a match may take apart.
    pub fn holds_reference(&self, ty: TyId) -> bool {
        match self.ty(ty) {
            Ty::Data(d) => self.datas[d.ix()]
                .args
                .iter()
                .any(|&a| self.is_reference_or_holder(a)),
            _ => false,
        }
    }

    fn is_reference_or_holder(&self, ty: TyId) -> bool {
        matches!(self.ty(ty), Ty::Ref(..)) || self.holds_reference(ty)
    }

    /// Adds an intrinsic, deciding the element type of the buffer it works on. Returns its index.
    pub fn push_intrinsic(&mut self, prim: Primitive, params: Vec<TyId>, ret: TyId) -> u32 {
        let buffer = if prim == Primitive::BufNew {
            Some(ret)
        } else {
            params.first().copied()
        };
        let elem = buffer.and_then(|ty| self.buffer_element(ty));
        let index = self.intrinsics.len() as u32;
        self.intrinsics.push(Intrinsic {
            prim,
            params,
            ret,
            elem,
        });
        index
    }

    /// The element type of a buffer or slice type, seen through references: the first argument of
    /// the buffer's instance. The one place that reads a buffer's element.
    pub fn buffer_element(&self, ty: TyId) -> Option<TyId> {
        match self.ty(ty) {
            Ty::Ref(_, inner) => self.buffer_element(inner),
            Ty::Data(data) => self.data_element(data),
            _ => None,
        }
    }

    /// The element type of a buffer or slice data type, which is its first argument.
    pub fn data_element(&self, data: DataId) -> Option<TyId> {
        if self.is_buffer(data) || self.is_slice(data) {
            self.datas[data.ix()].args.first().copied()
        } else {
            None
        }
    }

    pub fn is_buffer(&self, data: DataId) -> bool {
        self.datas[data.ix()].lang == Some(Lang::Buf)
    }

    /// Whether a data type is a slice: a range of a buffer's slots, which is only ever behind a reference.
    pub fn is_slice(&self, data: DataId) -> bool {
        self.datas[data.ix()].lang == Some(Lang::Slice)
    }

    /// Whether a type is the byte: the primitive that the library declares as `Byte`, a word of 8 bits.
    pub fn is_byte(&self, id: TyId) -> bool {
        matches!(self.ty(id), Ty::Data(d) if self.is_byte_data(d))
    }

    /// Whether a data type is the byte primitive.
    pub fn is_byte_data(&self, data: DataId) -> bool {
        self.datas[data.ix()].lang == Some(Lang::Byte)
    }

    /// Whether a type is the unsigned 64-bit integer primitive (`lang "u64"`).
    pub fn is_u64(&self, id: TyId) -> bool {
        matches!(self.ty(id), Ty::Data(d) if self.is_u64_data(d))
    }

    /// Whether a data type is the unsigned 64-bit integer primitive.
    pub fn is_u64_data(&self, data: DataId) -> bool {
        self.datas[data.ix()].lang == Some(Lang::U64)
    }

    /// Whether a data type is the string: its value is a record of the bytes it is made of, which the
    /// printer reads as text.
    pub fn is_string_data(&self, data: DataId) -> bool {
        self.datas[data.ix()].lang == Some(Lang::String)
    }

    /// Whether an intrinsic is generic: one of its parameter or result types mentions a type parameter.
    /// A generic intrinsic is instantiated where it is called, as a generic function is.
    pub fn is_generic_intrinsic(&self, intrinsic: &Intrinsic) -> bool {
        intrinsic
            .params
            .iter()
            .chain(std::iter::once(&intrinsic.ret))
            .any(|&t| self.mentions_param(t))
    }

    /// Whether a type mentions a type parameter anywhere in it.
    pub fn mentions_param(&self, ty: TyId) -> bool {
        match self.ty(ty) {
            Ty::Param { .. } => true,
            Ty::Int | Ty::Data(_) | Ty::Fn => false,
            Ty::Ref(_, inner) => self.mentions_param(inner),
            Ty::Apply(head, arg) => self.mentions_param(head) || self.mentions_param(arg),
            Ty::Proj { of, .. } => self.mentions_param(of),
        }
    }

    pub fn is_tag_type(&self, data: DataId) -> bool {
        self.datas[data.ix()].tag
    }

    /// The type of field `field` of constructor `ctor` in a value of type `ty`: the declared field
    /// for a plain type, and for an applied type its sealed field. `None` when there is none.
    pub fn field_ty(&self, ty: TyId, ctor: CtorId, field: usize) -> Option<TyId> {
        match self.ty(ty) {
            Ty::Data(_) => self.fields_of(ctor).get(field).map(|f| f.ty),
            Ty::Apply(..) => {
                let tag = self.ctors[ctor.ix()].tag as usize;
                self.applied.get(&ty)?.fields.get(tag)?.get(field).copied()
            }
            _ => None,
        }
    }

    /// Declares an applied type, with its capability. Its fields are computed by
    /// [`Module::seal_applied`].
    pub fn declare_applied(&mut self, ty: TyId, owned: bool) {
        self.applied.entry(ty).or_insert(Applied {
            owned,
            fields: Vec::new(),
        });
    }

    /// Substitutes arguments for the parameters of a type, interning each new application. The
    /// walk is an explicit stack, so a type of any depth substitutes without recursion.
    pub fn subst(&mut self, ty: TyId, args: &[TyId]) -> TyId {
        let mut memo: HashMap<TyId, TyId> = HashMap::new();
        let mut stack = vec![(ty, false)];
        while let Some((t, ready)) = stack.pop() {
            if memo.contains_key(&t) {
                continue;
            }
            match self.ty(t) {
                Ty::Param { index } => {
                    let out = args.get(index as usize).copied().unwrap_or(t);
                    memo.insert(t, out);
                }
                Ty::Apply(f, a) if ready => {
                    let out = self.intern(Ty::Apply(memo[&f], memo[&a]));
                    memo.insert(t, out);
                }
                Ty::Ref(mode, inner) if ready => {
                    let out = self.intern(Ty::Ref(mode, memo[&inner]));
                    memo.insert(t, out);
                }
                Ty::Apply(f, a) => {
                    stack.push((t, true));
                    stack.push((a, false));
                    stack.push((f, false));
                }
                Ty::Ref(_, inner) => {
                    stack.push((t, true));
                    stack.push((inner, false));
                }
                Ty::Proj {
                    trait_def,
                    slot,
                    of,
                } if ready => {
                    let out = self.intern(Ty::Proj {
                        trait_def,
                        slot,
                        of: memo[&of],
                    });
                    memo.insert(t, out);
                }
                Ty::Proj { of, .. } => {
                    stack.push((t, true));
                    stack.push((of, false));
                }
                Ty::Int | Ty::Data(_) | Ty::Fn => {
                    memo.insert(t, t);
                }
            }
        }
        memo[&ty]
    }

    /// Whether `ty` is `pattern` with the arguments substituted for its parameters. A parameter with
    /// no argument stands for itself, so a type of the body that mentions it is compared as it is.
    /// Both are compared structurally, so nothing is interned.
    pub fn is_instance(&self, ty: TyId, pattern: TyId, args: &[TyId]) -> bool {
        let mut stack = vec![(ty, pattern)];
        while let Some((t, p)) = stack.pop() {
            if let Ty::Param { index } = self.ty(p) {
                let want = args.get(index as usize).copied().unwrap_or(p);
                if t != want {
                    return false;
                }
                continue;
            }
            match (self.ty(t), self.ty(p)) {
                (Ty::Apply(f, a), Ty::Apply(g, b)) => {
                    stack.push((f, g));
                    stack.push((a, b));
                }
                (Ty::Ref(m, x), Ty::Ref(n, y)) if m == n => stack.push((x, y)),
                (
                    Ty::Proj {
                        trait_def: t1,
                        slot: s1,
                        of: x,
                    },
                    Ty::Proj {
                        trait_def: t2,
                        slot: s2,
                        of: y,
                    },
                ) if t1 == t2 && s1 == s2 => stack.push((x, y)),
                (x, y) if x == y => {}
                _ => return false,
            }
        }
        true
    }

    /// Computes the field types of every declared applied type, and checks that every type they
    /// need is declared too. Every applied type the module interns must be declared, so the set is
    /// finite: an expansion that is not declared is an error, which is how an applied type that
    /// instantiates without bound is refused.
    pub fn seal_applied(&mut self) -> Result<(), String> {
        let mut declared: Vec<TyId> = self.applied.keys().copied().collect();
        declared.sort_unstable();
        for &t in &declared {
            let (head, args) = self.spine(t);
            let Ty::Data(d) = self.ty(head) else {
                return Err(format!("applied type {t:?} has no data type at its head"));
            };
            let params = self.datas[d.ix()].param_names.len();
            if args.len() != params {
                return Err(format!(
                    "`{}` is applied to {} arguments, and takes {params}",
                    self.name(self.datas[d.ix()].name),
                    args.len()
                ));
            }
            let ctors = self.datas[d.ix()].ctors;
            let mut fields = Vec::new();
            for c in ctors.ix() {
                let template: Vec<TyId> = self.ctors[c]
                    .fields
                    .ix()
                    .map(|f| self.fields[f].ty)
                    .collect();
                fields.push(
                    template
                        .into_iter()
                        .map(|ty| self.subst(ty, &args))
                        .collect(),
                );
            }
            self.applied.get_mut(&t).expect("declared above").fields = fields;
        }
        // A partial application, such as `Pair[Int]` on the way to `Pair[Int, Bool]`, is interned as
        // a type but is no value's type, so only the saturated ones need a declaration.
        for t in 0..self.types.len() {
            let t = TyId(t as u32);
            if matches!(self.ty(t), Ty::Apply(..))
                && self.is_saturated(t)
                && !self.applied.contains_key(&t)
            {
                return Err(format!(
                    "the applied type `{}` is used but not declared",
                    self.show(t)
                ));
            }
        }
        Ok(())
    }

    /// Whether an application has all the arguments its data type takes.
    pub fn is_saturated(&self, ty: TyId) -> bool {
        let (head, args) = self.spine(ty);
        match self.ty(head) {
            Ty::Data(d) => args.len() == self.datas[d.ix()].param_names.len(),
            _ => false,
        }
    }

    /// Renders a type for a message or the textual form.
    pub fn show(&self, ty: TyId) -> String {
        match self.ty(ty) {
            Ty::Int => "Int".to_owned(),
            Ty::Data(d) => self.name(self.datas[d.ix()].name).to_owned(),
            Ty::Param { index } => format!("${index}"),
            Ty::Proj {
                trait_def,
                slot,
                of,
            } => {
                format!("{}.{trait_def}#{slot}", self.show(of))
            }
            Ty::Ref(mode, inner) => format!("ref[{}] {}", mode.word(), self.show(inner)),
            Ty::Apply(..) => {
                let (head, args) = self.spine(ty);
                let args: Vec<String> = args.into_iter().map(|a| self.show(a)).collect();
                format!("{}[{}]", self.show(head), args.join(", "))
            }
            Ty::Fn => "Fn".to_string(),
        }
    }

    /// Decides the data type's tag flag from its constructors. Called once each time a data type
    /// is defined, after its constructors are known.
    pub fn seal_data(&mut self, data: DataId) {
        let tag = self.expected_tag(data);
        self.datas[data.ix()].tag = tag;
    }

    /// Whether a data type is a tag: all its constructors are nullary. A buffer or a frozen buffer has
    /// no constructors, but it is a heap object, never a tag.
    pub fn expected_tag(&self, data: DataId) -> bool {
        !matches!(self.datas[data.ix()].lang, Some(Lang::Buf | Lang::Slice))
            && self.ctors_of(data).iter().all(|c| c.fields.len == 0)
    }
}
