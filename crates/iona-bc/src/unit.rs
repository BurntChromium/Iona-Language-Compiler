//! The unit: the in-memory form of one compiled module.
//!
//! A unit is what the compiler emits and the VM loads. Its fields hold strings and vectors, so
//! it can be built, printed and compared without the binary codec. The codec in [`crate::codec`]
//! turns it into bytes, and [`crate::verify::verify`] checks it before anything runs.

use crate::runtime::Runtime;

/// A stop: a limit of the machine or its configuration was reached, so the invocation ends.
///
/// The set is closed. A program cannot catch a stop, and every stop is reported with the limit
/// that caused it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopCode {
    /// The heap's byte limit or its handle space is exhausted.
    HeapExhausted,
    /// The frame, register or slot stack exceeds its configured limit.
    StackExhausted,
    /// The run's step budget is spent. It is checked at calls and backward jumps, where the
    /// interrupt flag is checked by the design, so it also ends a runaway loop.
    Interrupted,
}

impl StopCode {
    /// The name the assembler's expectations and the reports use.
    pub fn name(self) -> &'static str {
        match self {
            StopCode::HeapExhausted => "heap-exhausted",
            StopCode::StackExhausted => "stack-exhausted",
            StopCode::Interrupted => "interrupted",
        }
    }
}

/// A source span: a byte range of a named file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Span {
    pub file: String,
    pub start: u32,
    pub end: u32,
}

/// The layout of a heap object: its size, alignment and the offsets of its pointer words.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Layout {
    pub name: String,
    pub size: u32,
    /// A power of two.
    pub align: u32,
    /// Offsets of the pointer words, each 8-aligned, below `size`, in increasing order.
    pub pointers: Vec<u32>,
}

/// A stack slot of a function: a region of the frame addressed with `SLOT`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Slot {
    pub name: String,
    pub size: u32,
    /// A power of two.
    pub align: u32,
}

/// A function: its signature, its frame, and its code.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    /// The parameters are in `r0` up to `r(params - 1)` on entry.
    pub params: u16,
    /// The results are in `r0` up to `r(results - 1)` on return.
    pub results: u16,
    /// The number of registers in the frame, at most 256.
    pub regs: u16,
    pub slots: Vec<Slot>,
    /// The instruction words, in order.
    pub code: Vec<u32>,
}

/// A jump table: the targets of a `SWITCH`, indexed by the selector.
///
/// Targets are word offsets from the start of the owning function's code. The selector `v`
/// goes to `targets[v]` when it is less than the table's length, and to `default` otherwise.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JumpTable {
    /// The function whose `SWITCH` uses this table. Only that function may use it.
    pub owner: u32,
    pub default: u32,
    pub targets: Vec<u32>,
}

/// An import of a function from another unit. Linking is not supported yet, so a unit with
/// imports does not load.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FunctionImport {
    pub module: String,
    pub name: String,
    pub hash: u64,
}

/// An intrinsic the unit calls with `INTR`: its name, its signature hash, and the runtime
/// operation it is, if the runtime implements one of that name. The VM runs the operation by its
/// id, and the id's signature is the runtime table's.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Intrinsic {
    pub name: String,
    pub hash: u64,
    pub runtime: Option<Runtime>,
}

impl Intrinsic {
    /// An intrinsic with this name and signature hash. Its runtime operation is the one the name
    /// denotes, so the name is the only place the link is made.
    pub fn new(name: String, hash: u64) -> Intrinsic {
        let runtime = Runtime::from_name(&name);
        Intrinsic {
            name,
            hash,
            runtime,
        }
    }
}

/// An entry point: a function the host may invoke, with the effect atoms its row requires.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Entry {
    pub name: String,
    pub function: u32,
    /// Indices into the unit's atom table.
    pub atoms: Vec<u32>,
    /// The type of the entry's result, for printing it. `None` when the result is not printed.
    /// When it is given, the function returns exactly one word.
    pub result: Option<DescTy>,
}

/// The offset of a heap object's tag word, which holds its constructor's tag.
pub const TAG_OFFSET: u32 = 0;

/// The byte offset of field `index` in a heap object: the word after the tag word, and then one
/// word per field.
pub fn field_offset(index: usize) -> u32 {
    8 * (index as u32 + 1)
}

/// The type of a value, as the printer needs it. A word of type `Int` is a signed integer, a
/// `Ref` is opaque, and a `Data` value is an index into the unit's type table.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DescTy {
    #[default]
    Int,
    /// The index of the data type in [`Unit::types`].
    Data(u32),
    Ref,
    /// A string: a value of the string type, which the printer prints as its text.
    Str,
    /// A byte: an 8-bit unsigned integer stored unboxed in `[0, 255]`.
    Byte,
    /// An unsigned 64-bit integer stored unboxed as one 64-bit word.
    U64,
}

impl DescTy {
    /// The word that names the integer type in the textual forms.
    pub const INT_WORD: &'static str = "int";
    /// The word that names the reference type in the textual forms.
    pub const REF_WORD: &'static str = "ref";
    /// The word that names the string type in the textual forms.
    pub const STR_WORD: &'static str = "str";
    /// The word that names the byte type in the textual forms.
    pub const BYTE_WORD: &'static str = "byte";
    /// The word that names the unsigned 64-bit integer type in the textual forms.
    pub const U64_WORD: &'static str = "u64";

    /// The scalar or reference type a word names, if it is one of the keywords. A data type is
    /// named by its declaration, not by a keyword.
    pub fn from_keyword(word: &str) -> Option<DescTy> {
        match word {
            Self::INT_WORD => Some(DescTy::Int),
            Self::REF_WORD => Some(DescTy::Ref),
            Self::STR_WORD => Some(DescTy::Str),
            Self::BYTE_WORD => Some(DescTy::Byte),
            Self::U64_WORD => Some(DescTy::U64),
            _ => None,
        }
    }
}

/// A field of a constructor: its name and its type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FieldDesc {
    pub name: String,
    pub ty: DescTy,
}

/// A constructor of a data type. Its position in the type's constructors is its tag.
///
/// A data type is either all-nullary, so that a value is the tag word and every `layout` is
/// `None`, or a heap type, so that every `layout` is `Some` and a value is a pointer to an object
/// whose word 0 is the tag and whose field `i` is at [`field_offset`]`(i)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CtorDesc {
    pub name: String,
    /// The index of the constructor's layout in [`Unit::layouts`], for a heap type.
    pub layout: Option<u32>,
    pub fields: Vec<FieldDesc>,
}

/// A data type's description: its name and its constructors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TypeDesc {
    pub name: String,
    pub constructors: Vec<CtorDesc>,
}

/// A source span of one instruction: the function, the word offset of the instruction from the
/// start of the function's code, and the span.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DebugEntry {
    pub function: u32,
    pub offset: u32,
    pub span: Span,
}

/// A compiled module.
///
/// **Choice (not in the design).** The debug table is one list, sorted by function and then by
/// offset, not one table per function. The binary format keeps the same order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Unit {
    pub module: String,
    /// A hash of the module's interface, checked by linking when linking exists.
    pub interface_hash: u64,
    pub layouts: Vec<Layout>,
    pub constants: Vec<u64>,
    pub functions: Vec<Function>,
    pub tables: Vec<JumpTable>,
    pub function_imports: Vec<FunctionImport>,
    pub intrinsics: Vec<Intrinsic>,
    pub atoms: Vec<String>,
    pub entries: Vec<Entry>,
    /// The data types, for printing values. A type's index is the `Data` index of its values.
    pub types: Vec<TypeDesc>,
    /// Host resource provider vtables used by `pushprov`.
    pub providers: Vec<ProviderTable>,
    /// Host resource declarations referenced by `hostcall`, indexed by the upper 16 bits.
    pub resources: Vec<ResourceDesc>,
    pub debug: Vec<DebugEntry>,
}

/// A host resource provider vtable referenced by `pushprov`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProviderTable {
    /// Resource identifier matching the upper 16 bits of `hostcall`'s immediate.
    pub resource: u32,
    /// Bytecode function indices for each resource operation, in declaration order.
    pub methods: Vec<u32>,
}

/// A host resource descriptor referenced by `hostcall` for default backend resolution at load time.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceDesc {
    /// Resource name (e.g. `console`, `file`, `env`, `rand`).
    pub name: String,
    /// Operation names in declaration order (indexed by the lower 16 bits of `hostcall`).
    pub ops: Vec<String>,
}
