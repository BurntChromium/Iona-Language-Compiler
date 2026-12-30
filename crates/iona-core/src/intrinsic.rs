//! The closed set of intrinsics: the operations the runtime implements. Each one's name, parameter
//! types, result type and identity are written once, in [`TABLE`].
//!
//! The reader checks every `intrinsic` declaration against this table: an unknown name, a wrong
//! arity or a wrong parameter or result type is a user diagnostic at the declaration. A
//! declaration that passes carries its [`Primitive`], and every later layer selects the operation
//! by that id. What each primitive computes is decided by the layer that lowers it, with one
//! exhaustive match over the ids.

/// A surface type an intrinsic may take or return. The surface has only `Int` and data types, and
/// `Bool` is the prelude's data type with two constructors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    Int,
    Bool,
}

/// The identity of an intrinsic in the closed set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    Sar,
    Eq,
    Lt,
    Le,
    Ltu,
    BufNew,
    BufCapacity,
    BufLen,
    BufPush,
    BufPop,
    BufGrow,
    BufDelete,
    BufAt,
    BufAtEdit,
    BufSlice,
    BufSliceEdit,
    SliceLen,
    SliceAt,
    SliceAtEdit,
    SliceSwap,
    SliceCopy,
    BytesCompare,
    SliceSplitMut,
    ByteToInt,
    ByteFromInt,
    U64FromInt,
    U64ToInt,
    IntToBytes,
    U64WrappingAdd,
    U64WrappingSub,
    U64WrappingMul,
    U64And,
    U64Or,
    U64Xor,
    U64Not,
    U64Shl,
    U64Shr,
    U64FoldMul,
    U64Eq,
    U64Lt,
    ChanSpawn,
    ChanSend,
    ChanRecv,
    ChanChoose,
    ChanOffer,
    ChanClose,
    TimerNew,
}

/// The shape of a type an intrinsic takes or returns. A scalar is what the runtime computes on
/// directly. The buffer shapes name a type by its lang role, and `Elem` is the element type, the
/// intrinsic's one type parameter, which is rigid in the declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// `Int`, `Bool`: a scalar. An `Int` parameter also takes a view of an `Int`.
    Scalar(Scalar),
    /// `Unit`, the empty value.
    Unit,
    /// The element type `T`.
    Elem,
    /// `Buf[T]` owned by value.
    Buf,
    /// `ref[m] Buf[T]` for the mode of the reference.
    BufRef(RefMode),
    /// `Option[T]`.
    Option,
    /// `Option[ref[m] T]` for the mode of the reference: a reference to an element.
    OptionRef(RefMode),
    /// `Result[Unit, T]`: the element given back when an operation fails.
    ResultElem,
    /// `Result[Unit, Buf[T]]`: the buffer given back when a delete fails.
    ResultBuf,
    /// `Slice[T]` owned by value.
    Slice,
    /// `ref[m] Slice[T]` for the mode of the reference: a view of a range of a buffer's slots.
    SliceRef(RefMode),
    /// `ref[m] Slice[Byte]` for the mode of the reference: a view of a range of a buffer of bytes.
    ByteSliceRef(RefMode),
    /// `Buf[Byte]` owned by value.
    ByteBuf,
    /// `Split[T]`: two disjoint slices produced by `slice_split_mut`.
    Split,
    /// `Byte`: an 8-bit unsigned integer value.
    Byte,
    /// `U64`: a 64-bit unsigned integer value.
    U64,
    /// `Chan[S]`: a linear binary session channel endpoint.
    Chan,
    /// `once fn (Chan[dual S]) -> Unit`: spawned child task entry closure.
    SpawnFn,
    /// `(T, Chan[S])`: value plus continuation endpoint returned by `chan_recv`.
    PairElemChan,
    /// `(Int, Chan[S])`: choice tag plus continuation endpoint returned by `chan_offer`.
    PairIntChan,
}

/// One row of the table: an intrinsic's identity, name and signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub prim: Primitive,
    pub name: &'static str,
    pub params: &'static [Shape],
    pub ret: Shape,
}

use Scalar::{Bool, Int};

use iona_base::{Code, Diagnostic, Span};

use crate::ids::TypeId;
use crate::lang::Lang;
use crate::program::{Named, Program};
use crate::types::{RefMode, Ty};

const INT2: &[Shape] = &[Shape::Scalar(Int), Shape::Scalar(Int)];
const INT1: &[Shape] = &[Shape::Scalar(Int)];
const BUF_VIEW: &[Shape] = &[Shape::BufRef(RefMode::View)];
const BUF_VIEW_INDEX: &[Shape] = &[Shape::BufRef(RefMode::View), Shape::Scalar(Int)];
const BUF_EDIT_INDEX: &[Shape] = &[Shape::BufRef(RefMode::Mut), Shape::Scalar(Int)];
const SLICE_VIEW: &[Shape] = &[Shape::SliceRef(RefMode::View)];
const BYTES_COMPARE: &[Shape] = &[
    Shape::ByteSliceRef(RefMode::View),
    Shape::ByteSliceRef(RefMode::View),
];
const SLICE_VIEW_INDEX: &[Shape] = &[Shape::SliceRef(RefMode::View), Shape::Scalar(Int)];
const SLICE_EDIT_INDEX: &[Shape] = &[Shape::SliceRef(RefMode::Mut), Shape::Scalar(Int)];
const SLICE_EDIT_TWO_INDEX: &[Shape] = &[
    Shape::SliceRef(RefMode::Mut),
    Shape::Scalar(Int),
    Shape::Scalar(Int),
];
const SLICE_COPY: &[Shape] = &[
    Shape::SliceRef(RefMode::View),
    Shape::SliceRef(RefMode::Mut),
];

/// The closed set. A name is in the set exactly when it has a row here.
pub const TABLE: &[Row] = &[
    Row {
        prim: Primitive::BufNew,
        name: "buf_new",
        params: INT1,
        ret: Shape::Buf,
    },
    Row {
        prim: Primitive::BufCapacity,
        name: "buf_capacity",
        params: BUF_VIEW,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::BufLen,
        name: "buf_len",
        params: BUF_VIEW,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::BufPush,
        name: "buf_push",
        params: &[Shape::BufRef(RefMode::Mut), Shape::Elem],
        ret: Shape::ResultElem,
    },
    Row {
        prim: Primitive::BufPop,
        name: "buf_pop",
        params: &[Shape::BufRef(RefMode::Mut)],
        ret: Shape::Option,
    },
    Row {
        prim: Primitive::BufGrow,
        name: "buf_grow",
        params: &[Shape::BufRef(RefMode::Mut), Shape::Scalar(Int)],
        ret: Shape::Unit,
    },
    Row {
        prim: Primitive::BufDelete,
        name: "buf_delete",
        params: &[Shape::Buf],
        ret: Shape::ResultBuf,
    },
    Row {
        prim: Primitive::BufAt,
        name: "buf_at",
        params: BUF_VIEW_INDEX,
        ret: Shape::OptionRef(RefMode::View),
    },
    Row {
        prim: Primitive::BufAtEdit,
        name: "buf_at_edit",
        params: BUF_EDIT_INDEX,
        ret: Shape::OptionRef(RefMode::Mut),
    },
    Row {
        prim: Primitive::BufSlice,
        name: "buf_slice",
        params: &[Shape::BufRef(RefMode::View)],
        ret: Shape::Slice,
    },
    Row {
        prim: Primitive::BufSliceEdit,
        name: "buf_slice_edit",
        params: &[Shape::BufRef(RefMode::Mut)],
        ret: Shape::Slice,
    },
    Row {
        prim: Primitive::SliceLen,
        name: "slice_len",
        params: SLICE_VIEW,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::SliceAt,
        name: "slice_at",
        params: SLICE_VIEW_INDEX,
        ret: Shape::OptionRef(RefMode::View),
    },
    Row {
        prim: Primitive::SliceAtEdit,
        name: "slice_at_edit",
        params: SLICE_EDIT_INDEX,
        ret: Shape::OptionRef(RefMode::Mut),
    },
    Row {
        prim: Primitive::SliceSwap,
        name: "slice_swap",
        params: SLICE_EDIT_TWO_INDEX,
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::SliceCopy,
        name: "slice_copy",
        params: SLICE_COPY,
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::BytesCompare,
        name: "bytes_compare",
        params: BYTES_COMPARE,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::SliceSplitMut,
        name: "slice_split_mut",
        params: SLICE_EDIT_INDEX,
        ret: Shape::Split,
    },
    Row {
        prim: Primitive::ByteToInt,
        name: "byte_to_int",
        params: &[Shape::Byte],
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::ByteFromInt,
        name: "byte_from_int",
        params: &[Shape::Scalar(Int)],
        ret: Shape::Byte,
    },
    Row {
        prim: Primitive::U64FromInt,
        name: "u64_from_int",
        params: &[Shape::Scalar(Int)],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64ToInt,
        name: "u64_to_int",
        params: &[Shape::U64],
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::IntToBytes,
        name: "int_to_bytes",
        params: &[Shape::Scalar(Int)],
        ret: Shape::ByteBuf,
    },
    Row {
        prim: Primitive::U64WrappingAdd,
        name: "u64_wrapping_add",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64WrappingSub,
        name: "u64_wrapping_sub",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64WrappingMul,
        name: "u64_wrapping_mul",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64And,
        name: "u64_and",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64Or,
        name: "u64_or",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64Xor,
        name: "u64_xor",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64Not,
        name: "u64_not",
        params: &[Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64Shl,
        name: "u64_shl",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64Shr,
        name: "u64_shr",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64FoldMul,
        name: "u64_fold_mul",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::U64,
    },
    Row {
        prim: Primitive::U64Eq,
        name: "u64_eq",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::U64Lt,
        name: "u64_lt",
        params: &[Shape::U64, Shape::U64],
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::ChanSpawn,
        name: "chan_spawn",
        params: &[Shape::SpawnFn],
        ret: Shape::Chan,
    },
    Row {
        prim: Primitive::ChanSend,
        name: "chan_send",
        params: &[Shape::Chan, Shape::Elem],
        ret: Shape::Chan,
    },
    Row {
        prim: Primitive::ChanRecv,
        name: "chan_recv",
        params: &[Shape::Chan],
        ret: Shape::PairElemChan,
    },
    Row {
        prim: Primitive::ChanChoose,
        name: "chan_choose",
        params: &[Shape::Chan, Shape::Scalar(Int)],
        ret: Shape::Chan,
    },
    Row {
        prim: Primitive::ChanOffer,
        name: "chan_offer",
        params: &[Shape::Chan],
        ret: Shape::PairIntChan,
    },
    Row {
        prim: Primitive::ChanClose,
        name: "chan_close",
        params: &[Shape::Chan],
        ret: Shape::Unit,
    },
    Row {
        prim: Primitive::TimerNew,
        name: "timer_new",
        params: INT1,
        ret: Shape::Chan,
    },
    Row {
        prim: Primitive::Add,
        name: "add",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Sub,
        name: "sub",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Mul,
        name: "mul",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Div,
        name: "div",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Rem,
        name: "rem",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Neg,
        name: "neg",
        params: INT1,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::And,
        name: "and",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Or,
        name: "or",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Xor,
        name: "xor",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Not,
        name: "not",
        params: INT1,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Shl,
        name: "shl",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Shr,
        name: "shr",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Sar,
        name: "sar",
        params: INT2,
        ret: Shape::Scalar(Int),
    },
    Row {
        prim: Primitive::Eq,
        name: "eq",
        params: INT2,
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::Lt,
        name: "lt",
        params: INT2,
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::Le,
        name: "le",
        params: INT2,
        ret: Shape::Scalar(Bool),
    },
    Row {
        prim: Primitive::Ltu,
        name: "ltu",
        params: INT2,
        ret: Shape::Scalar(Bool),
    },
];

impl Primitive {
    /// Whether the primitive is a buffer operation: the runtime's, over the element words of a buffer.
    pub fn is_buffer(self) -> bool {
        matches!(
            self,
            Primitive::BufNew
                | Primitive::BufCapacity
                | Primitive::BufLen
                | Primitive::BufPush
                | Primitive::BufPop
                | Primitive::BufGrow
                | Primitive::BufDelete
                | Primitive::BufAt
                | Primitive::BufAtEdit
                | Primitive::BufSlice
                | Primitive::BufSliceEdit
                | Primitive::SliceLen
                | Primitive::SliceAt
                | Primitive::SliceAtEdit
                | Primitive::SliceSwap
                | Primitive::SliceCopy
                | Primitive::SliceSplitMut
        )
    }

    /// The row of this primitive. Every primitive has one; a unit test checks that.
    pub fn row(self) -> &'static Row {
        TABLE
            .iter()
            .find(|row| row.prim == self)
            .expect("every primitive has a row in TABLE")
    }

    /// The name the surface uses.
    pub fn name(self) -> &'static str {
        self.row().name
    }

    /// The primitive a name denotes, if the name is in the closed set.
    pub fn from_name(name: &str) -> Option<Primitive> {
        TABLE
            .iter()
            .find(|row| row.name == name)
            .map(|row| row.prim)
    }
}

/// The structure of a type, as a shape check reads it. Each layer has its own type ids, so the
/// check is written once over this view and each layer supplies one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TyView<I> {
    Int,
    Data,
    /// A type parameter, by its position in the declaration.
    Param(u32),
    /// The application of a type constructor to one argument.
    Apply(I, I),
    Ref(RefMode, I),
    /// Any other type: no shape matches it.
    Other,
}

/// The types of one layer, seen through [`TyView`], so the core's declarations and SIR's
/// instances are checked by one rule.
pub trait ShapeTypes {
    type Id: Copy + Eq;
    fn view(&self, ty: Self::Id) -> TyView<Self::Id>;
    /// Whether the type is the data type that marks `role`.
    fn is_role(&self, ty: Self::Id, role: Lang) -> bool;
    /// The head and the arguments of an applied type, when it is one: `Result[A, B]` is
    /// `(Result, [A, B])`. A layer that represents an application another way overrides this.
    fn applied(&self, ty: Self::Id) -> Option<(Self::Id, Vec<Self::Id>)> {
        let mut args = Vec::new();
        let mut current = ty;
        while let TyView::Apply(f, a) = self.view(current) {
            args.push(a);
            current = f;
        }
        if args.is_empty() {
            return None;
        }
        args.reverse();
        Some((current, args))
    }
}

/// Matches types against shapes. The element type `T` of a declaration is rigid: it is the
/// declaration's own parameter, `Param(0)`. An instance of a generic intrinsic has a concrete
/// element type instead, which is bound by its first occurrence and must agree everywhere after.
pub struct Matcher<'a, S: ShapeTypes> {
    types: &'a S,
    rigid: bool,
    elem: Option<S::Id>,
}

impl<'a, S: ShapeTypes> Matcher<'a, S> {
    /// The matcher of a declaration, whose element type is its parameter.
    pub fn declaration(types: &'a S) -> Self {
        Matcher {
            types,
            rigid: true,
            elem: None,
        }
    }

    /// The matcher of an instance, whose element type is whatever it was instantiated at.
    pub fn instance(types: &'a S) -> Self {
        Matcher {
            types,
            rigid: false,
            elem: None,
        }
    }

    /// Whether the parameter and result types have the shapes of a row. A parameter of an `Int`
    /// shape also takes a view of an `Int`.
    pub fn signature(&mut self, row: &Row, params: &[S::Id], ret: S::Id) -> bool {
        params.len() == row.params.len()
            && params
                .iter()
                .zip(row.params)
                .all(|(&ty, &want)| self.matches(ty, want, true))
            && self.matches(ret, row.ret, false)
    }

    /// Whether a type has a shape. `param` is set for a parameter, which may be a view of an `Int`.
    pub fn matches(&mut self, ty: S::Id, shape: Shape, param: bool) -> bool {
        let types = self.types;
        match shape {
            Shape::Scalar(Int) => match types.view(ty) {
                TyView::Int => true,
                TyView::Ref(RefMode::View, inner) => {
                    param && matches!(types.view(inner), TyView::Int)
                }
                _ => false,
            },
            Shape::Scalar(Bool) => types.is_role(ty, Lang::Bool),
            Shape::Unit => types.is_role(ty, Lang::Unit),
            Shape::Elem => self.elem(ty),
            Shape::ByteSliceRef(mode) => match types.view(ty) {
                TyView::Ref(m, inner) => m == mode && self.byte_slice(inner),
                _ => false,
            },
            Shape::Buf => self.buf_of_elem(ty),
            Shape::BufRef(mode) => match types.view(ty) {
                TyView::Ref(m, inner) => m == mode && self.buf_of_elem(inner),
                _ => false,
            },
            Shape::Option => match types.applied(ty) {
                Some((head, args)) if args.len() == 1 => {
                    types.is_role(head, Lang::Option) && self.matches(args[0], Shape::Elem, false)
                }
                _ => false,
            },
            Shape::OptionRef(mode) => match types.applied(ty) {
                Some((head, args)) if args.len() == 1 => {
                    types.is_role(head, Lang::Option)
                        && match types.view(args[0]) {
                            TyView::Ref(m, inner) => {
                                m == mode && self.matches(inner, Shape::Elem, false)
                            }
                            _ => false,
                        }
                }
                _ => false,
            },
            Shape::ResultElem => self.result_of(ty, Shape::Unit, Shape::Elem),
            Shape::ResultBuf => self.result_of(ty, Shape::Unit, Shape::Buf),
            Shape::Slice => self.slice_of_elem(ty),
            Shape::SliceRef(mode) => match types.view(ty) {
                TyView::Ref(m, inner) => m == mode && self.slice_of_elem(inner),
                _ => false,
            },
            Shape::Split => match types.applied(ty) {
                Some((head, args)) if args.len() == 1 => {
                    types.is_role(head, Lang::Split) && self.matches(args[0], Shape::Elem, false)
                }
                _ => false,
            },
            Shape::Byte => types.is_role(ty, Lang::Byte),
            Shape::ByteBuf => match types.applied(ty) {
                Some((head, args)) if args.len() == 1 => {
                    types.is_role(head, Lang::Buf) && types.is_role(args[0], Lang::Byte)
                }
                _ => false,
            },
            Shape::U64 => types.is_role(ty, Lang::U64),
            Shape::Chan => match types.applied(ty) {
                Some((head, args)) => args.len() == 1 && types.is_role(head, Lang::Chan),
                None => false,
            },
            // Detailed closure / tuple-endpoint signatures are checked in `iona-infer`.
            Shape::SpawnFn | Shape::PairElemChan | Shape::PairIntChan => true,
        }
    }

    fn elem(&mut self, ty: S::Id) -> bool {
        if self.rigid {
            return matches!(self.types.view(ty), TyView::Param(0));
        }
        match self.elem {
            Some(bound) => bound == ty,
            None => {
                self.elem = Some(ty);
                true
            }
        }
    }

    /// `Result[ok, err]`, with each argument of the given shape.
    fn result_of(&mut self, ty: S::Id, ok: Shape, err: Shape) -> bool {
        let types = self.types;
        match types.applied(ty) {
            Some((head, args)) if args.len() == 2 => {
                types.is_role(head, Lang::Result)
                    && self.matches(args[0], ok, false)
                    && self.matches(args[1], err, false)
            }
            _ => false,
        }
    }

    /// Whether a type is `Slice[T]` for the element `T`.
    fn slice_of_elem(&mut self, ty: S::Id) -> bool {
        let types = self.types;
        match types.applied(ty) {
            Some((head, args)) if args.len() == 1 => {
                types.is_role(head, Lang::Slice) && self.matches(args[0], Shape::Elem, false)
            }
            _ => false,
        }
    }

    /// Whether a type is `Slice[Byte]`.
    fn byte_slice(&mut self, ty: S::Id) -> bool {
        let types = self.types;
        match types.applied(ty) {
            Some((head, args)) if args.len() == 1 => {
                types.is_role(head, Lang::Slice) && types.is_role(args[0], Lang::Byte)
            }
            _ => false,
        }
    }

    /// Whether a type is `Buf[T]` for the element `T`.
    fn buf_of_elem(&mut self, ty: S::Id) -> bool {
        let types = self.types;
        match types.applied(ty) {
            Some((head, args)) if args.len() == 1 => {
                types.is_role(head, Lang::Buf) && self.matches(args[0], Shape::Elem, false)
            }
            _ => false,
        }
    }
}

/// Checks an intrinsic declaration against the closed table: its name, its arity, and the shape of
/// each parameter and of the result. The reader and the desugarer both check their declarations
/// here, so one rule decides which intrinsics exist and what each takes. A declaration that passes
/// names its primitive. `None` is returned when a type the declaration mentions is an error that is
/// already reported, so a check against it is suppressed; any other mismatch is the diagnostic at
/// the declaration.
pub fn check_declaration(
    program: &Program,
    name: &str,
    span: Span,
    params: &[Named],
    ret: Option<TypeId>,
) -> Result<Option<Primitive>, Box<Diagnostic>> {
    let Some(row) = TABLE.iter().find(|row| row.name == name) else {
        let known: Vec<&str> = TABLE.iter().map(|row| row.name).collect();
        return Err(Box::new(
            Diagnostic::new(Code::UnknownName, format!("no intrinsic named `{name}`"))
                .with_primary(span, "this intrinsic is not in the runtime's set")
                .with_note(format!("the intrinsics are: {}", known.join(", "))),
        ));
    };
    let expected = format!(
        "({}) -> {}",
        row.params
            .iter()
            .map(|s| shape_name(*s))
            .collect::<Vec<_>>()
            .join(", "),
        shape_name(row.ret)
    );
    if params.len() != row.params.len() {
        return Err(Box::new(
            Diagnostic::new(
                Code::WrongArgumentCount,
                format!(
                    "intrinsic `{name}` takes {} parameters, not {}",
                    row.params.len(),
                    params.len()
                ),
            )
            .with_primary(span, "this declaration has the wrong number of parameters")
            .with_note(format!("the signature of `{name}` is {expected}")),
        ));
    }
    let Some(ret) = ret else { return Ok(None) };
    let Some(param_tys) = params.iter().map(|p| p.ty).collect::<Option<Vec<TypeId>>>() else {
        return Ok(None);
    };
    if !Matcher::declaration(&Declared(program)).signature(row, &param_tys, ret) {
        return Err(Box::new(
            Diagnostic::new(
                Code::TypeMismatch,
                format!("intrinsic `{name}` has the wrong signature"),
            )
            .with_primary(span, "this declaration's types are not the runtime's")
            .with_note(format!("the signature of `{name}` is {expected}")),
        ));
    }
    Ok(Some(row.prim))
}

/// The core's types, as a shape check reads them: the type ids of one program.
struct Declared<'a>(&'a Program);

impl ShapeTypes for Declared<'_> {
    type Id = TypeId;

    fn view(&self, ty: TypeId) -> TyView<TypeId> {
        match self.0.types.get(ty) {
            Ty::Int => TyView::Int,
            Ty::Data(_) => TyView::Data,
            Ty::Param { index, .. } => TyView::Param(index),
            Ty::Apply(f, a) => TyView::Apply(f, a),
            Ty::Ref(mode, inner) => TyView::Ref(mode, inner),
            _ => TyView::Other,
        }
    }

    fn is_role(&self, ty: TypeId, role: Lang) -> bool {
        matches!(self.0.types.get(ty), Ty::Data(d) if Some(d) == self.0.lang.get(role))
    }
}

/// The surface name of a shape, as a signature in a diagnostic writes it.
fn shape_name(shape: Shape) -> &'static str {
    match shape {
        Shape::Scalar(Int) => "Int",
        Shape::Scalar(Bool) => "Bool",
        Shape::Unit => "Unit",
        Shape::Elem => "T",
        Shape::Buf => "Buf[T]",
        Shape::Slice => "Slice[T]",
        Shape::SliceRef(RefMode::View) => "view Slice[T]",
        Shape::SliceRef(RefMode::Mut) => "edit Slice[T]",
        Shape::ByteSliceRef(RefMode::View) => "view Slice[Byte]",
        Shape::ByteSliceRef(RefMode::Mut) => "edit Slice[Byte]",
        Shape::BufRef(RefMode::View) => "view Buf[T]",
        Shape::BufRef(RefMode::Mut) => "edit Buf[T]",
        Shape::Option => "Option[T]",
        Shape::OptionRef(RefMode::View) => "Option[view T]",
        Shape::OptionRef(RefMode::Mut) => "Option[edit T]",
        Shape::ResultElem => "Result[Unit, T]",
        Shape::ResultBuf => "Result[Unit, Buf[T]]",
        Shape::Split => "Split[T]",
        Shape::Byte => "Byte",
        Shape::ByteBuf => "Buf[Byte]",
        Shape::U64 => "U64",
        Shape::Chan => "Chan[S]",
        Shape::SpawnFn => "once fn (Chan[dual S]) -> Unit",
        Shape::PairElemChan => "(T, Chan[S])",
        Shape::PairIntChan => "(Int, Chan[S])",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_unique_and_round_trip() {
        for row in TABLE {
            assert_eq!(Primitive::from_name(row.name), Some(row.prim));
            assert_eq!(row.prim.name(), row.name);
            assert_eq!(TABLE.iter().filter(|r| r.name == row.name).count(), 1);
        }
        assert_eq!(Primitive::from_name("fadd"), None);
    }
}
