//! The parse tree: postorder columns of kind, token and subtree size.

use crate::token::TokenId;

/// The kind of a node. Each kind's children are listed in its doc comment, in source order.
/// "Intro" marks a leaf that opens the construct: a keyword (`Kw`) or a name, which the parser
/// sees first. A child written `[T]` is a run of zero or more children of that shape.
///
/// Leaves: `Name` (a LOWER or UPPER name), `Bind` (a LOWER name bound by a pattern or a lambda
/// parameter), `Wild` (`_`), `Unit` (`()`), `Int`, `Float`, `Str` (literals), `Kw` (a keyword
/// or `|`, which introduces its construct; its token says which), and `Error` (see below).
///
/// Types, expressions and patterns share some shapes. The parent kind says how a shape is read:
/// a `Path` under `Stage`, `Access` or `Record` is an expression, under `PatCtor` a pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum NodeKind {
    // Leaves.
    /// A LOWER or UPPER name. Token: the name.
    Name,
    /// A LOWER name bound by a pattern or a lambda parameter.
    Bind,
    /// `_`.
    Wild,
    /// `()`, as an expression, a pattern or a type.
    Unit,
    /// An integer literal. Token: the literal.
    Int,
    /// A float literal.
    Float,
    /// A string literal.
    Str,
    /// A keyword, or a `|` that introduces an arm or constructor. Token: the word or the bar.
    Kw,
    /// A construct that failed to parse. Children: the complete subtrees the construct did
    /// produce before the error, in order. Token: the first token of the construct.
    Error,

    // Module and items.
    /// The file. Children: `Import`, then items (`Item`), in order. Token: the first token.
    Module,
    /// `[pub] import mpath [as LOWER] [with renamed, ...]`. Token: the `pub` or the `import`.
    /// Children: `Kw` (pub)?, `Kw` (import), `Path`, `ImportAs`?, `ImportWith`?.
    Import,
    /// Children: `Kw` (as), `Name`.
    ImportAs,
    /// Token: the `with`. Children: `Kw` (with), `Renamed`s.
    ImportWith,
    /// `name [as name]`. Children: `Name`, then `Kw` (as) and `Name` when renamed.
    Renamed,
    /// One top-level item, a test body item or a member. Children: `LangItem`?, `Kw` (pub)?,
    /// `Kw` (opaque)?, then the declaration (`Fn`, `TypeDecl`, `Newtype`, `Alias`, `Session`,
    /// `Trait`, `Impl`, `Resource` or `Tests`).
    Item,
    /// `lang STRING`. Children: `Kw` (lang), `Str`.
    LangItem,
    /// `fn NAME [generics] params [-> result] [effects] [where] [= body]`. Children: `Kw` (fn),
    /// `Name`, `Generics`?, `Params`, `Result`?, `Effects`?, `Where`?, `Body`?.
    Fn,
    /// The parameters of a function or a resource operation. Token: the `(` (or the `fn`
    /// keyword when `()` is written). Children: `Param`s.
    Params,
    /// `(NAME : type)`. Children: `Name`, the type.
    Param,
    /// `[ GParam, ... ]`. Children: `GParam`s.
    Generics,
    /// `UPPER [: kind]`. Children: `Name`, the kind (a `Name` or `KindArrow`)?.
    GParam,
    /// `kind -> kind`, right associative. Token: the arrow. Children: the two kinds.
    KindArrow,
    /// `-> type`. Children: the type.
    Result,
    /// `!` or `!!`. Token: the bang. Children: `Row`? (absent for `!!`).
    Effects,
    /// A row: `{ entry, ... [| e] }` (children: `RowOp`, `RowAll`, `Path` for an UPPER entry, and optional `RowTail`) or a
    /// bare UPPER alias (child: `Path`). Token: the `{` or the UPPER name.
    Row,
    /// `resource.op["index"]`. Children: `Name` (resource), `Name` (operation), `Str`?.
    RowOp,
    /// `resource.*`. Children: `Name` (resource).
    RowAll,
    /// Open row tail `| e`. Token: the tail name (`e`). No children.
    RowTail,
    /// `where constraint, ...`. Children: constraints (`ConstraintBound`, `ConstraintEq`).
    Where,
    /// `type : bound + bound`. Children: the type, then `Path`s (bounds).
    ConstraintBound,
    /// `type == type`. Children: the two types.
    ConstraintEq,
    /// `= expr`. Children: the expression.
    Body,
    /// `derives bound, ...`. Children: `Kw` (derives), `Path`s.
    Derives,
    /// `type NAME [generics] [derives] { members }`, a record or a sum. Children: `Kw` (type),
    /// `Name`, `Generics`?, `Derives`?, then either `Field`s or `Ctor`/`CtorRecord`s, then
    /// `Member`s.
    TypeDecl,
    /// `type NAME [generics] = type [derives] [{ members }]`, a distinct type. Children: `Kw`
    /// (type), `Name`, `Generics`?, the type, `Derives`?, `Member`s.
    Newtype,
    /// `NAME : type` in a record. Children: `Name`, the type.
    Field,
    /// `| NAME type ...`, a constructor with positional fields. Children: `Kw` (|), `Name`,
    /// the types.
    Ctor,
    /// `| NAME { field, ... }`. Children: `Kw` (|), `Name`, `Field`s.
    CtorRecord,
    /// `[pub] fn ...` in a type body. Children: `Kw` (pub)?, `Fn`.
    Member,
    /// `alias NAME [generics] = (type | row)`. Children: `Kw` (alias), `Name`, `Generics`?, the
    /// type or the row.
    Alias,
    /// `session NAME [generics] = stype`. Children: `Kw` (session), `Name`, `Generics`?, the
    /// session type.
    Session,
    /// `send`/`recv` step. Children: `Kw` (send or recv), the message type, the rest of the
    /// session type. The session type is a chain of these, each nested in the one before.
    SStep,
    /// `choose`/`offer` NAME { arms }. Children: `Kw` (choose or offer), `Path`, `SArm`s.
    SChoice,
    /// `| UPPER -> stype`. Children: `Kw` (|), `Name`, the session type.
    SArm,
    /// `dual stype`. Children: `Kw` (dual), the session type.
    SDual,
    /// `trait NAME [generics] [where] { members }`. Children: `Kw` (trait), `Name`, `Generics`?,
    /// `Where`?, then `Fn`s and `AssocType`s.
    Trait,
    /// `type NAME [generics] [: kind]` in a trait, or `type NAME [generics] = type` in an impl.
    /// Children: `Kw` (type), `Name`, `Generics`?, then the kind or the type.
    AssocType,
    /// `impl [generics] trait for type [where] { members }`. Children: `Kw` (impl), `Generics`?,
    /// `TraitRef`, the type, `Where`?, then `Fn`s and `AssocType`s.
    Impl,
    /// The trait named in an impl. Children: `Path`.
    TraitRef,
    /// `resource NAME { operations }`. Children: `Kw` (resource), `Name`, then `ResOp`s and
    /// `Commute`s.
    Resource,
    /// `fn NAME [ [index] ] [params] -> type`. Children: `Kw` (fn), `Name`, `ResIndex`?,
    /// `Params`?, the type.
    ResOp,
    /// `[NAME : type]`. Children: `Name`, the type.
    ResIndex,
    /// `commute a, b`. Children: `Kw` (commute), `Name`s.
    Commute,
    /// `tests { items }`. Children: `Kw` (tests), then `Item`s and `Test`s.
    Tests,
    /// `test STRING block`. Children: `Kw` (test), `Str`, `Block`.
    Test,

    // Paths and types.
    /// A dotted name, optionally with type arguments after a segment. Children: `Name`s, and a
    /// `TypeArgs` after the segment it belongs to.
    Path,
    /// `[ targ, ... ]`. Token: the `[`. Children: types and rows.
    TypeArgs,
    /// `type | type | ...`, an error union. Children: the members.
    TyUnion,
    /// `view type` or `edit type`. Token: the keyword. Children: the referenced type.
    TyRef,
    /// `[once] [edit] fn (params) -> type [effects]`. Children: `Kw`s for the qualifiers and
    /// `fn`, then the parameter types, the result type, and `Effects`?.
    TyFn,
    /// `(type, type, ...)`. Children: the types.
    TyTuple,
    /// `dual type`. Children: `Kw` (dual), the type.
    TyDual,

    // Expressions.
    /// A binary operator (`+ - * / % == != < <= > >= and or`). Token: the operator. Children:
    /// the left and right operands.
    Binary,
    /// `place := value`. Children: the place, the value.
    Write,
    /// Prefix `-`. Children: the operand.
    Neg,
    /// `not`. Children: the operand.
    Not,
    /// `lhs |> stage |> ...`. Token: the first `|>`. Children: the left side, then each stage
    /// (a `Stage`, or a `Try` around one).
    Pipe,
    /// A pipeline stage: a name, then its arguments. Children: `Path`, arguments.
    Stage,
    /// `?` applied to the operand. Token: the `?`. Children: the operand.
    Try,
    /// A call: callee then arguments. Token: the callee's first token. Children: the callee,
    /// then the arguments.
    App,
    /// `base.name`, a field or method read. Token: the name. Children: the base, `Name`.
    Access,
    /// `base[index]`, an index into a value. Token: the `[`. Children: the base, the index.
    Index,
    /// `Path { field = value, ... }`. Children: `Path`, `FieldInit`s.
    Record,
    /// `name = value` in a record expression or pattern. Children: `Name`, the value.
    FieldInit,
    /// `{ items }`. Token: the `{`. Children: `Let`s and expressions.
    Block,
    /// `(a, b, ...)`. Children: the expressions.
    Tuple,
    /// `fn params -> body`. Children: `Kw` (fn), `LParam`s, the body.
    Lambda,
    /// `start .. end`. Token: the `..`. Children: `start`, `end`.
    Range,
    /// `for pattern in iter block`. Token: the `for`. Children: `Kw` (for), `pattern`, `iter`, `block`.
    For,
    /// `with resource = provider block`. Token: the `with`. Children: `Kw` (with), `Name`, `provider`, `block`.
    With,
    /// One lambda parameter. Children: `Bind`, `Wild`, `Unit` or a pattern, then `Ann`?.
    LParam,
    /// `match scrutinee { arms }`. Children: `Kw` (match), the scrutinee, `Arm`s.
    Match,
    /// `| pattern -> body`. Children: `Kw` (|), the pattern, the body.
    Arm,
    /// `select { arms }`. Children: `Kw` (select), `SelectArm`s.
    Select,
    /// One arm of a `select`: receive, offer, or timeout.
    SelectArm,
    /// `if cond block [else (block | if)]`. Children: `Kw` (if), the condition, the block, and
    /// the `Block` or nested `If` of the else branch, if any.
    If,
    /// `let pattern [: type] = value`. Children: `Kw` (let), the pattern, `Ann`?, the value.
    Let,
    /// `: type`. Token: the colon. Children: the type.
    Ann,

    // Patterns.
    /// A constructor pattern. Children: `Path`, then argument patterns.
    PatCtor,
    /// A record pattern. Children: `Path`, `PatField`s.
    PatRecord,
    /// `name = pattern`. Children: `Name`, the pattern.
    PatField,
    /// `(p, q, ...)`. Children: the patterns.
    PatTuple,
}

impl NodeKind {
    /// The kinds, in declaration order. Used to test the enum's shape.
    pub const COUNT: usize = NodeKind::PatTuple as usize + 1;
}

/// The parse tree: one entry per node in postorder. A node's children are the subtrees that
/// end just before it, and its `size` counts its own subtree, so the subtree of node `i` covers
/// `i + 1 - size[i] ..= i`. The last node is the root.
#[derive(Clone, Debug, Default)]
pub struct Tree {
    pub kinds: Vec<NodeKind>,
    pub tokens: Vec<TokenId>,
    pub sizes: Vec<u32>,
}

impl Tree {
    /// The number of nodes.
    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    /// Whether the tree has no nodes.
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    /// The index of the root, the last node.
    pub fn root(&self) -> Option<usize> {
        self.len().checked_sub(1)
    }

    /// The index where the subtree of node `i` begins.
    pub fn start(&self, i: usize) -> usize {
        i + 1 - self.sizes[i] as usize
    }

    /// The children of node `i`, in source order.
    pub fn children(&self, i: usize) -> Vec<usize> {
        let start = self.start(i);
        let mut children = Vec::new();
        let mut j = i;
        while j > start {
            j -= 1;
            children.push(j);
            j = self.start(j);
        }
        children.reverse();
        children
    }
}
