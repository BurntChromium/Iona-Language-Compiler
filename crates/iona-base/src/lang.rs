//! The lang roles: the standard library's data types that the compiler's own rules name. A role's
//! word is the one a `lang` marker in the library states. This table is the one place the words
//! are written; the front end and the core each map their own subset of roles onto it.

/// A lang role: what a marked data type is to the compiler. The set is closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LangRole {
    Bool,
    Unit,
    Option,
    Result,
    Never,
    /// The owned buffer of a type's elements: a primitive whose instances the runtime builds. It is
    /// declared with no constructors and one type parameter, in the standard library's internals.
    Buf,
    /// A range of a buffer's full slots: a view of a buffer's contents, which exists only behind a
    /// reference. It is declared with no constructors and one type parameter, in the same internals.
    Slice,
    /// The byte: one of the compiler's primitive types, a plain value that fits in 8 bits. It is declared
    /// with no constructors and no type parameter, in the same internals, and a buffer of it takes one
    /// byte per element.
    Byte,
    /// The string: a `Bytes` that is valid UTF-8. It is declared in the standard library's `string`
    /// module, with one record constructor, and a string literal has this type.
    String,
    /// The function that starts a string literal's buffer of bytes, with room for a given count.
    StringNew,
    /// The function that adds a byte to a literal's buffer, growing it when it is full.
    StringPush,
    /// The function that freezes a literal's buffer into a `String`.
    StringFinish,
    /// The equality trait family: `==` and `!=` call its method.
    Eq,
    /// The order trait family: `<` and `<=` call its methods, and `>` and `>=` negate them.
    Ord,
    /// The addition trait family: `+`.
    Add,
    /// The subtraction trait family: `-`.
    Sub,
    /// The multiplication trait family: `*`.
    Mul,
    /// The division trait family: `/`.
    Div,
    /// The remainder trait family: `%`.
    Rem,
    /// The negation trait family: prefix `-`.
    Neg,
    /// Non-zero `Int` wrapper for total division and remainder (`/` and `%`).
    NonZeroInt,
    /// Two disjoint slices produced by `slice_split_mut`.
    Split,
    /// The unsigned 64-bit integer: a plain value stored unboxed as one 64-bit word.
    U64,
    /// A linear binary session channel endpoint (`Chan[S]`). Strict capability; never copied or
    /// implicitly dropped.
    Chan,
    /// The ROI index domain trait (`Index`): parses, orders (`covers`), and compares disjointness.
    Index,
}

impl LangRole {
    /// Every role, in declaration order.
    pub const ALL: [LangRole; 25] = [
        LangRole::Bool,
        LangRole::Unit,
        LangRole::Option,
        LangRole::Result,
        LangRole::Never,
        LangRole::Buf,
        LangRole::Slice,
        LangRole::Byte,
        LangRole::String,
        LangRole::StringNew,
        LangRole::StringPush,
        LangRole::StringFinish,
        LangRole::Eq,
        LangRole::Ord,
        LangRole::Add,
        LangRole::Sub,
        LangRole::Mul,
        LangRole::Div,
        LangRole::Rem,
        LangRole::Neg,
        LangRole::NonZeroInt,
        LangRole::Split,
        LangRole::U64,
        LangRole::Chan,
        LangRole::Index,
    ];
    /// The number of roles, for tables indexed by `role as usize`.
    pub const COUNT: usize = LangRole::ALL.len();

    /// Whether the standard library must declare this role. The buffers are declared only where the
    /// library's internals are imported, so their role is optional.
    pub fn optional_in_std(self) -> bool {
        matches!(
            self,
            LangRole::Buf
                | LangRole::Slice
                | LangRole::Byte
                | LangRole::String
                | LangRole::StringNew
                | LangRole::StringPush
                | LangRole::StringFinish
                | LangRole::NonZeroInt
                | LangRole::Split
                | LangRole::U64
                | LangRole::Chan
                | LangRole::Index
        )
    }

    /// The role's word in a `lang` marker.
    pub fn word(self) -> &'static str {
        match self {
            LangRole::Bool => "bool",
            LangRole::Unit => "unit",
            LangRole::Option => "option",
            LangRole::Result => "result",
            LangRole::Never => "never",
            LangRole::Buf => "buf",
            LangRole::Slice => "slice",
            LangRole::Byte => "byte",
            LangRole::String => "string",
            LangRole::StringNew => "string_new",
            LangRole::StringPush => "string_push",
            LangRole::StringFinish => "string_finish",
            LangRole::Eq => "eq",
            LangRole::Ord => "ord",
            LangRole::Add => "add",
            LangRole::Sub => "sub",
            LangRole::Mul => "mul",
            LangRole::Div => "div",
            LangRole::Rem => "rem",
            LangRole::Neg => "neg",
            LangRole::NonZeroInt => "non_zero_int",
            LangRole::Split => "split",
            LangRole::U64 => "u64",
            LangRole::Chan => "chan",
            LangRole::Index => "index",
        }
    }

    /// The role with the given word, if there is one.
    pub fn from_word(word: &str) -> Option<LangRole> {
        LangRole::ALL
            .iter()
            .copied()
            .find(|role| role.word() == word)
    }
}
