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
}

impl LangRole {
    /// Every role, in declaration order.
    pub const ALL: [LangRole; 13] = [
        LangRole::Bool,
        LangRole::Unit,
        LangRole::Option,
        LangRole::Result,
        LangRole::Never,
        LangRole::Eq,
        LangRole::Ord,
        LangRole::Add,
        LangRole::Sub,
        LangRole::Mul,
        LangRole::Div,
        LangRole::Rem,
        LangRole::Neg,
    ];
    /// The number of roles, for tables indexed by `role as usize`.
    pub const COUNT: usize = LangRole::ALL.len();

    /// The role's word in a `lang` marker.
    pub fn word(self) -> &'static str {
        match self {
            LangRole::Bool => "bool",
            LangRole::Unit => "unit",
            LangRole::Option => "option",
            LangRole::Result => "result",
            LangRole::Never => "never",
            LangRole::Eq => "eq",
            LangRole::Ord => "ord",
            LangRole::Add => "add",
            LangRole::Sub => "sub",
            LangRole::Mul => "mul",
            LangRole::Div => "div",
            LangRole::Rem => "rem",
            LangRole::Neg => "neg",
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
