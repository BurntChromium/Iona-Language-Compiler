//! Lang items: the prelude's data types that the compiler's own rules name. A data type is a lang
//! item when a `lang` marker in the prelude says which role it plays, and no layer finds one by
//! its name.

use iona_base::LangRole;

use crate::ids::DefId;

/// A lang role the core reads: a data type the compiler's core rules name. The words and the
/// full role set are [`LangRole`], the one table in `iona-base`; the core takes the roles it uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang {
    /// The type of a value that carries no information. One constructor, with no fields.
    Unit,
    /// The type of a comparison's result. Two constructors, with no fields: the first is false
    /// and the second is true, so a value is the word 0 or 1.
    Bool,
    /// The type with no values. It has no constructors; a type parameter that nothing constrains is
    /// given it.
    Never,
    /// The type of a fallible value: `Ok` with the value, then `Err` with the error. The postfix `?`
    /// is a match on it, and returns its `Err` from the function.
    Result,
}

impl Lang {
    /// Every role the core reads, in declaration order.
    pub const ALL: [Lang; 4] = [Lang::Unit, Lang::Bool, Lang::Never, Lang::Result];

    /// The shared role this one is.
    pub fn role(self) -> LangRole {
        match self {
            Lang::Unit => LangRole::Unit,
            Lang::Bool => LangRole::Bool,
            Lang::Never => LangRole::Never,
            Lang::Result => LangRole::Result,
        }
    }

    /// The role's word in a `lang` marker, in the core and in SIR.
    pub fn word(self) -> &'static str {
        self.role().word()
    }

    /// The role with the given word, if the core reads one.
    pub fn from_word(word: &str) -> Option<Lang> {
        let role = LangRole::from_word(word)?;
        Lang::ALL.iter().copied().find(|lang| lang.role() == role)
    }
}

/// The lang items of a program: the data type each role marks, by role.
#[derive(Clone, Debug, Default)]
pub struct LangItems {
    defs: [Option<DefId>; Lang::ALL.len()],
}

impl LangItems {
    /// The data type a role marks, once the program is read.
    pub fn get(&self, lang: Lang) -> Option<DefId> {
        self.defs[lang as usize]
    }

    /// The role a data type marks, if it marks one.
    pub fn role_of(&self, def: DefId) -> Option<Lang> {
        Lang::ALL
            .iter()
            .copied()
            .find(|&lang| self.get(lang) == Some(def))
    }

    /// Marks `def` as the data type of a role. A caller that builds a program itself sets each role once.
    pub fn set(&mut self, lang: Lang, def: DefId) {
        self.defs[lang as usize] = Some(def);
    }
}
