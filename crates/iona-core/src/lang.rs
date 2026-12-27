//! Lang items: the prelude's data types that the compiler's own rules name. A data type is a lang
//! item when a `lang` marker in the prelude says which role it plays, and no layer finds one by
//! its name.

use crate::ids::DefId;

/// A lang role: what a marked data type is to the compiler. The set is closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang {
    /// The type of a value that carries no information. One constructor, with no fields.
    Unit,
    /// The type of a comparison's result. Two constructors, with no fields: the first is false
    /// and the second is true, so a value is the word 0 or 1.
    Bool,
}

impl Lang {
    /// Every role, in declaration order.
    pub const ALL: [Lang; 2] = [Lang::Unit, Lang::Bool];

    /// The role's word in a `lang` marker, in the core and in SIR.
    pub fn word(self) -> &'static str {
        match self {
            Lang::Unit => "unit",
            Lang::Bool => "bool",
        }
    }

    /// The role with the given word, if there is one.
    pub fn from_word(word: &str) -> Option<Lang> {
        Lang::ALL.iter().copied().find(|lang| lang.word() == word)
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
