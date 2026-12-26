//! The identities the resolver hands out, the interner that names them, and the bounded
//! suggestion of a close name for an unknown one.

use std::collections::HashMap;

use iona_base::Span;

/// An interned name: a module segment, an identifier or a constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Sym(pub u32);

/// A definition: a module, function, type, constructor, field, and so on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DefId(pub u32);

/// A local binder: a parameter, a pattern variable or a resource index. Local ids index the
/// module's `locals` table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub u32);

/// A module of the program. Module `i` is `ModId(i)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModId(pub u32);

impl ModId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// What a name node refers to. Names that resolution does not decide (a field, a method, a
/// projection) are `Nothing`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Res {
    #[default]
    Nothing,
    Def(DefId),
    Local(LocalId),
    /// Two or more constructors of sum types share the name, and the use does not say which
    /// (`Type.Ctor` does). The index is into [`Resolution::candidates`](crate::Resolution); the
    /// candidates are the constructors, in binding order. Inference picks one by the expected type.
    Candidates(u32),
}

/// The table of interned names. A name is interned once; equal names have equal ids.
#[derive(Debug, Default)]
pub struct Interner {
    ids: HashMap<Box<str>, Sym>,
    strings: Vec<Box<str>>,
}

impl Interner {
    pub fn intern(&mut self, text: &str) -> Sym {
        if let Some(&sym) = self.ids.get(text) {
            return sym;
        }
        let sym = Sym(self.strings.len() as u32);
        let boxed: Box<str> = text.into();
        self.strings.push(boxed.clone());
        self.ids.insert(boxed, sym);
        sym
    }

    /// The id of a name that has been interned, if it has.
    pub fn find(&self, text: &str) -> Option<Sym> {
        self.ids.get(text).copied()
    }

    pub fn get(&self, sym: Sym) -> &str {
        self.strings.get(sym.0 as usize).map_or("", |s| &**s)
    }
}

/// The kinds of definition. A kind decides the namespace a definition is declared in: types,
/// traits, sessions, resources and aliases are in the type namespace, and everything else that
/// a module declares is in the value namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefKind {
    /// A module, bound by an `import` to its qualifier.
    Module,
    /// A function: a top-level function, a method of a type, a trait method or an impl method.
    Function,
    /// A record or a sum type.
    Type,
    /// A distinct type over another, `type Money = Int`.
    DistinctType,
    Alias,
    /// A constructor. A record's constructor, and a distinct type's, is named after the type.
    Constructor,
    /// A field of a record, of a distinct type (`value`) or of a constructor with named fields.
    Field,
    Trait,
    Session,
    Resource,
    /// An operation of a resource.
    ResourceOp,
    /// A type parameter, or a row parameter. A trait's `Self` is one too.
    TypeParam,
    /// An associated type of a trait or an impl.
    AssocType,
    /// An impl block. It has no name in any namespace.
    Impl,
    /// A name whose meaning could not be read because its import failed. Uses of it are not
    /// reported again.
    Error,
}

impl DefKind {
    /// Whether the kind lives in the type namespace.
    pub fn is_type(self) -> bool {
        matches!(
            self,
            DefKind::Type
                | DefKind::DistinctType
                | DefKind::Alias
                | DefKind::Trait
                | DefKind::Session
                | DefKind::Resource
                | DefKind::TypeParam
        )
    }

    /// The kind's name in a message.
    pub fn word(self) -> &'static str {
        match self {
            DefKind::Module => "module",
            DefKind::Function => "function",
            DefKind::Type | DefKind::DistinctType => "type",
            DefKind::Alias => "type alias",
            DefKind::Constructor => "constructor",
            DefKind::Field => "field",
            DefKind::Trait => "trait",
            DefKind::Session => "session",
            DefKind::Resource => "resource",
            DefKind::ResourceOp => "resource operation",
            DefKind::TypeParam => "type parameter",
            DefKind::AssocType => "associated type",
            DefKind::Impl => "impl",
            DefKind::Error => "name",
        }
    }
}

/// A definition. `span` is the name's token, where "declared here" points.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Def {
    pub kind: DefKind,
    pub name: Sym,
    /// The module that declares the definition. For a module's own definition, the module.
    pub module: ModId,
    pub span: Span,
    /// Visible outside the module: `pub`, and for a constructor or field, its type is `pub`
    /// and not `opaque`.
    pub public: bool,
    /// A constructor or field hidden by its type's `opaque`.
    pub opaque: bool,
    /// The type, trait, resource or impl the definition belongs to.
    pub parent: Option<DefId>,
    /// A constructor of a sum type (a `|` constructor). Only these may share a name with another
    /// constructor of a sum type; a record's or a distinct type's constructor may not.
    pub sum_ctor: bool,
}

/// The standard library roles the compiler refers to. Each is found by its `lang` marker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang {
    Bool,
    Unit,
    Option,
    Result,
}

impl Lang {
    pub const ALL: [Lang; 4] = [Lang::Bool, Lang::Unit, Lang::Option, Lang::Result];
    pub const COUNT: usize = Lang::ALL.len();

    /// The role's word in a `lang` marker.
    pub fn word(self) -> &'static str {
        match self {
            Lang::Bool => "bool",
            Lang::Unit => "unit",
            Lang::Option => "option",
            Lang::Result => "result",
        }
    }

    pub fn from_word(word: &str) -> Option<Lang> {
        Lang::ALL.iter().copied().find(|lang| lang.word() == word)
    }
}

/// A name bound in a scope: the definition it refers to, where it was declared or imported,
/// and whether a module that imports this one can see it (a `pub` declaration, or a `pub
/// import` of it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub def: DefId,
    pub span: Span,
    pub exported: bool,
}

/// The value and type bindings of one name in one scope.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Slots {
    /// The first value binding of the name. A constructor of a sum type that shares the name with
    /// others is in [`Slots::ctors`] as well.
    pub value: Option<Bound>,
    pub ty: Option<Bound>,
    /// The constructors of sum types bound to the name in the value namespace, in binding order.
    /// A use of the name names all of them when there are two or more.
    pub ctors: Vec<Bound>,
}

/// A local binder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Sym,
    pub span: Span,
}

/// The namespace a name is looked up in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ns {
    Value,
    Type,
}

/// The candidate closest to `name` by edit distance, if one is within a third of the name's
/// length (and at least one edit). Ties go to the smaller candidate, so the result does not
/// depend on the order of the candidates.
pub fn closest<'a>(name: &str, candidates: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    let limit = (name.chars().count() / 3).max(1);
    let mut best: Option<(usize, &'a str)> = None;
    for candidate in candidates {
        if candidate == name || candidate.chars().count().abs_diff(name.chars().count()) > limit {
            continue;
        }
        let distance = edit_distance(name, candidate);
        if distance > limit {
            continue;
        }
        let better = match best {
            None => true,
            Some((d, c)) => distance < d || (distance == d && candidate < c),
        };
        if better {
            best = Some((distance, candidate));
        }
    }
    best.map(|(_, candidate)| candidate)
}

/// The Levenshtein distance, in two rows.
fn edit_distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0; b.len() + 1];
    for (i, ca) in a.chars().enumerate() {
        cur[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            cur[j + 1] = (prev[j] + cost).min(prev[j + 1] + 1).min(cur[j] + 1);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closest_name_within_a_third() {
        let names = ["length", "lift", "map"];
        assert_eq!(closest("lenght", names.iter().copied()), Some("length"));
        assert_eq!(closest("xyz", names.iter().copied()), None);
        assert_eq!(closest("map", names.iter().copied()), None);
    }

    #[test]
    fn interning_is_stable() {
        let mut names = Interner::default();
        let a = names.intern("a");
        assert_eq!(names.intern("a"), a);
        assert_eq!(names.get(a), "a");
        assert_eq!(names.find("b"), None);
    }
}
