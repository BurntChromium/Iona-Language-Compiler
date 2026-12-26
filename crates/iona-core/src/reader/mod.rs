//! The reader: S-expression text to the core.
//!
//! TEMPORARY. This is a stand-in for `Infer`. It derives every node's type from binder
//! annotations and from signatures, by synthesis alone, with no unification and no
//! inference variables. It reports mismatches and unknown or duplicate names. It does not
//! check ownership, match exhaustiveness, or whether a view is written through: those belong
//! to the later passes, and must not be added here. It is deleted when `Infer` exists.
//!
//! Three passes over all files: declare every name, resolve every signature, then check every
//! body. A syntax error stops the reader for its file, and an error in one function does not
//! stop the others.

mod exhaust;
mod expr;
mod items;
mod pat;

use std::collections::HashMap;

use iona_base::{Bug, Diagnostic, FileId, SourceMap};

use crate::ids::DefId;
use crate::program::Program;
use crate::sexp::{self, Tree};

/// The prelude's text, read before every program.
const PRELUDE: &str = include_str!("../prelude.iona");

/// What reading produced: the program, and every diagnostic and bug found.
#[derive(Debug, Default)]
pub struct Read {
    pub program: Program,
    pub diagnostics: Vec<Diagnostic>,
    pub bugs: Vec<Bug>,
}

/// Reads the prelude and the given files. Files are added to `map` as given, so the
/// diagnostics can show them.
pub fn read(map: &mut SourceMap, files: &[FileId]) -> Read {
    read_with_prelude(map, PRELUDE, files)
}

/// Reads the given prelude text and the given files, as [`read`] does with the real prelude.
fn read_with_prelude(map: &mut SourceMap, prelude_text: &str, files: &[FileId]) -> Read {
    let prelude = map
        .add("<prelude>", prelude_text)
        .expect("the prelude fits in a source map");
    let mut all = vec![prelude];
    all.extend_from_slice(files);
    let map: &SourceMap = map;

    let mut out = Read::default();
    let mut trees = Vec::new();
    for &file in &all {
        match sexp::parse(file, map.text(file)) {
            Ok(tree) => trees.push(Some(tree)),
            Err(diagnostic) => {
                out.diagnostics.push(*diagnostic);
                trees.push(None);
            }
        }
    }
    let parsed_all = trees.iter().all(Option::is_some);
    let trees: Vec<Tree<'_>> = trees.into_iter().flatten().collect();
    items::read_all(&trees, parsed_all, &mut out);
    crate::capability::compute(&mut out.program);
    out
}

/// The top-level names of the program. A type and a value may share a name, as the prelude's
/// `Unit` does, because constructors are values.
#[derive(Default)]
pub(crate) struct Names<'a> {
    pub values: HashMap<&'a str, DefId>,
    pub types: HashMap<&'a str, DefId>,
}

#[cfg(test)]
mod tests {
    use iona_base::{Code, SourceMap};

    use super::read_with_prelude;
    use crate::lang::Lang;

    /// Reads a prelude and an empty program, and returns the codes of the diagnostics.
    fn codes_of(prelude: &str) -> Vec<&'static str> {
        let mut map = SourceMap::new();
        let file = map.add("test.core", "(fn main () Int 1)").unwrap();
        let out = read_with_prelude(&mut map, prelude, &[file]);
        out.diagnostics.iter().map(|d| d.code.name()).collect()
    }

    const ROLES: &str = "(lang unit (data Unit (Unit)))\n(lang bool (data Bool (False) (True)))\n";

    #[test]
    fn the_real_prelude_marks_every_role() {
        let mut map = SourceMap::new();
        let file = map.add("test.core", "(fn main () Int 1)").unwrap();
        let out = super::read(&mut map, &[file]);
        assert!(out.diagnostics.is_empty());
        for lang in Lang::ALL {
            assert!(out.program.lang.get(lang).is_some(), "{lang:?}");
        }
    }

    #[test]
    fn a_prelude_with_every_role_reads_cleanly() {
        assert!(codes_of(ROLES).is_empty());
    }

    #[test]
    fn a_missing_role_is_reported_at_the_prelude() {
        let codes = codes_of("(lang unit (data Unit (Unit)))\n(data Bool (False) (True))\n");
        assert_eq!(codes, [Code::LangItem.name()]);
    }

    #[test]
    fn a_role_marked_twice_is_reported() {
        let text = format!("{ROLES}(lang bool (data Truth (No) (Yes)))\n");
        assert_eq!(codes_of(&text), [Code::LangItem.name()]);
    }

    #[test]
    fn an_unknown_role_is_reported() {
        let text = format!("{ROLES}(lang float (data Real (Real)))\n");
        assert_eq!(codes_of(&text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_marker_that_is_not_a_data_declaration_is_reported() {
        let text = format!("{ROLES}(lang bool (fn f () Int 1))\n");
        assert_eq!(codes_of(&text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_unit_with_fields_is_reported() {
        let text =
            "(lang unit (data Unit (Unit (x Int))))\n(lang bool (data Bool (False) (True)))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_unit_with_two_constructors_is_reported() {
        let text =
            "(lang unit (data Unit (Unit) (Other)))\n(lang bool (data Bool (False) (True)))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_bool_with_a_field_is_reported() {
        let text =
            "(lang unit (data Unit (Unit)))\n(lang bool (data Bool (False (x Int)) (True)))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_bool_with_three_constructors_is_reported() {
        let text =
            "(lang unit (data Unit (Unit)))\n(lang bool (data Bool (False) (True) (Maybe)))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }
}
