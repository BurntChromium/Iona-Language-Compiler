//! The reader: the core's textual form to the core, as a parse tree of names and syntax.
//!
//! The reader parses, resolves names to ids, and checks the syntax-level rules: the shape of each
//! form, the arity of each call, constructor and pattern, duplicate names, and the declarations
//! the textual form states (lang items, intrinsics against the runtime's table, and `disjoint`
//! clauses on written reference types). It derives no type. Every node's type is left for
//! inference, which reads the explicit use modes, reference annotations and binder types the form
//! writes, and checks them strictly.
//!
//! Three passes over all files: declare every name, resolve every signature, then read every body.
//! A syntax error stops the reader for its file, and an error in one function does not stop the
//! others.

mod expr;
mod items;
mod pat;

use std::collections::HashMap;

use iona_base::{Bug, Diagnostic, FileId, SourceMap};

use crate::ids::DefId;
use crate::program::{Form, Program};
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
    out.program.form = Form::Textual;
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

    const ROLES: &str = "(lang unit (data Unit (Unit)))\n(lang bool (data Bool (False) (True)))\n(lang never (data Never))\n(lang result (data Result (Ok (value Int)) (Err (error Int))))\n";

    #[test]
    fn the_real_prelude_marks_every_role() {
        let mut map = SourceMap::new();
        let file = map.add("test.core", "(fn main () Int 1)").unwrap();
        let out = super::read(&mut map, &[file]);
        assert!(out.diagnostics.is_empty());
        for lang in Lang::ALL
            .into_iter()
            .filter(|lang| !lang.optional_in_prelude())
        {
            assert!(out.program.lang.get(lang).is_some(), "{lang:?}");
        }
    }

    #[test]
    fn a_prelude_with_every_role_reads_cleanly() {
        assert!(codes_of(ROLES).is_empty());
    }

    #[test]
    fn a_missing_role_is_reported_at_the_prelude() {
        let codes = codes_of(
            "(lang unit (data Unit (Unit)))\n(data Bool (False) (True))\n(lang never (data Never))\n(lang result (data Result (Ok (value Int)) (Err (error Int))))\n",
        );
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
        let text = "(lang unit (data Unit (Unit (x Int))))\n(lang bool (data Bool (False) (True)))\n(lang never (data Never))\n(lang result (data Result (Ok (value Int)) (Err (error Int))))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_unit_with_two_constructors_is_reported() {
        let text = "(lang unit (data Unit (Unit) (Other)))\n(lang bool (data Bool (False) (True)))\n(lang never (data Never))\n(lang result (data Result (Ok (value Int)) (Err (error Int))))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_bool_with_a_field_is_reported() {
        let text = "(lang unit (data Unit (Unit)))\n(lang bool (data Bool (False (x Int)) (True)))\n(lang never (data Never))\n(lang result (data Result (Ok (value Int)) (Err (error Int))))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }

    #[test]
    fn a_bool_with_three_constructors_is_reported() {
        let text = "(lang unit (data Unit (Unit)))\n(lang bool (data Bool (False) (True) (Maybe)))\n(lang never (data Never))\n(lang result (data Result (Ok (value Int)) (Err (error Int))))\n";
        assert_eq!(codes_of(text), [Code::LangItem.name()]);
    }
}
