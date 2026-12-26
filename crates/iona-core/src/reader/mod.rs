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
    let prelude = map
        .add("<prelude>", PRELUDE)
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
