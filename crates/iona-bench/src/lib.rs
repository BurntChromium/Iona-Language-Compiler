//! Benchmarks and scaling checks for the Iona compiler.
//!
//! The program generators are in [`programs`]. [`CASES`] lists each generator with the phases
//! that apply to it, and the functions below run one phase on a program. The scaling checks
//! (`tests/scaling.rs`) and the Criterion benches (`benches/phases.rs`) both use them, so they
//! measure the same work.

pub mod mir;
pub mod programs;
pub mod sir;
pub mod vm;

use iona_base::Severity;
use iona_base::{Diagnostic, Options as RenderOptions, SourceMap, render, sort_diagnostics};
use iona_core::{Program, Read, read};
use iona_eval::{Options as RunOptions, Outcome, run};

/// A phase of the compiler that a case exercises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Reading the source text into the typed core, with the reader's diagnostics.
    Read,
    /// Rendering every diagnostic the read produced.
    Render,
    /// Running `main` of the read program.
    Run,
    /// The ownership check of a read program that has no errors.
    Own,
}

impl Phase {
    /// The phase's name, as printed by the scaling checks and used by the benches.
    pub fn name(self) -> &'static str {
        match self {
            Phase::Read => "read",
            Phase::Render => "render",
            Phase::Run => "run",
            Phase::Own => "own",
        }
    }
}

/// A program generator, with the phases that apply to its programs.
pub struct Case {
    pub name: &'static str,
    /// Generates a program of size `n`.
    pub generate: fn(usize) -> String,
    /// A size at which the smallest run takes several milliseconds in release.
    pub base: usize,
    /// The phases that apply. `Render` needs a program with errors, and `Run` and `Own` a
    /// program without them. A case whose program does not grow with `n` has no `Read` phase,
    /// because its read would not scale and the check would say nothing.
    pub phases: &'static [Phase],
}

/// Every case the scaling checks and the benches measure.
pub const CASES: &[Case] = &[
    Case {
        name: "many-small-functions",
        generate: programs::many_small_functions,
        base: 12_000,
        phases: &[Phase::Read, Phase::Own, Phase::Run],
    },
    Case {
        name: "deep-nesting",
        generate: programs::deep_nesting,
        base: 60_000,
        phases: &[Phase::Read, Phase::Own, Phase::Run],
    },
    Case {
        name: "wide-declarations",
        generate: programs::wide_declarations,
        base: 4_000,
        phases: &[Phase::Read, Phase::Render],
    },
    Case {
        name: "long-line-errors",
        generate: programs::long_line_errors,
        base: 10_000,
        phases: &[Phase::Read, Phase::Render],
    },
    Case {
        name: "owned-list",
        generate: programs::owned_list,
        base: 5_000,
        phases: &[Phase::Own, Phase::Run],
    },
    Case {
        name: "live-references",
        generate: programs::live_references,
        base: 4_000,
        phases: &[Phase::Read, Phase::Own, Phase::Run],
    },
    Case {
        name: "wide-match-each-arm-moves-one",
        generate: programs::wide_match_each_arm_moves_one,
        base: 1_000,
        phases: &[Phase::Read, Phase::Own, Phase::Run],
    },
    Case {
        name: "nested-matches",
        generate: programs::nested_matches,
        base: 2_000,
        phases: &[Phase::Read, Phase::Own, Phase::Run],
    },
    Case {
        name: "call-chain",
        generate: programs::call_chain,
        base: 2_000,
        phases: &[Phase::Read, Phase::Own],
    },
    Case {
        name: "recursive-component",
        generate: programs::recursive_component,
        base: 1_000,
        phases: &[Phase::Read, Phase::Own],
    },
];

/// The read phase: adds the text to a source map and reads it.
pub fn read_text(text: &str) -> (SourceMap, Read) {
    let mut map = SourceMap::new();
    let file = map
        .add("bench.core", text)
        .expect("a generated program fits in a source map");
    let read = read(&mut map, &[file]);
    (map, read)
}

/// The render phase: renders each diagnostic, and returns the number of bytes written.
pub fn render_all(map: &SourceMap, diagnostics: &[Diagnostic]) -> usize {
    let options = RenderOptions { color: false };
    diagnostics
        .iter()
        .map(|diagnostic| render(diagnostic, map, &options).len())
        .sum()
}

/// Sorts a read's diagnostics as the driver does, before they are rendered.
pub fn sort_for_render(map: &SourceMap, read: &mut Read) {
    sort_diagnostics(&mut read.diagnostics, map);
}

/// The ownership phase: checks a read program, returning every diagnostic the check produces.
pub fn check_ownership(program: &mut Program) -> Vec<Diagnostic> {
    iona_check::check(program)
}

/// Whether a list of diagnostics has an error in it.
pub fn has_error(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.severity() == Severity::Error)
}

/// The run phase: runs `main` of a program with the default options.
pub fn run_program(program: &Program) -> Outcome {
    run(program, RunOptions::default())
}
