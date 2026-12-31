//! MIR optimization pass framework and registry (roadmap item 17a).
//!
//! Passes are a closed enum [`PassId`] described by one static table [`PASSES`]. Every pass
//! runs per function in linear (or near-linear) time and preserves the invariants checked by
//! [`crate::verify`]. When [`OptSettings::verify`] is set, the module is verified after each
//! pass that modifies it.

pub mod alloc_elide;
pub mod cse;
pub mod dce;
pub mod drop_reuse;
pub mod inline;
pub mod join_unbox;
pub mod par_analyze;
pub mod rc_cancel;
pub mod self_tail_loop;
pub mod simplify;
pub mod slot_promote;

use crate::model::{FuncId, Function, Module};
use crate::verify::{VerifyError, verify};

/// Optimization level (matching `docs/iona-optimizer.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum OptLevel {
    /// No passes run.
    O0,
    /// Cheap passes: default for `run`, `test`, and the REPL.
    #[default]
    O1,
    /// Level 1 plus larger budgets / slower passes for release builds.
    O2,
}

/// Closed enumeration of MIR optimization passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PassId {
    Inline,
    SlotPromote,
    Simplify,
    Cse,
    JoinUnbox,
    AllocElide,
    RcCancel,
    DropReuse,
    DeadCode,
    SelfTailLoop,
}

/// Metadata entry for a registered pass.
#[derive(Clone, Copy, Debug)]
pub struct PassInfo {
    pub id: PassId,
    pub name: &'static str,
    pub min_level: OptLevel,
}

/// Static pass table read by the pass manager, CLI, and benchmarks.
pub const PASSES: &[PassInfo] = &[
    PassInfo {
        id: PassId::Inline,
        name: "inline",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::SlotPromote,
        name: "slot-promote",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::Simplify,
        name: "simplify",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::Cse,
        name: "cse",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::JoinUnbox,
        name: "join-unbox",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::AllocElide,
        name: "alloc-elide",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::RcCancel,
        name: "rc-cancel",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::DropReuse,
        name: "drop-reuse",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::DeadCode,
        name: "dce",
        min_level: OptLevel::O1,
    },
    PassInfo {
        id: PassId::SelfTailLoop,
        name: "self-tail-loop",
        min_level: OptLevel::O1,
    },
];

impl PassId {
    /// Looks up a pass by its CLI name.
    pub fn from_name(name: &str) -> Option<PassId> {
        PASSES.iter().find(|p| p.name == name).map(|p| p.id)
    }

    /// Returns the pass metadata.
    pub fn info(self) -> &'static PassInfo {
        PASSES
            .iter()
            .find(|p| p.id == self)
            .expect("every PassId is in PASSES")
    }
}

/// Configuration for running the MIR pass pipeline.
#[derive(Clone, Debug)]
pub struct OptSettings {
    pub level: OptLevel,
    /// When `true`, re-runs the MIR verifier after each pass that reports a change.
    pub verify: bool,
    /// Optional explicit list of passes overriding `level`.
    pub only: Option<Vec<PassId>>,
}

impl Default for OptSettings {
    fn default() -> Self {
        OptSettings {
            level: OptLevel::O1,
            verify: cfg!(debug_assertions),
            only: None,
        }
    }
}

impl OptSettings {
    pub fn with_level(level: OptLevel) -> Self {
        OptSettings {
            level,
            verify: cfg!(debug_assertions),
            only: None,
        }
    }

    fn enabled(&self, info: &PassInfo) -> bool {
        match &self.only {
            Some(list) => list.contains(&info.id),
            None => self.level >= info.min_level,
        }
    }
}

/// Runs one pass over a single function, returning `true` if the function changed.
pub fn run_pass(pass: PassId, func_id: FuncId, func: &mut Function) -> bool {
    match pass {
        PassId::Inline => false,
        PassId::SlotPromote => slot_promote::run(func),
        PassId::Simplify => simplify::run(func),
        PassId::Cse => cse::run(func),
        PassId::JoinUnbox => join_unbox::run(func, &[]),
        PassId::AllocElide => alloc_elide::run(func, &[]),
        PassId::RcCancel => rc_cancel::run(func),
        PassId::DropReuse => drop_reuse::run(func, &[]),
        PassId::DeadCode => dce::run(func),
        PassId::SelfTailLoop => self_tail_loop::run(func_id, func),
    }
}

/// Runs all enabled optimization passes over `module`.
///
/// If `settings.verify` is enabled, the verifier runs after every pass that modifies the module.
/// Any verifier failure is a compiler bug.
pub fn run(module: Module, settings: &OptSettings) -> Result<Module, VerifyError> {
    let mut current = module;
    let trivial_free = if settings.enabled(PassId::AllocElide.info())
        || settings.enabled(PassId::JoinUnbox.info())
        || settings.enabled(PassId::DropReuse.info())
    {
        alloc_elide::trivial_free_table(&current)
    } else {
        Vec::new()
    };
    for info in PASSES {
        if !settings.enabled(info) {
            continue;
        }
        let changed = if info.id == PassId::Inline {
            inline::run(&mut current, settings.level)
        } else {
            let mut any = false;
            for idx in 0..current.functions.len() {
                let fid = FuncId(idx as u32);
                any |= match info.id {
                    PassId::JoinUnbox => {
                        join_unbox::run(&mut current.functions[idx], &trivial_free)
                    }
                    PassId::AllocElide => {
                        alloc_elide::run(&mut current.functions[idx], &trivial_free)
                    }
                    PassId::DropReuse => {
                        drop_reuse::run(&mut current.functions[idx], &trivial_free)
                    }
                    other => run_pass(other, fid, &mut current.functions[idx]),
                };
            }
            any
        };
        if changed && settings.verify {
            current = verify(current)?.module;
        }
    }
    Ok(current)
}
