//! VM intrinsic hot-path registry and configuration.
//!
//! Mirrors the compiler's `iona-mir::opt` pass registry while staying self-contained inside
//! `iona-vm` (no compiler dependencies). Hot paths are a closed enum [`HotPathId`] described by
//! one static table [`HOT_PATHS`].
//!
//! At program load time, [`resolve_intrinsics`] maps each bytecode intrinsic slot to a compact
//! [`IntrDispatch`] entry so the interpreter loop never scans unit metadata or names on the hot
//! path. On the default execution entry points, the interpreter is monomorphized with
//! `ALL_HOT_PATHS = true`, so the [`HotPathConfig`] bitmask check compiles away completely
//! (zero runtime overhead). Callers that want to disable or selectively toggle hot paths for
//! testing or benchmarking use [`HotPathConfig`] via `run_with_hot_paths`.

use iona_bc::runtime::Runtime;
use iona_bc::unit::Unit;

/// Closed enumeration of registered VM intrinsic hot paths.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum HotPathId {
    IntRetain = 0,
    IntRelease = 1,
    IntAdd = 2,
    IntSub = 3,
    IntMul = 4,
    IntNeg = 5,
    IntEq = 6,
    IntLt = 7,
    IntLe = 8,
    U64FoldMul = 9,
    BufPush = 10,
    BufAt = 11,
}

/// Metadata entry for a registered VM hot path.
#[derive(Clone, Copy, Debug)]
pub struct HotPathInfo {
    pub id: HotPathId,
    pub name: &'static str,
    pub runtime: Runtime,
    pub summary: &'static str,
}

/// Static table of all registered VM hot paths.
pub const HOT_PATHS: &[HotPathInfo] = &[
    HotPathInfo {
        id: HotPathId::IntRetain,
        name: "int-retain",
        runtime: Runtime::IntRetain,
        summary: "Skip retain for tagged i63 integers",
    },
    HotPathInfo {
        id: HotPathId::IntRelease,
        name: "int-release",
        runtime: Runtime::IntRelease,
        summary: "Skip release for tagged i63 integers",
    },
    HotPathInfo {
        id: HotPathId::IntAdd,
        name: "int-add",
        runtime: Runtime::IntAdd,
        summary: "Inline tagged i63 addition",
    },
    HotPathInfo {
        id: HotPathId::IntSub,
        name: "int-sub",
        runtime: Runtime::IntSub,
        summary: "Inline tagged i63 subtraction",
    },
    HotPathInfo {
        id: HotPathId::IntMul,
        name: "int-mul",
        runtime: Runtime::IntMul,
        summary: "Inline tagged i63 multiplication",
    },
    HotPathInfo {
        id: HotPathId::IntNeg,
        name: "int-neg",
        runtime: Runtime::IntNeg,
        summary: "Inline tagged i63 negation",
    },
    HotPathInfo {
        id: HotPathId::IntEq,
        name: "int-eq",
        runtime: Runtime::IntEq,
        summary: "Inline tagged i63 equality",
    },
    HotPathInfo {
        id: HotPathId::IntLt,
        name: "int-lt",
        runtime: Runtime::IntLt,
        summary: "Inline tagged i63 less-than",
    },
    HotPathInfo {
        id: HotPathId::IntLe,
        name: "int-le",
        runtime: Runtime::IntLe,
        summary: "Inline tagged i63 less-or-equal",
    },
    HotPathInfo {
        id: HotPathId::U64FoldMul,
        name: "u64-fold-mul",
        runtime: Runtime::U64FoldMul,
        summary: "Inline 128-bit folded multiply for FoldHash",
    },
    HotPathInfo {
        id: HotPathId::BufPush,
        name: "buf-push",
        runtime: Runtime::BufPush,
        summary: "Single-lookup buffer push fast path",
    },
    HotPathInfo {
        id: HotPathId::BufAt,
        name: "buf-at",
        runtime: Runtime::BufAt,
        summary: "Single-lookup buffer element reference fast path",
    },
];

impl HotPathId {
    /// Looks up a hot path by its canonical name.
    pub fn from_name(name: &str) -> Option<HotPathId> {
        HOT_PATHS.iter().find(|p| p.name == name).map(|p| p.id)
    }

    /// Returns the hot path registered for a [`Runtime`] intrinsic, if any.
    pub const fn from_runtime(runtime: Runtime) -> Option<HotPathId> {
        match runtime {
            Runtime::IntRetain => Some(HotPathId::IntRetain),
            Runtime::IntRelease => Some(HotPathId::IntRelease),
            Runtime::IntAdd => Some(HotPathId::IntAdd),
            Runtime::IntSub => Some(HotPathId::IntSub),
            Runtime::IntMul => Some(HotPathId::IntMul),
            Runtime::IntNeg => Some(HotPathId::IntNeg),
            Runtime::IntEq => Some(HotPathId::IntEq),
            Runtime::IntLt => Some(HotPathId::IntLt),
            Runtime::IntLe => Some(HotPathId::IntLe),
            Runtime::U64FoldMul => Some(HotPathId::U64FoldMul),
            Runtime::BufPush => Some(HotPathId::BufPush),
            Runtime::BufAt => Some(HotPathId::BufAt),
            _ => None,
        }
    }

    /// Returns the static metadata for this hot path.
    pub fn info(self) -> &'static HotPathInfo {
        HOT_PATHS
            .iter()
            .find(|p| p.id == self)
            .expect("every HotPathId is in HOT_PATHS")
    }

    /// Bit mask position for [`HotPathConfig`].
    const fn bit(self) -> u64 {
        1u64 << (self as u8)
    }
}

/// Bitmask configuration selecting which VM hot paths are active.
///
/// The default configuration enables every registered hot path. When passed through the
/// default `run*` entry points, the interpreter uses a `const` specialization that elides
/// every bitmask check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HotPathConfig {
    bits: u64,
}

impl Default for HotPathConfig {
    fn default() -> Self {
        Self::all_enabled()
    }
}

impl HotPathConfig {
    /// Enables every registered hot path.
    pub const fn all_enabled() -> Self {
        debug_assert!(HOT_PATHS.len() <= 64);
        Self { bits: u64::MAX }
    }

    /// Disables every hot path so all intrinsics execute via the slow fallback.
    pub const fn all_disabled() -> Self {
        Self { bits: 0 }
    }

    /// Enables only the specified hot paths.
    pub fn only(ids: &[HotPathId]) -> Self {
        let mut bits = 0u64;
        for &id in ids {
            bits |= id.bit();
        }
        Self { bits }
    }

    /// Returns a copy with `id` enabled or disabled.
    pub const fn with_enabled(self, id: HotPathId, enabled: bool) -> Self {
        let bits = if enabled {
            self.bits | id.bit()
        } else {
            self.bits & !id.bit()
        };
        Self { bits }
    }

    /// Returns whether `id` is enabled in this configuration.
    #[inline(always)]
    pub const fn is_enabled(self, id: HotPathId) -> bool {
        (self.bits & id.bit()) != 0
    }
}

/// Pre-resolved dispatch target for an entry in `Unit::intrinsics`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntrDispatch {
    Hot(HotPathId),
    Slow(Runtime),
    Missing,
}

/// Resolves every intrinsic in `unit` once at load time.
pub fn resolve_intrinsics(unit: &Unit) -> Vec<IntrDispatch> {
    unit.intrinsics
        .iter()
        .map(|intrinsic| match intrinsic.runtime {
            Some(runtime) => match HotPathId::from_runtime(runtime) {
                Some(id) => IntrDispatch::Hot(id),
                None => IntrDispatch::Slow(runtime),
            },
            None => IntrDispatch::Missing,
        })
        .collect()
}
