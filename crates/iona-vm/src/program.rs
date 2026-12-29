//! Loading: verification, and the checks that linking will extend.

use crate::hotpath::{IntrDispatch, resolve_intrinsics};
use iona_bc::unit::Unit;
use iona_bc::verify::{Verified, VerifyError, verify};

/// Why a unit cannot be loaded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoadError {
    /// The unit is malformed. This is step 1 of the design's loading.
    Verify(VerifyError),
    /// The unit imports a function, and linking is not implemented.
    Unlinked { module: String, name: String },
}

impl std::fmt::Display for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LoadError::Verify(error) => write!(f, "malformed unit: {error}"),
            LoadError::Unlinked { module, name } => {
                write!(
                    f,
                    "unresolved import {module}.{name}: linking is not implemented"
                )
            }
        }
    }
}

impl std::error::Error for LoadError {}

impl From<VerifyError> for LoadError {
    fn from(error: VerifyError) -> LoadError {
        LoadError::Verify(error)
    }
}

/// A loaded program: a verified unit, ready to run.
///
/// **Choice (not in the design).** Loading is verification plus a refusal of imports. Step 2
/// (resolving imports) and step 3 (rewriting function indices to global ones) have nothing to
/// do for a single unit: its indices are already the global indices, and a unit with imports is
/// refused until linking exists.
#[derive(Debug)]
pub struct Program {
    pub verified: Verified,
    /// Pre-resolved dispatch targets for `verified.unit.intrinsics`.
    pub(crate) intrinsics: Vec<IntrDispatch>,
}

impl Program {
    /// The function of an entry point, by name.
    pub fn entry(&self, name: &str) -> Option<u32> {
        self.verified
            .unit
            .entries
            .iter()
            .find(|entry| entry.name == name)
            .map(|entry| entry.function)
    }
}

/// Loads a unit: verifies it, refuses imports, and pre-resolves intrinsic dispatch.
pub fn load(unit: Unit) -> Result<Program, LoadError> {
    if let Some(import) = unit.function_imports.first() {
        return Err(LoadError::Unlinked {
            module: import.module.clone(),
            name: import.name.clone(),
        });
    }
    let verified = verify(unit)?;
    let intrinsics = resolve_intrinsics(&verified.unit);
    Ok(Program {
        verified,
        intrinsics,
    })
}
