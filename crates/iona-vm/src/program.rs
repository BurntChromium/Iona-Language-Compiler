//! Loading: verification, and the checks that linking will extend.

use crate::host::HostOp;
use crate::hotpath::{IntrDispatch, resolve_intrinsics};
use iona_bc::unit::{DescTy, Unit};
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

/// Pre-resolved constructor tag, layout index, and byte size for a stdlib type used by host calls.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct HostCtor {
    pub tag: u64,
    pub layout: u32,
    pub size: u32,
}

/// Pre-resolved layout indices used when constructing stdlib return values from default host ops.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct HostLayouts {
    pub string: Option<HostCtor>,
    pub bytes: Option<HostCtor>,
    pub vec: Option<HostCtor>,
    pub file_meta: Option<HostCtor>,
    pub option_some: Option<HostCtor>,
    pub option_none: Option<HostCtor>,
    pub result_ok: Option<HostCtor>,
    pub result_err: Option<HostCtor>,
    pub io_error: [Option<HostCtor>; 6],
    pub io_error_is_heap: bool,
}

fn ctor_desc(unit: &Unit, tag: usize, ctor: &iona_bc::unit::CtorDesc) -> Option<HostCtor> {
    let layout = ctor.layout?;
    let size = unit.layouts.get(layout as usize).map_or(16, |l| l.size);
    Some(HostCtor {
        tag: tag as u64,
        layout,
        size,
    })
}

fn resolve_host_layouts(unit: &Unit) -> HostLayouts {
    let mut out = HostLayouts::default();
    for ty in &unit.types {
        match ty.name.as_str() {
            "String" if out.string.is_none() => {
                out.string = ty.constructors.first().and_then(|c| ctor_desc(unit, 0, c));
            }
            "Bytes" if out.bytes.is_none() => {
                out.bytes = ty.constructors.first().and_then(|c| ctor_desc(unit, 0, c));
            }
            "Vec" if out.vec.is_none() => {
                out.vec = ty.constructors.first().and_then(|c| ctor_desc(unit, 0, c));
            }
            "FileMeta" if out.file_meta.is_none() => {
                out.file_meta = ty.constructors.first().and_then(|c| ctor_desc(unit, 0, c));
            }
            "Option" if out.option_some.is_none() => {
                for (tag, ctor) in ty.constructors.iter().enumerate() {
                    match ctor.name.as_str() {
                        "Some" => out.option_some = ctor_desc(unit, tag, ctor),
                        "None" => out.option_none = ctor_desc(unit, tag, ctor),
                        _ => {}
                    }
                }
            }
            "Result" if out.result_ok.is_none() => {
                for (tag, ctor) in ty.constructors.iter().enumerate() {
                    match ctor.name.as_str() {
                        "Ok" => out.result_ok = ctor_desc(unit, tag, ctor),
                        "Err" => out.result_err = ctor_desc(unit, tag, ctor),
                        _ => {}
                    }
                }
            }
            "IoError" if !out.io_error_is_heap && out.io_error.iter().all(Option::is_none) => {
                out.io_error_is_heap = ty.constructors.first().is_some_and(|c| c.layout.is_some());
                for (tag, ctor) in ty.constructors.iter().enumerate() {
                    let slot = match ctor.name.as_str() {
                        "NotFound" => 0,
                        "PermissionDenied" => 1,
                        "AlreadyExists" => 2,
                        "InvalidUtf8" => 3,
                        "UnexpectedEof" => 4,
                        "Other" => 5,
                        _ => continue,
                    };
                    out.io_error[slot] = ctor_desc(unit, tag, ctor).or(Some(HostCtor {
                        tag: tag as u64,
                        layout: 0,
                        size: 0,
                    }));
                }
            }
            _ => {}
        }
        // Fallback if a generic type was specialized without keeping the bare name.
        if out.vec.is_none()
            && ty.constructors.len() == 1
            && ty.constructors[0].fields.len() == 1
            && ty.constructors[0].fields[0].name == "buf"
            && ty.name.starts_with("Vec")
        {
            out.vec = ctor_desc(unit, 0, &ty.constructors[0]);
        }
        if out.option_some.is_none()
            && ty.constructors.len() == 2
            && ty.constructors.iter().any(|c| c.name == "Some")
            && ty.constructors.iter().any(|c| c.name == "None")
        {
            for (tag, ctor) in ty.constructors.iter().enumerate() {
                match ctor.name.as_str() {
                    "Some" => out.option_some = ctor_desc(unit, tag, ctor),
                    "None" => out.option_none = ctor_desc(unit, tag, ctor),
                    _ => {}
                }
            }
        }
        if out.result_ok.is_none()
            && ty.constructors.len() == 2
            && ty.constructors.iter().any(|c| c.name == "Ok")
            && ty.constructors.iter().any(|c| c.name == "Err")
        {
            for (tag, ctor) in ty.constructors.iter().enumerate() {
                match ctor.name.as_str() {
                    "Ok" => out.result_ok = ctor_desc(unit, tag, ctor),
                    "Err" => out.result_err = ctor_desc(unit, tag, ctor),
                    _ => {}
                }
            }
        }
    }
    let _ = DescTy::Int;
    out
}

fn resolve_host_ops(unit: &Unit) -> Vec<Vec<Option<HostOp>>> {
    unit.resources
        .iter()
        .map(|res| {
            res.ops
                .iter()
                .map(|op| HostOp::from_names(&res.name, op))
                .collect()
        })
        .collect()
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
    /// Pre-resolved default host operations for `verified.unit.resources`.
    pub(crate) host_ops: Vec<Vec<Option<HostOp>>>,
    /// Pre-resolved layout indices for stdlib host return types.
    pub(crate) host_layouts: HostLayouts,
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

    /// Returns the pre-resolved canonical [`HostOp`] for `(resource, op)`, if any.
    pub(crate) fn host_op(&self, resource: u32, op: u32) -> Option<HostOp> {
        self.host_ops
            .get(resource as usize)?
            .get(op as usize)
            .copied()
            .flatten()
    }
}

/// Loads a unit: verifies it, refuses imports, and pre-resolves intrinsic and host dispatch.
pub fn load(unit: Unit) -> Result<Program, LoadError> {
    if let Some(import) = unit.function_imports.first() {
        return Err(LoadError::Unlinked {
            module: import.module.clone(),
            name: import.name.clone(),
        });
    }
    let verified = verify(unit)?;
    let intrinsics = resolve_intrinsics(&verified.unit);
    let host_ops = resolve_host_ops(&verified.unit);
    let host_layouts = resolve_host_layouts(&verified.unit);
    Ok(Program {
        verified,
        intrinsics,
        host_ops,
        host_layouts,
    })
}
