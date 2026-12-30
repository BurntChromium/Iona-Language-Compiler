//! Runtime ROI grant sets and sandboxed host backend wrapper.
//!
//! Dynamic `with` provider overrides bypass the default [`HostBackend`] and never require OS
//! grants. Calls that reach the host backend are checked against the active [`GrantSet`]; denials
//! surface as domain [`HostError::PermissionDenied`] (`IoError.PermissionDenied`) rather than VM
//! stops.

use iona_bc::index::{IndexKind, covers_index, parse_atom_str, parse_index};

use crate::host::{FileMeta, HostBackend, HostError};

/// A single grant rule parsed from a manifest or CLI flag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrantRule {
    pub resource: String,
    pub op: Option<String>,
    pub index: Option<String>,
    pub kind: IndexKind,
}

impl GrantRule {
    /// Whether this rule covers `(resource, op, arg_index)`.
    pub fn covers(&self, resource: &str, op: Option<&str>, arg_index: Option<&str>) -> bool {
        if self.resource != resource {
            return false;
        }
        if let Some(ref g_op) = self.op
            && op != Some(g_op.as_str())
        {
            return false;
        }
        match (&self.index, arg_index) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(granted), Some(requested)) => covers_index(self.kind, granted, requested),
        }
    }
}

/// The set of host authority grants active for a run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GrantSet {
    pub allow_all: bool,
    pub rules: Vec<GrantRule>,
}

impl GrantSet {
    /// An unrestricted grant set (used when no manifest is supplied).
    pub fn unrestricted() -> Self {
        GrantSet {
            allow_all: true,
            rules: Vec::new(),
        }
    }

    /// A deny-all grant set.
    pub fn empty() -> Self {
        GrantSet {
            allow_all: false,
            rules: Vec::new(),
        }
    }

    /// Parses a list of ROI atom literals (e.g. `file.read["./docs/**"]`, `console.*`, `*`)
    /// using the shared [`parse_atom_str`] and [`parse_index`] rules.
    pub fn from_atom_strs(atoms: &[String]) -> Result<Self, String> {
        let mut set = GrantSet::empty();
        for raw in atoms {
            let (resource, op, index) =
                parse_atom_str(raw).map_err(|e| format!("invalid grant `{raw}`: {e}"))?;
            if resource == "*" {
                set.allow_all = true;
                continue;
            }
            let kind = default_index_kind(&resource);
            let normalized_index = match index {
                Some(idx) => Some(
                    parse_index(kind, &idx).map_err(|e| format!("invalid grant `{raw}`: {e}"))?,
                ),
                None => None,
            };
            set.rules.push(GrantRule {
                resource,
                op,
                index: normalized_index,
                kind,
            });
        }
        Ok(set)
    }

    /// Whether this grant set allows a host call `(resource, op)` with optional runtime index.
    pub fn allows(&self, resource: &str, op: &str, arg_index: Option<&str>) -> bool {
        if self.allow_all {
            return true;
        }
        self.rules
            .iter()
            .any(|rule| rule.covers(resource, Some(op), arg_index))
    }

    /// Whether this grant set covers a statically required effect atom `(resource, op, index)`.
    pub fn covers_atom(&self, resource: &str, op: Option<&str>, index: Option<&str>) -> bool {
        if self.allow_all {
            return true;
        }
        self.rules
            .iter()
            .any(|rule| rule.covers(resource, op, index))
    }

    /// Load-time check matching the dynamic-path sandbox rule:
    /// - Indexed atoms must be strictly covered by a grant rule at load time.
    /// - Unindexed atoms are permitted to load when at least one grant covers `(resource, op)`
    ///   (possibly narrowed to an index glob); [`SandboxedHostBackend`] then enforces the exact
    ///   index bound on every runtime call and returns `HostError::PermissionDenied` on mismatch.
    pub fn covers_atom_load(&self, resource: &str, op: Option<&str>, index: Option<&str>) -> bool {
        if self.allow_all {
            return true;
        }
        if index.is_some() {
            return self.covers_atom(resource, op, index);
        }
        self.rules.iter().any(|rule| {
            rule.resource == resource
                && match (&rule.op, op) {
                    (None, _) => true,
                    (Some(g_op), Some(r_op)) => g_op == r_op,
                    (Some(_), None) => false,
                }
        })
    }
}

/// Default index domain for the canonical standard library resources.
fn default_index_kind(resource: &str) -> IndexKind {
    match resource {
        "file" => IndexKind::PathGlob,
        "net" => IndexKind::NetAddr,
        "http" => IndexKind::UrlPrefix,
        _ => IndexKind::Exact,
    }
}

/// Wraps any [`HostBackend`] and enforces a [`GrantSet`] on every call.
pub struct SandboxedHostBackend {
    inner: Box<dyn HostBackend>,
    grants: GrantSet,
}

impl SandboxedHostBackend {
    pub fn new(inner: Box<dyn HostBackend>, grants: GrantSet) -> Self {
        SandboxedHostBackend { inner, grants }
    }

    fn check(&self, resource: &str, op: &str, index: Option<&str>) -> Result<(), HostError> {
        if self.grants.allows(resource, op, index) {
            Ok(())
        } else {
            Err(HostError::PermissionDenied)
        }
    }
}

impl HostBackend for SandboxedHostBackend {
    fn console_read_line(&mut self) -> Result<String, HostError> {
        self.check("console", "read_line", None)?;
        self.inner.console_read_line()
    }

    fn console_write(&mut self, text: &str) -> Result<(), HostError> {
        self.check("console", "write", None)?;
        self.inner.console_write(text)
    }

    fn console_write_line(&mut self, text: &str) -> Result<(), HostError> {
        self.check("console", "write_line", None)?;
        self.inner.console_write_line(text)
    }

    fn file_read(&mut self, path: &str) -> Result<String, HostError> {
        self.check("file", "read", Some(path))?;
        self.inner.file_read(path)
    }

    fn file_write(&mut self, path: &str, content: &str) -> Result<(), HostError> {
        self.check("file", "write", Some(path))?;
        self.inner.file_write(path, content)
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, HostError> {
        self.check("file", "list", Some(path))?;
        self.inner.file_list(path)
    }

    fn file_metadata(&mut self, path: &str) -> Result<FileMeta, HostError> {
        self.check("file", "metadata", Some(path))?;
        self.inner.file_metadata(path)
    }

    fn env_get(&mut self, key: &str) -> Option<String> {
        if !self.grants.allows("env", "get", Some(key)) {
            return None;
        }
        self.inner.env_get(key)
    }

    fn env_args(&mut self) -> Vec<String> {
        if !self.grants.allows("env", "args", None) {
            return Vec::new();
        }
        self.inner.env_args()
    }

    fn rand_u64(&mut self) -> Result<u64, HostError> {
        self.check("rand", "u64", None)?;
        self.inner.rand_u64()
    }

    fn rand_bytes(&mut self, len: usize) -> Result<Vec<u8>, HostError> {
        self.check("rand", "bytes", None)?;
        self.inner.rand_bytes(len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct StubBackend;

    impl HostBackend for StubBackend {
        fn console_read_line(&mut self) -> Result<String, HostError> {
            Ok("line".to_owned())
        }
        fn console_write(&mut self, _text: &str) -> Result<(), HostError> {
            Ok(())
        }
        fn console_write_line(&mut self, _text: &str) -> Result<(), HostError> {
            Ok(())
        }
        fn file_read(&mut self, path: &str) -> Result<String, HostError> {
            Ok(format!("read:{path}"))
        }
        fn file_write(&mut self, _path: &str, _content: &str) -> Result<(), HostError> {
            Ok(())
        }
        fn file_list(&mut self, _path: &str) -> Result<Vec<String>, HostError> {
            Ok(vec!["a.txt".to_owned()])
        }
        fn file_metadata(&mut self, _path: &str) -> Result<FileMeta, HostError> {
            Ok(FileMeta {
                size: 1,
                is_dir: false,
                is_file: true,
            })
        }
        fn env_get(&mut self, key: &str) -> Option<String> {
            Some(format!("val:{key}"))
        }
        fn env_args(&mut self) -> Vec<String> {
            vec!["iona".to_owned()]
        }
        fn rand_u64(&mut self) -> Result<u64, HostError> {
            Ok(7)
        }
        fn rand_bytes(&mut self, len: usize) -> Result<Vec<u8>, HostError> {
            Ok(vec![0u8; len])
        }
    }

    #[test]
    fn sandbox_enforces_path_globs_and_returns_permission_denied() {
        let grants = GrantSet::from_atom_strs(&[
            "file.read[\"./docs/**\"]".to_owned(),
            "console.write_line".to_owned(),
        ])
        .unwrap();
        let mut backend = SandboxedHostBackend::new(Box::new(StubBackend), grants);

        assert_eq!(
            backend.file_read("./docs/a.md").unwrap(),
            "read:./docs/a.md"
        );
        assert_eq!(
            backend.file_read("./docs/sub/b.md").unwrap(),
            "read:./docs/sub/b.md"
        );
        assert_eq!(
            backend.file_read("./docs/../etc/passwd"),
            Err(HostError::PermissionDenied)
        );
        assert_eq!(
            backend.file_write("./docs/a.md", "x"),
            Err(HostError::PermissionDenied)
        );
        assert_eq!(backend.console_write_line("ok"), Ok(()));
        assert_eq!(
            backend.console_read_line(),
            Err(HostError::PermissionDenied)
        );
        assert_eq!(backend.env_get("HOME"), None);
    }
}
