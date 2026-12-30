//! Platform-agnostic host effect backend abstraction.
//!
//! Only Linux is supported in the demo slice; other targets receive [`HostError::UnsupportedPlatform`].
//! Dynamic `with` provider overrides in the VM always take precedence over the default host backend,
//! so pure tests never touch the OS.

/// Canonical host operations corresponding to the standard library resources:
/// `std.console.console`, `std.fs.file`, `std.os.env`, and `std.os.rand`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HostOp {
    ConsoleReadLine,
    ConsoleWrite,
    ConsoleWriteLine,
    FileRead,
    FileWrite,
    FileList,
    FileMetadata,
    EnvGet,
    EnvArgs,
    RandU64,
    RandBytes,
}

impl HostOp {
    /// Resolves a `(resource_name, op_name)` pair to a canonical [`HostOp`].
    /// Call this once at load/link time, never inside the VM dispatch loop.
    pub fn from_names(resource: &str, op: &str) -> Option<HostOp> {
        match (resource, op) {
            ("console", "read_line") => Some(HostOp::ConsoleReadLine),
            ("console", "write") => Some(HostOp::ConsoleWrite),
            ("console", "write_line") => Some(HostOp::ConsoleWriteLine),
            ("file", "read") => Some(HostOp::FileRead),
            ("file", "write") => Some(HostOp::FileWrite),
            ("file", "list") => Some(HostOp::FileList),
            ("file", "metadata") => Some(HostOp::FileMetadata),
            ("env", "get") => Some(HostOp::EnvGet),
            ("env", "args") => Some(HostOp::EnvArgs),
            ("rand", "u64") => Some(HostOp::RandU64),
            ("rand", "bytes") => Some(HostOp::RandBytes),
            _ => None,
        }
    }
}

/// Platform-agnostic file metadata returned by `file.metadata`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileMeta {
    pub size: u64,
    pub is_dir: bool,
    pub is_file: bool,
}

/// Errors surfaced by a [`HostBackend`], mirroring `std.io.IoError` plus unsupported-platform errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostError {
    NotFound,
    PermissionDenied,
    AlreadyExists,
    InvalidUtf8,
    UnexpectedEof,
    UnsupportedPlatform(&'static str),
    Other(String),
}

/// Platform-agnostic host capability interface.
pub trait HostBackend {
    fn console_read_line(&mut self) -> Result<String, HostError>;
    fn console_write(&mut self, text: &str) -> Result<(), HostError>;
    fn console_write_line(&mut self, text: &str) -> Result<(), HostError>;
    fn file_read(&mut self, path: &str) -> Result<String, HostError>;
    fn file_write(&mut self, path: &str, content: &str) -> Result<(), HostError>;
    fn file_list(&mut self, path: &str) -> Result<Vec<String>, HostError>;
    fn file_metadata(&mut self, path: &str) -> Result<FileMeta, HostError>;
    fn env_get(&mut self, key: &str) -> Option<String>;
    fn env_args(&mut self) -> Vec<String>;
    fn rand_u64(&mut self) -> Result<u64, HostError>;
    fn rand_bytes(&mut self, len: usize) -> Result<Vec<u8>, HostError>;
}

/// Returns the default host backend for the current target platform.
pub fn default_backend() -> Box<dyn HostBackend> {
    #[cfg(target_os = "linux")]
    {
        Box::new(LinuxHostBackend)
    }
    #[cfg(not(target_os = "linux"))]
    {
        Box::new(UnsupportedHostBackend)
    }
}

#[cfg(target_os = "linux")]
fn map_io_error(err: std::io::Error) -> HostError {
    use std::io::ErrorKind;
    match err.kind() {
        ErrorKind::NotFound => HostError::NotFound,
        ErrorKind::PermissionDenied => HostError::PermissionDenied,
        ErrorKind::AlreadyExists => HostError::AlreadyExists,
        ErrorKind::InvalidData => HostError::InvalidUtf8,
        ErrorKind::UnexpectedEof => HostError::UnexpectedEof,
        _ => HostError::Other(err.to_string()),
    }
}

/// Linux implementation of [`HostBackend`] using `std::io`, `std::fs`, `std::env`, and `/dev/urandom`.
#[cfg(target_os = "linux")]
#[derive(Clone, Copy, Debug, Default)]
pub struct LinuxHostBackend;

#[cfg(target_os = "linux")]
impl HostBackend for LinuxHostBackend {
    fn console_read_line(&mut self) -> Result<String, HostError> {
        let mut line = String::new();
        let n = std::io::stdin()
            .read_line(&mut line)
            .map_err(map_io_error)?;
        if n == 0 {
            return Err(HostError::UnexpectedEof);
        }
        Ok(line)
    }

    fn console_write(&mut self, text: &str) -> Result<(), HostError> {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        out.write_all(text.as_bytes()).map_err(map_io_error)?;
        out.flush().map_err(map_io_error)
    }

    fn console_write_line(&mut self, text: &str) -> Result<(), HostError> {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        out.write_all(text.as_bytes()).map_err(map_io_error)?;
        out.write_all(b"\n").map_err(map_io_error)?;
        out.flush().map_err(map_io_error)
    }

    fn file_read(&mut self, path: &str) -> Result<String, HostError> {
        std::fs::read_to_string(path).map_err(map_io_error)
    }

    fn file_write(&mut self, path: &str, content: &str) -> Result<(), HostError> {
        std::fs::write(path, content).map_err(map_io_error)
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, HostError> {
        let mut entries = Vec::new();
        for entry in std::fs::read_dir(path).map_err(map_io_error)? {
            let entry = entry.map_err(map_io_error)?;
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| HostError::InvalidUtf8)?;
            entries.push(name);
        }
        entries.sort_unstable();
        Ok(entries)
    }

    fn file_metadata(&mut self, path: &str) -> Result<FileMeta, HostError> {
        let meta = std::fs::metadata(path).map_err(map_io_error)?;
        Ok(FileMeta {
            size: meta.len(),
            is_dir: meta.is_dir(),
            is_file: meta.is_file(),
        })
    }

    fn env_get(&mut self, key: &str) -> Option<String> {
        std::env::var(key).ok()
    }

    fn env_args(&mut self) -> Vec<String> {
        std::env::args().collect()
    }

    fn rand_u64(&mut self) -> Result<u64, HostError> {
        let bytes = self.rand_bytes(8)?;
        let mut buf = [0u8; 8];
        buf.copy_from_slice(&bytes);
        Ok(u64::from_le_bytes(buf))
    }

    fn rand_bytes(&mut self, len: usize) -> Result<Vec<u8>, HostError> {
        use std::io::Read;
        let mut file = std::fs::File::open("/dev/urandom").map_err(map_io_error)?;
        let mut buf = vec![0u8; len];
        file.read_exact(&mut buf).map_err(map_io_error)?;
        Ok(buf)
    }
}

/// Fallback backend for non-Linux targets, reporting unsupported host errors cleanly.
#[cfg(not(target_os = "linux"))]
#[derive(Clone, Copy, Debug, Default)]
pub struct UnsupportedHostBackend;

#[cfg(not(target_os = "linux"))]
impl UnsupportedHostBackend {
    fn unsupported<T>(&self) -> Result<T, HostError> {
        Err(HostError::UnsupportedPlatform(std::env::consts::OS))
    }
}

#[cfg(not(target_os = "linux"))]
impl HostBackend for UnsupportedHostBackend {
    fn console_read_line(&mut self) -> Result<String, HostError> {
        self.unsupported()
    }
    fn console_write(&mut self, _text: &str) -> Result<(), HostError> {
        self.unsupported()
    }
    fn console_write_line(&mut self, _text: &str) -> Result<(), HostError> {
        self.unsupported()
    }
    fn file_read(&mut self, _path: &str) -> Result<String, HostError> {
        self.unsupported()
    }
    fn file_write(&mut self, _path: &str, _content: &str) -> Result<(), HostError> {
        self.unsupported()
    }
    fn file_list(&mut self, _path: &str) -> Result<Vec<String>, HostError> {
        self.unsupported()
    }
    fn file_metadata(&mut self, _path: &str) -> Result<FileMeta, HostError> {
        self.unsupported()
    }
    fn env_get(&mut self, _key: &str) -> Option<String> {
        None
    }
    fn env_args(&mut self) -> Vec<String> {
        Vec::new()
    }
    fn rand_u64(&mut self) -> Result<u64, HostError> {
        self.unsupported()
    }
    fn rand_bytes(&mut self, _len: usize) -> Result<Vec<u8>, HostError> {
        self.unsupported()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_op_from_names_round_trips_all_stdlib_ops() {
        let cases = [
            ("console", "read_line", HostOp::ConsoleReadLine),
            ("console", "write", HostOp::ConsoleWrite),
            ("console", "write_line", HostOp::ConsoleWriteLine),
            ("file", "read", HostOp::FileRead),
            ("file", "write", HostOp::FileWrite),
            ("file", "list", HostOp::FileList),
            ("file", "metadata", HostOp::FileMetadata),
            ("env", "get", HostOp::EnvGet),
            ("env", "args", HostOp::EnvArgs),
            ("rand", "u64", HostOp::RandU64),
            ("rand", "bytes", HostOp::RandBytes),
        ];
        for (res, op, expected) in cases {
            assert_eq!(HostOp::from_names(res, op), Some(expected));
        }
        assert_eq!(HostOp::from_names("file", "delete"), None);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_backend_file_env_and_rand() {
        let mut backend = LinuxHostBackend;
        let dir = std::env::temp_dir().join(format!("iona-host-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let file = dir.join("hello.txt");
        let file_s = file.to_str().expect("utf8 path");

        backend.file_write(file_s, "hello iona").expect("write");
        assert_eq!(backend.file_read(file_s).expect("read"), "hello iona");

        let meta = backend.file_metadata(file_s).expect("metadata");
        assert_eq!(meta.size, 10);
        assert!(meta.is_file);
        assert!(!meta.is_dir);

        let entries = backend
            .file_list(dir.to_str().expect("utf8 dir"))
            .expect("list");
        assert_eq!(entries, vec!["hello.txt".to_owned()]);

        assert_eq!(
            backend.file_read(&format!("{file_s}.missing")),
            Err(HostError::NotFound)
        );

        let _ = std::fs::remove_dir_all(&dir);

        assert!(backend.env_get("PATH").is_some());
        assert!(!backend.env_args().is_empty());

        let r1 = backend.rand_u64().expect("rand u64");
        let r2 = backend.rand_u64().expect("rand u64");
        assert_ne!(r1, r2);
        assert_eq!(backend.rand_bytes(16).expect("rand bytes").len(), 16);
    }
}
