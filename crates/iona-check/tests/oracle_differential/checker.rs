//! The two verdicts a program gets: the Rust checker's, on the textual core of the program, and
//! the oracle's, on the program in the model's text form. Each is accept or reject, and the
//! oracle's reject carries the rule and premise that failed, so a disagreement can be classified.

use std::io::{BufRead, BufReader, Write};
use std::path::Path as FsPath;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use iona_base::{Severity, SourceMap};
use iona_infer::read_textual;

/// The Rust checker's verdict on a program's textual core.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RustVerdict {
    Accept,
    /// The codes of the ownership diagnostics that rejected the program.
    Reject(Vec<&'static str>),
    /// The reader rejected the program, or found a compiler bug. The translation must not produce
    /// such a program, so this is a fault of the translation, not a verdict.
    Fault(String),
}

/// The Rust checker's verdict: read the program, then check its ownership. A program the reader
/// rejects is a fault, not a rejection, because only ownership is being compared.
pub fn rust_verdict(text: &str) -> RustVerdict {
    let mut map = SourceMap::new();
    let file = match map.add("<differential>", text) {
        Ok(file) => file,
        Err(error) => return RustVerdict::Fault(format!("{error}")),
    };
    let mut read = read_textual(&mut map, &[file]);
    if !read.bugs.is_empty() {
        return RustVerdict::Fault(format!("compiler bug: {:?}", read.bugs));
    }
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    if !errors.is_empty() {
        return RustVerdict::Fault(format!("reader: {errors:?}"));
    }
    let owned = iona_check::check(&mut read.program);
    let codes: Vec<&'static str> = owned
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    if codes.is_empty() {
        RustVerdict::Accept
    } else {
        RustVerdict::Reject(codes)
    }
}

/// The oracle's verdict on one program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleVerdict {
    Accept,
    /// The rule that failed, and the premise.
    Reject {
        rule: String,
        why: String,
    },
    /// The oracle could not read the program: a fault of the text form.
    Error(String),
}

impl OracleVerdict {
    fn parse(line: &str) -> OracleVerdict {
        if line == "accept" {
            return OracleVerdict::Accept;
        }
        if let Some(rest) = line.strip_prefix("reject ") {
            let mut words = rest.split_whitespace();
            let rule = words.next().unwrap_or("?").to_string();
            let why = words.next().unwrap_or("?").to_string();
            return OracleVerdict::Reject { rule, why };
        }
        OracleVerdict::Error(line.to_string())
    }

    /// The rule and premise as one word, for a class name.
    pub fn label(&self) -> String {
        match self {
            OracleVerdict::Accept => "accept".to_string(),
            OracleVerdict::Reject { rule, why } => format!("reject {rule}/{why}"),
            OracleVerdict::Error(message) => format!("error {message}"),
        }
    }
}

/// The batch oracle: one process, given many programs and answering one line each.
pub struct Oracle {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Oracle {
    /// Starts the oracle at `path`, or reports why it cannot.
    pub fn spawn(path: &FsPath) -> std::io::Result<Oracle> {
        let mut child = Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = BufReader::new(child.stdout.take().expect("piped stdout"));
        Ok(Oracle {
            child,
            stdin,
            stdout,
        })
    }

    /// The verdicts of a batch, in order. The lines are written by a second thread, so a large
    /// batch cannot fill the pipes and deadlock.
    pub fn verdicts(&mut self, lines: &[String]) -> std::io::Result<Vec<OracleVerdict>> {
        let stdin = &mut self.stdin;
        std::thread::scope(|scope| {
            let writer = scope.spawn(move || -> std::io::Result<()> {
                for line in lines {
                    stdin.write_all(line.as_bytes())?;
                    stdin.write_all(b"\n")?;
                }
                stdin.flush()
            });
            let mut out = Vec::with_capacity(lines.len());
            for _ in lines {
                let mut answer = String::new();
                let read = self.stdout.read_line(&mut answer)?;
                if read == 0 {
                    return Err(std::io::Error::other("the oracle closed its output early"));
                }
                out.push(OracleVerdict::parse(answer.trim_end()));
            }
            writer
                .join()
                .map_err(|_| std::io::Error::other("the writer thread panicked"))??;
            Ok(out)
        })
    }
}

impl Drop for Oracle {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The class of a disagreement: its direction, the oracle's label and the checker's codes. Two
/// programs are in the same class when they disagree in the same way.
pub fn class_key(rust: &RustVerdict, oracle: &OracleVerdict) -> String {
    let codes = match rust {
        RustVerdict::Reject(codes) => codes.join(","),
        _ => "-".to_string(),
    };
    let direction = match rust {
        RustVerdict::Accept => "rust accepts",
        _ => "rust rejects",
    };
    format!("{direction}; oracle {}; rust {codes}", oracle.label())
}
