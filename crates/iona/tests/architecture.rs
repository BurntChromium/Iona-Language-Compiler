//! Architecture checks, read from the workspace's sources and manifests.
//!
//! - Each diagnostic code is raised only from the crates listed for it in `RAISERS`, and each
//!   listed crate raises it. A code raised from more than one crate states why for each.
//! - Each crate depends only on the crates listed for it in `DEPENDENCIES`.
//!
//! A raise is a `Code::Name` token on a source line that is not a comparison, a match arm, a
//! comment or an assertion, in the part of a file before its `#[cfg(test)]` module. A new raise
//! site or a new dependency fails here until its table entry states the reason.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use iona_base::Code;

/// Each code, and the crates that may raise it. A code with more than one crate gives a reason
/// for each of them.
const RAISERS: &[(Code, &[(&str, &str)])] = &[
    (
        Code::SyntaxError,
        &[
            ("iona-syntax", "the surface lexer and parser"),
            (
                "iona-core",
                "the textual core reader, which parses its own S-expression form",
            ),
        ],
    ),
    (
        Code::UnknownName,
        &[
            ("iona-resolve", "names of modules, imports and declarations"),
            (
                "iona-desugar",
                "constructor fields in patterns and record literals, and pipe targets",
            ),
            (
                "iona-infer",
                "methods and fields looked up on a receiver's type",
            ),
            (
                "iona-core",
                "locals, constructors and types of the textual reader, and `main`",
            ),
        ],
    ),
    (
        Code::TypeMismatch,
        &[
            (
                "iona-infer",
                "unification failures, including infinite types",
            ),
            (
                "iona-desugar",
                "a name or effect row used where a type belongs",
            ),
            (
                "iona-core",
                "intrinsic argument types and the reader's signature clauses",
            ),
        ],
    ),
    (
        Code::DuplicateName,
        &[
            ("iona-resolve", "names declared twice in one scope"),
            ("iona-desugar", "a pattern or record field bound twice"),
            (
                "iona-core",
                "the textual reader's declarations and patterns",
            ),
        ],
    ),
    (
        Code::WrongArgumentCount,
        &[
            ("iona-infer", "calls and constructor applications"),
            ("iona-desugar", "constructor patterns and type applications"),
            (
                "iona-core",
                "the shared call diagnostics, intrinsics and the reader's patterns",
            ),
        ],
    ),
    (Code::UseAfterMove, &[("iona-check", "")]),
    (Code::UseAfterKill, &[("iona-check", "")]),
    (Code::PartialMove, &[("iona-check", "")]),
    (Code::MoveOutOfReference, &[("iona-check", "")]),
    (Code::EditThroughView, &[("iona-check", "")]),
    (Code::ReferenceEscapes, &[("iona-check", "")]),
    (Code::NotCopyable, &[("iona-check", "")]),
    (
        Code::NonExhaustiveMatch,
        &[
            ("iona-core", "pattern match exhaustiveness checking"),
            (
                "iona-desugar",
                "session choice (`choose`/`offer`) missing an enum constructor label",
            ),
        ],
    ),
    (Code::RefutableLet, &[("iona-core", "")]),
    (Code::MatchTooComplex, &[("iona-core", "")]),
    (Code::LangItem, &[("iona-core", "")]),
    (
        Code::Frame,
        &[
            (
                "iona-core",
                "a call or parameter list that overflows a frame, as the front ends see it",
            ),
            (
                "iona-mir",
                "the frame check of built MIR, which reports a compiler bug",
            ),
        ],
    ),
    (Code::UnterminatedString, &[("iona-syntax", "")]),
    (Code::BadEscape, &[("iona-syntax", "")]),
    (Code::InvalidUnicodeScalar, &[("iona-syntax", "")]),
    (Code::BadNumber, &[("iona-syntax", "")]),
    (Code::NumberTooLarge, &[("iona-syntax", "")]),
    (Code::UnexpectedCharacter, &[("iona-syntax", "")]),
    (
        Code::NestingTooDeep,
        &[
            ("iona-syntax", "the parser's nesting bound"),
            ("iona-infer", "the bound on the depth of a type"),
        ],
    ),
    (Code::MissingModule, &[("iona-resolve", "")]),
    (Code::ImportCycle, &[("iona-resolve", "")]),
    (
        Code::PrivateAccess,
        &[
            ("iona-resolve", "names that are not visible from the module"),
            (
                "iona-infer",
                "fields hidden by `opaque`, which a receiver's type resolves",
            ),
        ],
    ),
    (Code::PubImportNeedsList, &[("iona-resolve", "")]),
    (
        Code::MissingBody,
        &[
            ("iona-resolve", "a function with no body"),
            ("iona-desugar", "an implementation method with no body"),
        ],
    ),
    (Code::MissingResultType, &[("iona-resolve", "")]),
    (Code::LangOutsideStd, &[("iona-resolve", "")]),
    (Code::LangRoleUnknown, &[("iona-resolve", "")]),
    (Code::LangRoleDuplicate, &[("iona-resolve", "")]),
    (Code::LangRoleMissing, &[("iona-resolve", "")]),
    (Code::LangRoleShape, &[("iona-resolve", "")]),
    (Code::AmbiguousConstructor, &[("iona-infer", "")]),
    (Code::TypeAnnotationNeeded, &[("iona-infer", "")]),
    (
        Code::UnknownTrait,
        &[
            (
                "iona-resolve",
                "a trait named in a bound or an implementation that is not in scope",
            ),
            (
                "iona-desugar",
                "a trait named in an implementation whose name resolves to something else",
            ),
        ],
    ),
    (Code::MissingMethod, &[("iona-desugar", "")]),
    (Code::ExtraMethod, &[("iona-desugar", "")]),
    (Code::MissingAssocType, &[("iona-desugar", "")]),
    (Code::ExtraAssocType, &[("iona-desugar", "")]),
    (
        Code::UnknownAssocType,
        &[
            (
                "iona-desugar",
                "a projection whose name no bound or data type declares",
            ),
            (
                "iona-infer",
                "a projection whose type has no implementation of its trait, or that names itself",
            ),
        ],
    ),
    (Code::AssocTypeReference, &[("iona-desugar", "")]),
    (Code::SignatureMismatch, &[("iona-desugar", "")]),
    (Code::DuplicateImpl, &[("iona-desugar", "")]),
    (Code::OrphanImpl, &[("iona-desugar", "")]),
    (Code::AmbiguousMethod, &[("iona-infer", "")]),
    (
        Code::TraitNotImplemented,
        &[(
            "iona-infer",
            "a use, or an implementation, whose type does not implement a bound, a trait or a supertrait",
        )],
    ),
    (Code::PatersonCondition, &[("iona-desugar", "")]),
    (Code::SupertraitCycle, &[("iona-desugar", "")]),
    (
        Code::NotSupportedYet,
        &[
            ("iona-desugar", "a form the front end does not take yet"),
            (
                "iona",
                "a form the run does not lower yet, reported where it runs",
            ),
        ],
    ),
    (Code::InferredRowWithoutBody, &[("iona-desugar", "")]),
    (Code::UndeclaredEffect, &[("iona-infer", "")]),
    (Code::PolymorphicRecursion, &[("iona-infer", "")]),
    (Code::UnprovenTermination, &[("iona-check", "")]),
    (Code::TerminationTooComplex, &[("iona-check", "")]),
    (Code::UnboundedType, &[("iona-desugar", "")]),
    (Code::MissingField, &[("iona-desugar", "")]),
];

/// Each crate, the crates its code may depend on, and the crates its tests may depend on in
/// addition. Test-only dependencies are listed separately so that they stay out of the build.
const DEPENDENCIES: &[(&str, &[&str], &[&str])] = &[
    ("iona-base", &[], &[]),
    ("iona-bc", &["iona-base"], &[]),
    ("iona-vm", &["iona-bc"], &[]),
    ("iona-syntax", &["iona-base"], &[]),
    ("iona-core", &["iona-base"], &[]),
    ("iona-resolve", &["iona-base", "iona-syntax"], &[]),
    (
        "iona-desugar",
        &["iona-base", "iona-core", "iona-resolve", "iona-syntax"],
        &[],
    ),
    (
        "iona-infer",
        &["iona-base", "iona-core"],
        &["iona-desugar", "iona-resolve"],
    ),
    ("iona-check", &["iona-base", "iona-core"], &["iona-infer"]),
    ("iona-sir", &["iona-base", "iona-core"], &[]),
    (
        "iona-mir",
        &["iona-base", "iona-bc", "iona-sir"],
        &["iona-vm"],
    ),
    (
        "iona",
        &[
            "iona-base",
            "iona-bc",
            "iona-check",
            "iona-core",
            "iona-desugar",
            "iona-infer",
            "iona-mir",
            "iona-resolve",
            "iona-sir",
            "iona-syntax",
            "iona-vm",
        ],
        &[],
    ),
    (
        "iona-bench",
        &[
            "iona",
            "iona-base",
            "iona-bc",
            "iona-check",
            "iona-core",
            "iona-desugar",
            "iona-infer",
            "iona-mir",
            "iona-resolve",
            "iona-sir",
            "iona-syntax",
            "iona-vm",
        ],
        &["criterion"],
    ),
];

fn crates_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The names of the workspace's crates, from the directories under `crates/`.
fn crate_names() -> BTreeSet<String> {
    fs::read_dir(crates_root())
        .expect("crates/ is readable")
        .map(|entry| {
            entry
                .expect("a directory entry")
                .file_name()
                .into_string()
                .unwrap()
        })
        .filter(|name| crates_root().join(name).join("Cargo.toml").is_file())
        .collect()
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("source directory is readable") {
        let path = entry.expect("a directory entry").path();
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

/// Whether a source line can raise a code: not a comment, a comparison, a match arm or an
/// assertion, which name a code without raising it.
fn is_raise_line(line: &str) -> bool {
    let trimmed = line.trim_start();
    !trimmed.starts_with("//")
        && !line.contains("=>")
        && !line.contains("==")
        && !line.contains("!=")
        && !line.contains("assert")
}

/// Each variant name of `Code`, mapped to the crates whose non-test source raises it.
fn raising_crates() -> BTreeMap<String, BTreeSet<String>> {
    let variants: BTreeSet<String> = Code::ALL.iter().map(|code| format!("{code:?}")).collect();
    let mut raised: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for krate in crate_names() {
        let mut files = Vec::new();
        let src = crates_root().join(&krate).join("src");
        if src.is_dir() {
            rust_files(&src, &mut files);
        }
        for file in files {
            let text = fs::read_to_string(&file).expect("source is readable");
            // Test modules sit at the end of each file.
            let body = text.split("#[cfg(test)]").next().unwrap_or("");
            for line in body.lines().filter(|line| is_raise_line(line)) {
                for part in line.split("Code::").skip(1) {
                    let ident: String = part
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    if variants.contains(&ident) {
                        raised.entry(ident).or_default().insert(krate.clone());
                    }
                }
            }
        }
    }
    raised
}

#[test]
fn every_code_has_a_raising_entry() {
    let listed: Vec<String> = RAISERS
        .iter()
        .map(|(code, _)| format!("{code:?}"))
        .collect();
    let mut unique = listed.clone();
    unique.sort();
    unique.dedup();
    assert_eq!(unique.len(), listed.len(), "a code is listed twice");
    let all: BTreeSet<String> = Code::ALL.iter().map(|code| format!("{code:?}")).collect();
    let listed: BTreeSet<String> = listed.into_iter().collect();
    assert_eq!(listed, all, "RAISERS must list every code, once");
}

#[test]
fn codes_are_raised_only_where_listed() {
    let raised = raising_crates();
    assert!(
        !raised.is_empty(),
        "no raise sites were found; the scan is broken"
    );
    let mut problems = Vec::new();
    for (code, allowed) in RAISERS {
        let name = format!("{code:?}");
        let expected: BTreeSet<String> =
            allowed.iter().map(|(krate, _)| krate.to_string()).collect();
        for (krate, reason) in allowed.iter() {
            if allowed.len() > 1 && reason.is_empty() {
                problems.push(format!("{name}: no reason given for `{krate}`"));
            }
        }
        let actual = raised.get(&name).cloned().unwrap_or_default();
        for krate in actual.difference(&expected) {
            problems.push(format!(
                "{name} is raised from `{krate}`, which is not listed"
            ));
        }
        for krate in expected.difference(&actual) {
            problems.push(format!(
                "{name} is listed for `{krate}`, which no longer raises it"
            ));
        }
    }
    assert!(
        problems.is_empty(),
        "diagnostic raise table:\n  {}",
        problems.join("\n  ")
    );
}

/// The names of the crates a manifest lists under `[dependencies]` and under `[dev-dependencies]`.
fn manifest_dependencies(text: &str) -> (Vec<String>, Vec<String>) {
    let mut normal = Vec::new();
    let mut dev = Vec::new();
    let mut section = String::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(header) = trimmed.strip_prefix('[') {
            section = header.trim_matches(|c| c == '[' || c == ']').to_string();
        } else if !trimmed.is_empty()
            && !trimmed.starts_with('#')
            && section.ends_with("dependencies")
        {
            let name: String = trimmed
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '-' || *c == '_')
                .collect();
            if section.starts_with("dev-") {
                dev.push(name);
            } else {
                normal.push(name);
            }
        }
    }
    (normal, dev)
}

#[test]
fn crates_depend_only_on_listed_crates() {
    let names = crate_names();
    let table: BTreeMap<&str, (&[&str], &[&str])> = DEPENDENCIES
        .iter()
        .map(|(krate, normal, dev)| (*krate, (*normal, *dev)))
        .collect();
    let mut problems = Vec::new();
    for krate in &names {
        let Some((normal_ok, dev_ok)) = table.get(krate.as_str()) else {
            problems.push(format!("`{krate}` has no entry in DEPENDENCIES"));
            continue;
        };
        let text = fs::read_to_string(crates_root().join(krate).join("Cargo.toml"))
            .expect("manifest is readable");
        let (normal, dev) = manifest_dependencies(&text);
        for dep in normal
            .iter()
            .filter(|dep| !normal_ok.contains(&dep.as_str()))
        {
            problems.push(format!(
                "`{krate}` depends on `{dep}`, which it is not allowed to"
            ));
        }
        for dep in dev
            .iter()
            .filter(|dep| !normal_ok.contains(&dep.as_str()) && !dev_ok.contains(&dep.as_str()))
        {
            problems.push(format!(
                "`{krate}` has the test dependency `{dep}`, which it is not allowed"
            ));
        }
    }
    for (krate, _, _) in DEPENDENCIES {
        if !names.contains(*krate) {
            problems.push(format!(
                "DEPENDENCIES lists `{krate}`, which is not a crate"
            ));
        }
    }
    assert!(
        problems.is_empty(),
        "crate dependencies:\n  {}",
        problems.join("\n  ")
    );
}
