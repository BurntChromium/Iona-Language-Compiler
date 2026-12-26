//! Exhaustiveness of matches and irrefutability of `let` patterns. Both are decided once, here,
//! when the body is read; no later layer checks them again.
//!
//! A match is exhaustive when no value escapes every arm. That is the usefulness of a wildcard row
//! against the arms (Maranget's algorithm): a column whose constructors are all named is split by
//! constructor, and any other column is reduced to the arms that have a catch-all there. An
//! integer column never has every value named, so it needs a catch-all.
//!
//! The cost is linear when no pattern nests: one column, grouped by constructor. A nested pattern
//! can make the splits multiply, so the check has a budget of steps, and a pattern nested deeper
//! than `MAX_NEST` is not read at all. Past either limit the match is reported as too complex, and
//! the fix is a catch-all arm. A match with a catch-all arm is exhaustive without any check.

use iona_base::{Code, Diagnostic, Span};

use crate::ids::DefId;
use crate::program::{Body, DefKind, Kind, Program};

/// The steps one body may spend on exhaustiveness. A match of flat patterns spends a step per arm
/// and per constructor, so the budget is only reached by nests that split many times.
const BUDGET: u32 = 1 << 20;

/// The deepest pattern the check reads. Reading and splitting recurse once per level, so the
/// bound keeps the check within the stack; a deeper pattern is reported as too complex.
const MAX_NEST: u32 = 256;

/// A pattern, as the check reads it: a catch-all, an integer, or a constructor with its
/// sub-patterns.
#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Lit,
    Ctor { ctor: DefId, subs: Vec<Pat> },
}

/// Why the check could not answer: the budget ran out, or a pattern is nested too deeply.
#[derive(Debug, PartialEq, Eq)]
enum Stop {
    Budget,
}

/// The checker's state for one body.
struct Check<'p> {
    program: &'p Program,
    steps: u32,
}

/// Checks every match and `let` of a body. Each failure is reported once, at its node's span.
pub(super) fn check_body(program: &Program, body: &Body) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    let mut check = Check { program, steps: 0 };
    for node in 0..body.len() {
        match body.kind[node] {
            Kind::Match => {
                let arms: Vec<usize> = children(body, node)
                    .into_iter()
                    .skip(1)
                    .map(|arm| children(body, arm)[1])
                    .collect();
                // A catch-all arm matches every value, so nothing needs checking.
                if arms.iter().any(|&p| body.kind[p] == Kind::PVar) {
                    continue;
                }
                let span = body.origin[node];
                match check.exhaustive(body, &arms) {
                    Ok(true) => {}
                    Ok(false) => diags.push(non_exhaustive(span)),
                    Err(Stop::Budget) => diags.push(too_complex(span)),
                }
            }
            Kind::Let => {
                let pattern = children(body, node)[2];
                let span = body.origin[pattern];
                match check.exhaustive(body, &[pattern]) {
                    Ok(true) => {}
                    Ok(false) => diags.push(refutable(span)),
                    Err(Stop::Budget) => diags.push(too_complex(span)),
                }
            }
            _ => {}
        }
    }
    diags
}

/// The sub-patterns of a pattern, or the children of any node, left to right.
fn children(body: &Body, i: usize) -> Vec<usize> {
    let start = i + 1 - body.size[i] as usize;
    let mut out = Vec::new();
    let mut end = i;
    while end > start {
        let child = end - 1;
        out.push(child);
        end = child + 1 - body.size[child] as usize;
    }
    out.reverse();
    out
}

/// Reads a pattern node into the checker's form. A pattern nested deeper than `MAX_NEST` is
/// reported as a stop, before the recursion gets deep.
fn build(body: &Body, node: usize, depth: u32) -> Result<Pat, Stop> {
    if depth > MAX_NEST {
        return Err(Stop::Budget);
    }
    Ok(match body.kind[node] {
        Kind::PVar => Pat::Wild,
        Kind::PLit => Pat::Lit,
        Kind::PCtor => {
            let subs = children(body, node)
                .into_iter()
                .map(|sub| build(body, sub, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            Pat::Ctor {
                ctor: DefId::new(body.payload[node] as usize),
                subs,
            }
        }
        _ => Pat::Wild,
    })
}

fn non_exhaustive(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::NonExhaustiveMatch,
        "this match does not cover every value",
    )
    .with_primary(span, "some value matches no arm")
}

fn refutable(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::RefutableLet,
        "this `let` pattern does not match every value of its type",
    )
    .with_primary(span, "some values do not match")
}

fn too_complex(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::MatchTooComplex,
        "the exhaustiveness of this match is too deep to check",
    )
    .with_primary(span, "add a catch-all `_` arm")
}

impl Check<'_> {
    /// Whether the arm patterns, one column, cover every value of their type.
    fn exhaustive(&mut self, body: &Body, arms: &[usize]) -> Result<bool, Stop> {
        let rows = arms
            .iter()
            .map(|&p| build(body, p, 0).map(|pat| vec![pat]))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(!self.useful(&rows, 1)?)
    }

    /// Whether some value vector of width `width` is matched by no row. Rows are the patterns of
    /// the arms, one per column.
    fn useful(&mut self, rows: &[Vec<Pat>], width: usize) -> Result<bool, Stop> {
        self.steps = self.steps.saturating_add(rows.len() as u32 + 1);
        if self.steps > BUDGET {
            return Err(Stop::Budget);
        }
        if width == 0 {
            return Ok(rows.is_empty());
        }
        let heads: Vec<&Pat> = rows.iter().map(|row| &row[0]).collect();
        if width == 1 && heads.iter().any(|p| matches!(p, Pat::Wild)) {
            // A catch-all row matches every value of the one column.
            return Ok(false);
        }
        let first_ctor = heads.iter().find_map(|p| match p {
            Pat::Ctor { ctor, .. } => Some(*ctor),
            _ => None,
        });
        let Some(first) = first_ctor else {
            // Only catch-alls and integers head the column: the rows with a catch-all decide.
            return self.useful(&default_rows(rows), width - 1);
        };
        let data = self.data_of(first);
        let all = self.ctors_of(data);
        let complete = all.iter().all(|c| {
            heads
                .iter()
                .any(|p| matches!(p, Pat::Ctor { ctor, .. } if ctor == c))
        });
        if !complete {
            return self.useful(&default_rows(rows), width - 1);
        }
        if width == 1 {
            // One column of constructors, each named: a constructor's arms are its sub-patterns.
            for c in &all {
                let group: Vec<Vec<Pat>> = rows
                    .iter()
                    .filter_map(|row| match &row[0] {
                        Pat::Ctor { ctor, subs } if ctor == c => Some(subs.clone()),
                        _ => None,
                    })
                    .collect();
                let arity = self.arity_of(*c);
                if self.useful(&group, arity)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        for c in &all {
            let arity = self.arity_of(*c);
            let specialized: Vec<Vec<Pat>> = rows
                .iter()
                .filter_map(|row| specialize(row, *c, arity))
                .collect();
            if self.useful(&specialized, arity + width - 1)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn data_of(&self, ctor: DefId) -> DefId {
        match &self.program.defs[ctor.index()].kind {
            DefKind::Ctor { data, .. } => *data,
            _ => unreachable!("a pattern names a constructor"),
        }
    }

    fn ctors_of(&self, data: DefId) -> Vec<DefId> {
        match &self.program.defs[data.index()].kind {
            DefKind::Data { ctors } => ctors.clone(),
            _ => unreachable!("a constructor belongs to a data type"),
        }
    }

    fn arity_of(&self, ctor: DefId) -> usize {
        match &self.program.defs[ctor.index()].kind {
            DefKind::Ctor { fields, .. } => fields.len(),
            _ => unreachable!("a pattern names a constructor"),
        }
    }
}

/// The rows whose first column is a catch-all, without that column.
fn default_rows(rows: &[Vec<Pat>]) -> Vec<Vec<Pat>> {
    rows.iter()
        .filter(|row| matches!(row[0], Pat::Wild))
        .map(|row| row[1..].to_vec())
        .collect()
}

/// The row specialized to a constructor of the given arity: it matches when its first column is
/// that constructor (its sub-patterns come first) or a catch-all (wildcards for the sub-patterns).
fn specialize(row: &[Pat], ctor: DefId, arity: usize) -> Option<Vec<Pat>> {
    let mut out = match &row[0] {
        Pat::Ctor { ctor: c, subs } if *c == ctor => subs.clone(),
        Pat::Wild => vec![Pat::Wild; arity],
        _ => return None,
    };
    out.extend_from_slice(&row[1..]);
    Some(out)
}
