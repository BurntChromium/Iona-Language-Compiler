//! Exhaustiveness of matches and irrefutability of `let` patterns. Both are decided once, here,
//! on a body whose patterns are final: inference calls it once every body is typed, for both
//! front ends. No other layer checks them.
//!
//! A match is exhaustive when no value escapes every arm. That is the usefulness of a wildcard row
//! against the arms (Maranget's algorithm): a column whose constructors are all named is split by
//! constructor, and any other column is reduced to the arms that have a catch-all there. An
//! integer column never has every value named, so it needs a catch-all.
//!
//! The cost is linear when no pattern nests: one column, grouped by constructor. A nested pattern
//! can make the splits multiply, so the check has a budget of steps. Past the budget the match is
//! reported as too complex, and the fix is a catch-all arm. A match with a catch-all arm is
//! exhaustive without any check. The reader already limits pattern nesting to
//! `iona_base::limits::MAX_PATTERN_DEPTH`, so the recursion here is bounded by that limit.

use std::collections::BTreeMap;

use iona_base::{Code, Diagnostic, Span};

use crate::ids::DefId;
use crate::program::{Body, DefKind, Kind, Program};
use crate::types::Ty;

/// The steps one body may spend on exhaustiveness. A match of flat patterns spends a step per arm
/// and per constructor, so the budget is only reached by nests that split many times.
const BUDGET: u32 = 1 << 20;

/// A pattern, as the check reads it: a catch-all, an integer, or a constructor with its
/// sub-patterns.
#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Lit,
    /// A constructor, and the error union the pattern matches when it is a member's constructor: the
    /// union's constructors are all the members' constructors.
    Ctor {
        ctor: DefId,
        union: Option<u32>,
        subs: Vec<Pat>,
    },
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
pub fn check_body(program: &Program, body: &Body) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    let mut check = Check { program, steps: 0 };
    for node in 0..body.len() {
        match body.kind[node] {
            Kind::Match => {
                let arms: Vec<usize> = body
                    .children(node)
                    .into_iter()
                    .skip(1)
                    .map(|arm| body.children(arm)[1])
                    .collect();
                // A catch-all arm matches every value, so nothing needs checking.
                if arms.iter().any(|&p| body.is_catch_all(p)) {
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
                let pattern = body.children(node)[2];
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

/// Reads a pattern node into the checker's form. The recursion is bounded by the pattern depth
/// limit, which the reader enforces before a body reaches this check.
fn build(program: &Program, body: &Body, node: usize) -> Pat {
    match body.kind[node] {
        Kind::PVar => Pat::Wild,
        Kind::PLit => Pat::Lit,
        Kind::PCtor => {
            let subs = body
                .children(node)
                .into_iter()
                .map(|sub| build(program, body, sub))
                .collect();
            // The matched type is an error union, possibly through a reference to it.
            let mut matched = body.ty[node];
            while let Ty::Ref(_, inner) = program.types.get(matched) {
                matched = inner;
            }
            let union = match program.types.get(matched) {
                Ty::Union(index) => Some(index),
                _ => None,
            };
            Pat::Ctor {
                ctor: DefId::new(body.payload[node] as usize),
                union,
                subs,
            }
        }
        _ => Pat::Wild,
    }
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
        let rows: Vec<Vec<Pat>> = arms
            .iter()
            .map(|&p| vec![build(self.program, body, p)])
            .collect();
        Ok(!self.useful(&rows, 1)?)
    }

    /// Whether some value vector of width `width` is matched by no row. Each column is split by
    /// the constructors its rows name, in one pass over the rows, so a split costs the rows, not
    /// the constructors times the rows.
    fn useful(&mut self, rows: &[Vec<Pat>], width: usize) -> Result<bool, Stop> {
        self.steps = self.steps.saturating_add(rows.len() as u32 + 1);
        if self.steps > BUDGET {
            return Err(Stop::Budget);
        }
        if width == 0 {
            return Ok(rows.is_empty());
        }
        // A row of catch-alls matches every value vector.
        if rows
            .iter()
            .any(|row| row.iter().all(|p| matches!(p, Pat::Wild)))
        {
            return Ok(false);
        }
        let mut groups: BTreeMap<DefId, Vec<Vec<Pat>>> = BTreeMap::new();
        let mut wild: Vec<Vec<Pat>> = Vec::new();
        // The column's type: a data type, or an error union, whose constructors are its members'.
        let mut column: Option<(DefId, Option<u32>)> = None;
        for row in rows {
            match &row[0] {
                Pat::Ctor { ctor, union, subs } => {
                    column.get_or_insert_with(|| (self.data_of(*ctor), *union));
                    let mut tail = subs.clone();
                    tail.extend_from_slice(&row[1..]);
                    groups.entry(*ctor).or_default().push(tail);
                }
                Pat::Wild => wild.push(row[1..].to_vec()),
                // An integer names one value of a column that holds no constructors.
                Pat::Lit => {}
            }
        }
        let complete = match column {
            Some((data, None)) => groups.len() == self.ctor_count(data),
            Some((_, Some(union))) => groups.len() == self.union_ctor_count(union),
            None => false,
        };
        if !complete {
            // Some value is named by no constructor, so only the catch-all rows can match it.
            return self.useful(&wild, width - 1);
        }
        for (ctor, mut specialized) in groups {
            let arity = self.arity_of(ctor);
            for tail in &wild {
                let mut row = vec![Pat::Wild; arity];
                row.extend_from_slice(tail);
                specialized.push(row);
            }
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

    /// The constructors of an error union: the members' constructors, one after another.
    fn union_ctor_count(&self, union: u32) -> usize {
        self.program.types.union_ctor_count(union) as usize
    }

    fn ctor_count(&self, data: DefId) -> usize {
        match &self.program.defs[data.index()].kind {
            DefKind::Data { ctors } => ctors.len(),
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
