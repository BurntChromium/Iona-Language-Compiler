//! The shrinker: a greedy reduction of a disagreeing program to the smallest one in the same
//! class. Each round proposes every single-step reduction of the current program (a command
//! replaced by `skip`, a sequence cut to one side, an arm or a callee body reduced), renders each,
//! drops those the reader rejects (they are not programs), and asks the oracle about the rest in
//! one batch. The smallest reduction that still disagrees in the same class becomes the new
//! program. The loop ends when no reduction keeps the class.

use super::checker::{Oracle, OracleVerdict, RustVerdict, class_key, rust_verdict};
use super::model::Cmd;
use super::{Rendered, render};

/// Every program one reduction step away from `c`.
pub fn variants(c: &Cmd) -> Vec<Cmd> {
    let mut out = Vec::new();
    match c {
        Cmd::Skip => {}
        Cmd::Seq(a, b) => {
            out.push((**a).clone());
            out.push((**b).clone());
            out.push(Cmd::Skip);
            for a2 in variants(a) {
                out.push(Cmd::Seq(Box::new(a2), b.clone()));
            }
            for b2 in variants(b) {
                out.push(Cmd::Seq(a.clone(), Box::new(b2)));
            }
        }
        Cmd::Case(x, y, a, b) => {
            out.push(Cmd::Skip);
            out.push((**a).clone());
            out.push((**b).clone());
            for a2 in variants(a) {
                out.push(Cmd::Case(*x, *y, Box::new(a2), b.clone()));
            }
            for b2 in variants(b) {
                out.push(Cmd::Case(*x, *y, a.clone(), Box::new(b2)));
            }
        }
        Cmd::MatchRef(r, y, a, b) => {
            out.push(Cmd::Skip);
            out.push((**a).clone());
            out.push((**b).clone());
            for a2 in variants(a) {
                out.push(Cmd::MatchRef(*r, *y, Box::new(a2), b.clone()));
            }
            for b2 in variants(b) {
                out.push(Cmd::MatchRef(*r, *y, a.clone(), Box::new(b2)));
            }
        }
        Cmd::Call(call) => {
            out.push(Cmd::Skip);
            if !matches!(call.body, Cmd::Skip) {
                let mut shallow = (**call).clone();
                shallow.body = Cmd::Skip;
                out.push(Cmd::Call(Box::new(shallow)));
            }
            for body in variants(&call.body) {
                let mut inner = (**call).clone();
                inner.body = body;
                out.push(Cmd::Call(Box::new(inner)));
            }
        }
        _ => out.push(Cmd::Skip),
    }
    out
}

/// The smallest program in the class `key` that the shrinker can reach from `cmd`.
pub fn shrink(cmd: &Cmd, oracle: &mut Oracle, key: &str) -> Cmd {
    let mut current = cmd.clone();
    loop {
        // Only strictly smaller reductions, so the loop terminates. Each candidate is rendered
        // once; a candidate the translation cannot render well-typed is not a reduction.
        let mut candidates: Vec<(Cmd, Rendered)> = Vec::new();
        for v in variants(&current) {
            if v.size() >= current.size() {
                continue;
            }
            let rendered = render(&v);
            if matches!(rust_verdict(&rendered.rust), RustVerdict::Fault(_)) {
                continue;
            }
            candidates.push((v, rendered));
        }
        if candidates.is_empty() {
            return current;
        }
        candidates.sort_by_key(|(v, _)| v.size());
        let lines: Vec<String> = candidates.iter().map(|(_, r)| r.oracle.clone()).collect();
        let Ok(verdicts) = oracle.verdicts(&lines) else {
            return current;
        };
        let mut next = None;
        for ((v, rendered), oracle_verdict) in candidates.iter().zip(&verdicts) {
            if matches!(oracle_verdict, OracleVerdict::Error(_)) {
                continue;
            }
            let rust = rust_verdict(&rendered.rust);
            if class_key(&rust, oracle_verdict) == key {
                next = Some(v.clone());
                break;
            }
        }
        match next {
            Some(v) => current = v,
            None => return current,
        }
    }
}
