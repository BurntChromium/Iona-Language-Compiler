//! Termination: the size-change check of one strongly connected component.
//!
//! Own records, for each call between functions of one component, a call matrix: for each
//! parameter of the callee and each parameter of the caller, whether the argument is strictly
//! smaller (`<`), at most equal (`≤`), or unrelated. Terminate reads those matrices and checks
//! the size-change principle (Lee, Jones and Ben-Amram): every infinite sequence of calls has an
//! infinite descent in some parameter. It composes the matrices until no new one appears, and a
//! function fails when some idempotent matrix from it to itself has no `<` on its diagonal.
//!
//! A call through a trait method runs one of the method's implementations, which is not known
//! here. Its edges to the implementations in the component are [`Matrix::Unknown`]: they carry no
//! descent, so any cycle through them fails. Terminate forgets the matrices once it has checked
//! them; no later layer reads them.

use std::collections::{HashMap, HashSet};

use iona_base::{Code, Diagnostic};
use iona_core::Program;

/// Whether the termination errors are part of [`crate::check`]. It is off: the check runs, and
/// [`crate::termination`] reports its diagnostics, but a program is not rejected for them until
/// the check stops rejecting programs that terminate. Counting down an `Int` is rejected, since
/// the check has no `Int` measure yet, and so is recursion that alternates which argument shrinks.
pub const ENFORCED: bool = false;

/// Whether a diagnostic code is one of the termination check's.
pub fn is_termination(code: Code) -> bool {
    matches!(
        code,
        Code::UnprovenTermination | Code::TerminationTooComplex
    )
}

/// The most matrices one component may close to. A component that needs more is reported as
/// `termination-too-complex`, which names it, rather than checked for longer.
pub const BUDGET: usize = 4096;

/// A cell that relates nothing.
pub const UNRELATED: u8 = 0;
/// A cell that says the argument is at most equal to the parameter.
pub const LE: u8 = 1;
/// A cell that says the argument is strictly smaller than the parameter.
pub const LT: u8 = 2;

/// The relation between a call's arguments and the caller's parameters.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Matrix {
    /// A call Terminate cannot see through: nothing is related, so no cycle through it descends.
    Unknown,
    /// `cells[row * cols + col]` relates callee parameter `row` to caller parameter `col`, as
    /// [`UNRELATED`], [`LE`] or [`LT`].
    Cells {
        rows: u32,
        cols: u32,
        cells: Vec<u8>,
    },
}

impl Matrix {
    /// A matrix of `rows` by `cols` cells that relates nothing.
    pub fn unrelated(rows: u32, cols: u32) -> Matrix {
        Matrix::Cells {
            rows,
            cols,
            cells: vec![UNRELATED; (rows * cols) as usize],
        }
    }

    /// Sets the relation of callee parameter `row` to caller parameter `col`, keeping the stronger
    /// of the relations already set there.
    pub fn relate(&mut self, row: u32, col: u32, rel: u8) {
        if let Matrix::Cells { cols, cells, .. } = self {
            let cell = &mut cells[(row * *cols + col) as usize];
            *cell = (*cell).max(rel);
        }
    }

    /// The matrix of a path: `outer` after `inner`. A cell relates through some middle parameter
    /// when both steps relate; a strict step makes the path strict, and the path keeps the
    /// strongest relation any middle parameter gives.
    fn after(outer: &Matrix, inner: &Matrix) -> Matrix {
        let (
            Matrix::Cells {
                rows,
                cols,
                cells: outer_cells,
            },
            Matrix::Cells {
                rows: inner_rows,
                cols: inner_cols,
                cells: inner_cells,
            },
        ) = (outer, inner)
        else {
            return Matrix::Unknown;
        };
        if cols != inner_rows {
            return Matrix::Unknown;
        }
        let (rows, cols, inner_cols) = (*rows as usize, *cols as usize, *inner_cols as usize);
        let mut out = vec![UNRELATED; rows * inner_cols];
        for k in 0..rows {
            for j in 0..inner_cols {
                let mut best = UNRELATED;
                for i in 0..cols {
                    let a = outer_cells[k * cols + i];
                    let b = inner_cells[i * inner_cols + j];
                    best = best.max(through(a, b));
                }
                out[k * inner_cols + j] = best;
            }
        }
        Matrix::Cells {
            rows: rows as u32,
            cols: inner_cols as u32,
            cells: out,
        }
    }

    /// Whether the matrix is the same after composing it with itself.
    fn idempotent(&self) -> bool {
        Matrix::after(self, self) == *self
    }

    /// Whether some parameter is strictly smaller on its own diagonal.
    fn strict_on_diagonal(&self) -> bool {
        match self {
            Matrix::Unknown => false,
            Matrix::Cells { rows, cols, cells } => {
                (0..(*rows).min(*cols)).any(|i| cells[(i * cols + i) as usize] == LT)
            }
        }
    }
}

/// The relation of a path through one middle parameter: strict if either step is strict, and
/// unrelated if either is.
fn through(a: u8, b: u8) -> u8 {
    if a == UNRELATED || b == UNRELATED {
        UNRELATED
    } else if a == LT || b == LT {
        LT
    } else {
        LE
    }
}

/// Checks the size-change principle for one component. `members` are the definitions of the
/// component's bodies, and `calls` are its call matrices, each as (caller, callee, matrix), with
/// both named by definition index. A function whose recursion does not descend is reported as
/// `unproven-termination` at its definition; a component past [`BUDGET`] is reported as
/// `termination-too-complex`.
pub fn check_component(
    program: &Program,
    members: &[usize],
    calls: Vec<(usize, usize, Matrix)>,
    method_calls: &[(usize, usize)],
    method_edges: &[(usize, usize)],
    diags: &mut Vec<Diagnostic>,
) {
    if calls.is_empty() && method_calls.is_empty() {
        return;
    }
    let position: HashMap<usize, usize> = members
        .iter()
        .enumerate()
        .map(|(i, &def)| (def, i))
        .collect();
    // A trait method called in the component has a vertex of its own, after the members, with an
    // unknown edge to each of its implementations in the component. A call to the method is then
    // one edge, not one per implementation. The vertex is not a member, so it is never reported.
    let mut method_vertex: HashMap<usize, usize> = HashMap::new();
    for &(method, _) in method_edges {
        let next = members.len() + method_vertex.len();
        method_vertex.entry(method).or_insert(next);
    }
    let mut closure = Closure::new(members.len() + method_vertex.len());
    let mut reported_partial: HashSet<(usize, usize)> = HashSet::new();
    for (caller, callee, matrix) in calls {
        if !program.defs[caller].partial && program.defs[callee].partial {
            if reported_partial.insert((caller, callee)) {
                let caller_def = &program.defs[caller];
                let callee_def = &program.defs[callee];
                diags.push(
                    Diagnostic::new(
                        Code::UnprovenTermination,
                        format!(
                            "total function `{}` cannot call partial function `{}`",
                            caller_def.name, callee_def.name
                        ),
                    )
                    .with_primary(caller_def.span, "calls a partial function")
                    .with_secondary(callee_def.span, "marked `partial` here"),
                );
            }
            continue;
        }
        if program.defs[caller].partial || program.defs[callee].partial {
            continue;
        }
        if let (Some(&from), Some(&to)) = (position.get(&caller), position.get(&callee)) {
            closure.insert(from, to, matrix);
        }
    }
    for &(caller, method) in method_calls {
        if program.defs[caller].partial {
            continue;
        }
        if let (Some(&from), Some(&to)) = (position.get(&caller), method_vertex.get(&method)) {
            closure.insert(from, to, Matrix::Unknown);
        }
    }
    for &(method, implementation) in method_edges {
        if program.defs[implementation].partial {
            continue;
        }
        if let (Some(&from), Some(&to)) =
            (method_vertex.get(&method), position.get(&implementation))
        {
            closure.insert(from, to, Matrix::Unknown);
        }
    }
    while let Some(index) = closure.work.pop() {
        if closure.set.len() > BUDGET {
            let names: Vec<&str> = members
                .iter()
                .map(|&def| program.defs[def].name.as_str())
                .collect();
            let first = members.iter().min().copied().unwrap_or(0);
            let shown = match names.as_slice() {
                [only] => format!("`{only}`"),
                [a, b] => format!("`{a}` and `{b}`"),
                [a, rest @ ..] => format!("`{a}` and {} others", rest.len()),
                [] => "a component".to_string(),
            };
            diags.push(
                Diagnostic::new(
                    Code::TerminationTooComplex,
                    format!(
                        "the size-change check of {shown} needs more than {BUDGET} call matrices"
                    ),
                )
                .with_primary(program.defs[first].span, "this recursive component"),
            );
            return;
        }
        closure.extend(index);
    }
    let mut failing: Vec<usize> = closure
        .failing
        .iter()
        .enumerate()
        .filter(|(i, bad)| **bad && *i < members.len() && !program.defs[members[*i]].partial)
        .map(|(i, _)| members[i])
        .collect();
    failing.sort_unstable();
    for def in failing {
        let definition = &program.defs[def];
        diags.push(
            Diagnostic::new(
                Code::UnprovenTermination,
                format!(
                    "`{}` may not terminate: its recursive calls do not all pass a smaller argument",
                    definition.name
                ),
            )
            .with_primary(definition.span, "recursion here does not descend"),
        );
    }
}

/// The closure of the matrices of one component: every composition of matrices along a path, each
/// kept once, with the functions whose recursion fails.
struct Closure {
    set: Vec<(usize, usize, Matrix)>,
    seen: HashSet<(usize, usize, Matrix)>,
    from: Vec<Vec<usize>>,
    to: Vec<Vec<usize>>,
    work: Vec<usize>,
    failing: Vec<bool>,
}

impl Closure {
    fn new(count: usize) -> Self {
        Closure {
            set: Vec::new(),
            seen: HashSet::new(),
            from: vec![Vec::new(); count],
            to: vec![Vec::new(); count],
            work: Vec::new(),
            failing: vec![false; count],
        }
    }

    /// Adds a matrix from `from` to `to`, unless it is already in the closure.
    fn insert(&mut self, from: usize, to: usize, matrix: Matrix) {
        let key = (from, to, matrix);
        if self.seen.contains(&key) {
            return;
        }
        let index = self.set.len();
        self.seen.insert(key.clone());
        if from == to && key.2.idempotent() && !key.2.strict_on_diagonal() {
            self.failing[from] = true;
        }
        self.from[from].push(index);
        self.to[to].push(index);
        self.set.push(key);
        self.work.push(index);
    }

    /// Composes the matrix at `index` with every matrix that continues or precedes it.
    fn extend(&mut self, index: usize) {
        let (x, y, m) = self.set[index].clone();
        let after_y = self.from[y].clone();
        for k in after_y {
            let (_, z, next) = self.set[k].clone();
            self.insert(x, z, Matrix::after(&next, &m));
        }
        let before_x = self.to[x].clone();
        for k in before_x {
            let (w, _, prev) = self.set[k].clone();
            self.insert(w, y, Matrix::after(&m, &prev));
        }
    }
}
