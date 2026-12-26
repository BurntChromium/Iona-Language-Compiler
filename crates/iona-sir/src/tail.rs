//! Tail positions. A statement is in tail position when nothing that matters runs after it on its
//! path before the function returns: a tail call there is the function's result, so the back end
//! may make it a tail call. The positions are decided once, when the module is sealed, and carried
//! as a column per function. The back end reads the column and decides nothing itself.

use crate::model::{Function, Module, RegionId, Stmt};

impl Module {
    /// Decides every function's tail positions. Called once, when the module is complete.
    pub fn seal(&mut self) {
        for index in 0..self.fns.len() {
            let tail = tail_statements(self, &self.fns[index]);
            self.fns[index].tail = tail;
        }
    }
}

/// Whether a release frees nothing: it releases a local that holds no heap object. Such a release
/// may follow a tail call, since nothing observable follows the call.
fn is_plain_release(m: &Module, f: &Function, stmt: Stmt) -> bool {
    match stmt {
        Stmt::Release(l) => !m.is_heap(f.locals[l.ix()].ty),
        _ => false,
    }
}

/// The statements in tail position, by a walk of the regions from the body backwards. A region's
/// paths continue into what follows it, and an exit continues at the end of its block, so a
/// statement before an exit to a block that ends the function is in tail position too.
fn tail_statements(m: &Module, f: &Function) -> Vec<bool> {
    let mut tail = vec![false; f.stmts.len()];
    // Whether the end of each block is in tail position, once its `Block` statement is seen. An
    // exit reaches the end of its block, which is seen before any exit to it.
    // The body's end is the function's return, so an exit to the body ends in tail position.
    let mut block_end = vec![false; f.regions.len()];
    block_end[0] = true;
    let mut work = vec![(RegionId(0), true)];
    while let Some((id, cont)) = work.pop() {
        let stmts = f.regions[id.ix()].stmts;
        let start = stmts.ix().start;
        // What runs after the statement being visited, walking the region backwards.
        let mut after = cont;
        for k in (0..stmts.count()).rev() {
            let g = start + k;
            match f.stmts[g] {
                Stmt::Assign { .. } => {
                    tail[g] = after;
                    after = false;
                }
                Stmt::Block(b) => {
                    block_end[b.ix()] = after;
                    work.push((b, after));
                    after = false;
                }
                Stmt::Match { arms, .. } => {
                    for arm in f.arms_of(arms) {
                        work.push((arm.body, after));
                    }
                    after = false;
                }
                Stmt::Exit(target) => after = block_end[target.ix()],
                Stmt::Unreachable => {}
                Stmt::Replace { .. } | Stmt::Drop(_) => after = false,
                Stmt::Release(_) => {
                    if !is_plain_release(m, f, f.stmts[g]) {
                        after = false;
                    }
                }
            }
        }
    }
    tail
}
