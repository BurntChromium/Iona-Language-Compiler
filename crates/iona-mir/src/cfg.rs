//! The control-flow facts of a function, computed once and shared by the verifier and the
//! emitter: successors and predecessors, reverse postorder, and the dominator tree.
//!
//! Dominators use Lengauer and Tarjan's algorithm with path compression, which is
//! `O(m log n)` in the worst case and near-linear in practice. Dominance queries are `O(1)`:
//! each block gets an interval of the dominator tree's preorder, and `a` dominates `b` when
//! `b`'s interval lies inside `a`'s.

use crate::loops::Loops;
use crate::model::{BlockId, Function, Term};

/// A marker for "no block" in the index arrays.
const NONE: u32 = u32::MAX;

/// The control-flow facts of one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cfg {
    /// The reachable blocks in reverse postorder. The entry is first.
    pub rpo: Vec<BlockId>,
    /// Each block's position in `rpo`, or `u32::MAX` when it is unreachable.
    pub rpo_pos: Vec<u32>,
    /// Each block's immediate dominator. The entry dominates itself.
    pub idom: Vec<BlockId>,
    /// Predecessors in compressed form: the predecessors of block `b` are
    /// `preds[pred_start[b] .. pred_start[b + 1]]`.
    pub pred_start: Vec<u32>,
    pub preds: Vec<BlockId>,
    /// Successors in compressed form: those of `b` are `succs[succ_start[b] .. succ_start[b+1]]`.
    pub succ_start: Vec<u32>,
    pub succs: Vec<BlockId>,
    /// Each reachable block's depth-first preorder number, or `u32::MAX`.
    pub dfs: Vec<u32>,
    /// One past the largest preorder number in each block's depth-first subtree.
    pub dfs_end: Vec<u32>,
    /// The reachable blocks in depth-first preorder.
    pub preorder: Vec<BlockId>,
    /// The loop forest and reducibility.
    pub loops: Loops,
    pre: Vec<u32>,
    post: Vec<u32>,
}

/// Appends the successors of a block's terminator to `out`, in the order they are written.
pub fn push_successors(func: &Function, block: BlockId, out: &mut Vec<BlockId>) {
    match &func.blocks[block.ix()].term {
        Term::Jump(t) => out.push(t.block),
        Term::Branch {
            then, otherwise, ..
        } => {
            out.push(then.block);
            out.push(otherwise.block);
        }
        Term::Switch { cases, default, .. } => {
            for case in &func.cases[cases.ix()] {
                out.push(case.target.block);
            }
            out.push(default.block);
        }
        Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
    }
}

impl Cfg {
    /// Computes the facts of a function, which must have at least one block.
    pub fn build(func: &Function) -> Cfg {
        let n = func.blocks.len();

        // Successors in compressed form.
        let mut succ_start = Vec::with_capacity(n + 1);
        let mut succs: Vec<BlockId> = Vec::new();
        for b in 0..n {
            succ_start.push(succs.len() as u32);
            push_successors(func, BlockId(b as u32), &mut succs);
        }
        succ_start.push(succs.len() as u32);
        let successors = |b: usize| &succs[succ_start[b] as usize..succ_start[b + 1] as usize];

        // Depth-first search from the entry: preorder numbers, parents, and postorder.
        let mut dfs_num = vec![NONE; n];
        let mut dfs_end = vec![NONE; n];
        let mut vertex: Vec<u32> = Vec::with_capacity(n);
        let mut parent_block: Vec<u32> = Vec::with_capacity(n);
        let mut postorder: Vec<u32> = Vec::with_capacity(n);
        let mut stack: Vec<(u32, u32)> = vec![(0, 0)];
        dfs_num[0] = 0;
        vertex.push(0);
        parent_block.push(NONE);
        while let Some(&(b, cursor)) = stack.last() {
            let next = successors(b as usize).get(cursor as usize).copied();
            stack.last_mut().expect("the stack is not empty").1 += 1;
            match next {
                Some(s) => {
                    if dfs_num[s.ix()] == NONE {
                        dfs_num[s.ix()] = vertex.len() as u32;
                        vertex.push(s.0);
                        parent_block.push(b);
                        stack.push((s.0, 0));
                    }
                }
                None => {
                    postorder.push(b);
                    dfs_end[b as usize] = vertex.len() as u32;
                    stack.pop();
                }
            }
        }
        let reachable = vertex.len();

        let mut rpo_pos = vec![NONE; n];
        let rpo: Vec<BlockId> = postorder
            .iter()
            .rev()
            .enumerate()
            .map(|(i, &b)| {
                rpo_pos[b as usize] = i as u32;
                BlockId(b)
            })
            .collect();

        // Predecessors among reachable blocks, in compressed form.
        let mut pred_count = vec![0u32; n + 1];
        for (b, &num) in dfs_num.iter().enumerate() {
            if num == NONE {
                continue;
            }
            for s in successors(b) {
                pred_count[s.ix() + 1] += 1;
            }
        }
        for i in 0..n {
            pred_count[i + 1] += pred_count[i];
        }
        let pred_start = pred_count.clone();
        let mut fill = pred_count;
        let mut preds = vec![BlockId(0); pred_start[n] as usize];
        for (b, &num) in dfs_num.iter().enumerate() {
            if num == NONE {
                continue;
            }
            for s in successors(b) {
                let slot = fill[s.ix()];
                preds[slot as usize] = BlockId(b as u32);
                fill[s.ix()] += 1;
            }
        }

        // Lengauer-Tarjan over the DFS numbering. `semi`, `ancestor`, `label` and the buckets
        // are indexed by DFS number.
        let mut parent = vec![0usize; reachable];
        for i in 1..reachable {
            parent[i] = dfs_num[parent_block[i] as usize] as usize;
        }
        let mut semi: Vec<usize> = (0..reachable).collect();
        let mut label: Vec<usize> = (0..reachable).collect();
        let mut ancestor = vec![usize::MAX; reachable];
        let mut bucket_head = vec![usize::MAX; reachable];
        let mut bucket_next = vec![usize::MAX; reachable];
        let mut idom_num = vec![0usize; reachable];
        let mut compress_stack: Vec<usize> = Vec::new();
        for i in (1..reachable).rev() {
            let block = vertex[i] as usize;
            for p in &preds[pred_start[block] as usize..pred_start[block + 1] as usize] {
                let v = dfs_num[p.ix()] as usize;
                let u = eval(&mut ancestor, &mut label, &semi, &mut compress_stack, v);
                if semi[u] < semi[i] {
                    semi[i] = semi[u];
                }
            }
            let s = semi[i];
            bucket_next[i] = bucket_head[s];
            bucket_head[s] = i;
            ancestor[i] = parent[i];
            let p = parent[i];
            let mut v = bucket_head[p];
            bucket_head[p] = usize::MAX;
            while v != usize::MAX {
                let next = bucket_next[v];
                let u = eval(&mut ancestor, &mut label, &semi, &mut compress_stack, v);
                idom_num[v] = if semi[u] < semi[v] { u } else { p };
                v = next;
            }
        }
        for i in 1..reachable {
            if idom_num[i] != semi[i] {
                idom_num[i] = idom_num[idom_num[i]];
            }
        }

        let mut idom = vec![BlockId(NONE); n];
        for i in 0..reachable {
            idom[vertex[i] as usize] = BlockId(vertex[idom_num[i]]);
        }

        // Dominator-tree intervals: the children of each block in compressed form, then a DFS
        // that numbers each block on entry (`pre`) and on exit (`post`).
        let mut child_start = vec![0u32; n + 1];
        for i in 1..reachable {
            child_start[vertex[idom_num[i]] as usize + 1] += 1;
        }
        for b in 0..n {
            child_start[b + 1] += child_start[b];
        }
        let mut child_fill = child_start.clone();
        let mut children = vec![0u32; reachable.saturating_sub(1)];
        for i in 1..reachable {
            let p = vertex[idom_num[i]] as usize;
            children[child_fill[p] as usize] = vertex[i];
            child_fill[p] += 1;
        }
        let mut pre = vec![NONE; n];
        let mut post = vec![NONE; n];
        let mut clock = 0u32;
        let mut tree_stack: Vec<(u32, u32)> = vec![(0, 0)];
        pre[0] = clock;
        clock += 1;
        while let Some(top) = tree_stack.len().checked_sub(1) {
            let (b, cursor) = tree_stack[top];
            let kids =
                &children[child_start[b as usize] as usize..child_start[b as usize + 1] as usize];
            if let Some(&c) = kids.get(cursor as usize) {
                tree_stack[top].1 += 1;
                pre[c as usize] = clock;
                clock += 1;
                tree_stack.push((c, 0));
            } else {
                post[b as usize] = clock;
                clock += 1;
                tree_stack.pop();
            }
        }

        let preorder: Vec<BlockId> = vertex.iter().map(|&b| BlockId(b)).collect();
        let mut cfg = Cfg {
            rpo,
            rpo_pos,
            idom,
            pred_start,
            preds,
            succ_start,
            succs,
            dfs: dfs_num,
            dfs_end,
            preorder,
            loops: Loops::default(),
            pre,
            post,
        };
        cfg.loops = Loops::build(&cfg);
        cfg
    }

    /// The predecessors of a block.
    pub fn preds_of(&self, block: BlockId) -> &[BlockId] {
        &self.preds[self.pred_start[block.ix()] as usize..self.pred_start[block.ix() + 1] as usize]
    }

    /// The successors of a block, in the order they are written.
    pub fn succs_of(&self, block: BlockId) -> &[BlockId] {
        &self.succs[self.succ_start[block.ix()] as usize..self.succ_start[block.ix() + 1] as usize]
    }

    /// Whether `a` is an ancestor of `b` in the depth-first tree, or `a` itself. Both reachable.
    pub fn is_dfs_ancestor(&self, a: BlockId, b: BlockId) -> bool {
        let (na, nb) = (self.dfs[a.ix()], self.dfs[b.ix()]);
        na <= nb && nb < self.dfs_end[a.ix()]
    }

    /// Whether the block is reachable from the entry.
    pub fn reachable(&self, block: BlockId) -> bool {
        self.rpo_pos[block.ix()] != NONE
    }

    /// Whether `a` dominates `b`. Every block dominates itself. Both must be reachable.
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        self.pre[a.ix()] <= self.pre[b.ix()] && self.post[b.ix()] <= self.post[a.ix()]
    }
}

/// The compressed path evaluation of Lengauer and Tarjan: the vertex with the smallest
/// semidominator on the path from `v` to the root of its forest, after compression.
fn eval(
    ancestor: &mut [usize],
    label: &mut [usize],
    semi: &[usize],
    stack: &mut Vec<usize>,
    v: usize,
) -> usize {
    if ancestor[v] == usize::MAX {
        return v;
    }
    compress(ancestor, label, semi, stack, v);
    label[v]
}

fn compress(
    ancestor: &mut [usize],
    label: &mut [usize],
    semi: &[usize],
    stack: &mut Vec<usize>,
    v: usize,
) {
    stack.clear();
    let mut x = v;
    while ancestor[x] != usize::MAX && ancestor[ancestor[x]] != usize::MAX {
        stack.push(x);
        x = ancestor[x];
    }
    while let Some(y) = stack.pop() {
        let a = ancestor[y];
        if semi[label[a]] < semi[label[y]] {
            label[y] = label[a];
        }
        ancestor[y] = ancestor[a];
    }
}
