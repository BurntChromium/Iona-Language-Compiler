//! Reducibility and the loop nesting forest.
//!
//! A function's control flow must be reducible: every retreating edge of the depth-first search
//! (an edge to an ancestor) must go to a dominator. The verifier rejects anything else, and the
//! emitter relies on it. The loop forest is built with Havlak's algorithm: headers are processed
//! in reverse preorder, and each loop's body is collected by walking backwards from its back-edge
//! sources. A union-find merges each collected block into its loop's header, so every block is
//! merged once. Each block is visited for each of its predecessor edges, so the whole pass is
//! near-linear (`O(m α(n))`).
//!
//! The loop tree gets binary lifting tables. They answer the one question liveness asks: for a use
//! in block `u` of a value defined in block `d`, which is the outermost loop containing `u` that
//! does not contain `d`? That query takes `O(log loops)` time, and the tables cost `O(loops log
//! loops)`.

use crate::cfg::Cfg;
use crate::model::BlockId;

const NONE: u32 = u32::MAX;

/// The loop forest of one function, and whether its control flow is reducible.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Loops {
    /// Whether the control flow is reducible.
    pub reducible: bool,
    /// The source of the first edge that makes the flow irreducible, if any.
    pub irreducible_edge: Option<BlockId>,
    /// The innermost loop containing each block, as its header; blocks outside every loop, and
    /// the loop tree's root, hold the root index `n`. A header belongs to its own loop.
    node: Vec<u32>,
    /// The loop tree's binary lifting tables: `up[k][x]` is the `2^k`-th ancestor of `x`.
    up: Vec<Vec<u32>>,
    /// The depth of each loop tree node, the root at depth zero.
    depth: Vec<u32>,
    /// For each header, the largest reverse-postorder position of a block in its loop.
    last_rpo: Vec<u32>,
}

fn find(uf: &mut [u32], mut x: usize) -> usize {
    while uf[x] as usize != x {
        uf[x] = uf[uf[x] as usize];
        x = uf[x] as usize;
    }
    x
}

impl Loops {
    /// Builds the forest of a function's control flow.
    pub fn build(cfg: &Cfg) -> Loops {
        let n = cfg.dfs.len();
        let root = n as u32;

        // Reducibility: every retreating edge goes to a dominator.
        let mut irreducible_edge = None;
        'scan: for &p in &cfg.rpo {
            for &s in cfg.succs_of(p) {
                if cfg.is_dfs_ancestor(s, p) && !cfg.dominates(s, p) {
                    irreducible_edge = Some(p);
                    break 'scan;
                }
            }
        }
        if irreducible_edge.is_some() {
            return Loops {
                reducible: false,
                irreducible_edge,
                ..Loops::default()
            };
        }

        // Havlak's pass. `header[x]` is the loop that directly contains `x`, once `x` has been
        // collected into one.
        let mut header = vec![NONE; n];
        let mut is_header = vec![false; n];
        let mut uf: Vec<u32> = (0..n as u32).collect();
        // `mark[x] == w` records that `x` was collected into the loop of `w`.
        let mut mark = vec![NONE; n];
        for &w in cfg.preorder.iter().rev() {
            let w = w.ix();
            let wid = BlockId(w as u32);
            let mut body: Vec<usize> = Vec::new();
            for &v in cfg.preds_of(wid) {
                if !cfg.is_dfs_ancestor(wid, v) {
                    continue;
                }
                is_header[w] = true;
                if v.ix() == w {
                    continue;
                }
                let r = find(&mut uf, v.ix());
                if r != w && mark[r] != w as u32 {
                    mark[r] = w as u32;
                    body.push(r);
                }
            }
            if !is_header[w] {
                continue;
            }
            let mut work = body.clone();
            while let Some(x) = work.pop() {
                for &y in cfg.preds_of(BlockId(x as u32)) {
                    let y = find(&mut uf, y.ix());
                    if y != w && cfg.is_dfs_ancestor(wid, BlockId(y as u32)) && mark[y] != w as u32
                    {
                        mark[y] = w as u32;
                        body.push(y);
                        work.push(y);
                    }
                }
            }
            for &x in &body {
                header[x] = w as u32;
                uf[x] = w as u32;
            }
        }

        // The loop tree: a loop's parent is the loop that directly contains its header.
        let parent = |x: usize| -> u32 {
            if x == n || header[x] == NONE {
                root
            } else {
                header[x]
            }
        };
        let mut node = vec![root; n];
        for x in 0..n {
            node[x] = if is_header[x] {
                x as u32
            } else if header[x] == NONE {
                root
            } else {
                header[x]
            };
        }

        // Depths, in preorder: a loop's ancestors come before it.
        let mut depth = vec![0u32; n + 1];
        for &h in &cfg.preorder {
            let h = h.ix();
            if is_header[h] {
                depth[h] = depth[parent(h) as usize] + 1;
            }
        }

        // Binary lifting over the loop tree, which has `n + 1` nodes.
        let max_depth = depth.iter().copied().max().unwrap_or(0);
        let levels = (u32::BITS - max_depth.leading_zeros()).max(1) as usize;
        let mut up = vec![vec![root; n + 1]; levels];
        for (x, slot) in up[0].iter_mut().enumerate() {
            *slot = parent(x);
        }
        for k in 1..levels {
            for x in 0..=n {
                up[k][x] = up[k - 1][up[k - 1][x] as usize];
            }
        }

        // The last reverse-postorder position inside each loop, including its nested loops.
        let mut last_rpo = vec![0u32; n];
        for (b, &pos) in cfg.rpo_pos.iter().enumerate() {
            if pos == NONE {
                continue;
            }
            let l = node[b] as usize;
            if l < n {
                last_rpo[l] = last_rpo[l].max(pos);
            }
        }
        for &h in cfg.preorder.iter().rev() {
            let h = h.ix();
            if is_header[h] && header[h] != NONE {
                let p = header[h] as usize;
                last_rpo[p] = last_rpo[p].max(last_rpo[h]);
            }
        }

        Loops {
            reducible: true,
            irreducible_edge: None,
            node,
            up,
            depth,
            last_rpo,
        }
    }

    fn lift(&self, mut x: usize, steps: u32) -> usize {
        for (k, table) in self.up.iter().enumerate() {
            if steps >> k & 1 == 1 {
                x = table[x] as usize;
            }
        }
        x
    }

    /// The reverse-postorder position of the last block of a loop, including its nested loops.
    pub fn last_rpo(&self, header: BlockId) -> u32 {
        self.last_rpo[header.ix()]
    }

    /// For each block `d`, the largest reverse-postorder position of a loop that a value defined
    /// in `d` may be live across, or zero when there is none. These are the loops headed in
    /// `d`'s dominator subtree and the outermost loop containing `d`.
    ///
    /// A value is live only in blocks its definition dominates, and those come after it in
    /// reverse postorder. A loop reached from the definition can be laid out after a later use,
    /// so the value's hull must reach past that loop's last block. Every loop that holds a live
    /// block is in one of the two sets above, so one bottom-up pass over the dominator tree
    /// gives every block's answer, in linear time apart from the binary lifting for the
    /// outermost loop.
    pub fn live_across_rpo(&self, cfg: &Cfg) -> Vec<u32> {
        let n = self.node.len();
        let mut sub: Vec<u32> = (0..n)
            .map(|b| {
                if self.node[b] as usize == b {
                    self.last_rpo[b]
                } else {
                    0
                }
            })
            .collect();
        for &b in cfg.rpo.iter().skip(1).rev() {
            let p = cfg.idom[b.ix()].ix();
            sub[p] = sub[p].max(sub[b.ix()]);
        }
        (0..n)
            .map(|d| {
                let mut best = sub[d];
                let x = self.node[d] as usize;
                if x < n {
                    let outer = self.lift(x, self.depth[x] - 1);
                    best = best.max(self.last_rpo[outer]);
                }
                best
            })
            .collect()
    }
}
