//! matches

use super::scopes::body_top_bound;
use super::*;

impl<'a, 'e> Walker<'a, 'e> {
    /// Opens the match whose first arm starts at `marker`. The scrutinee is the subtree that ends
    /// just before it.
    pub(super) fn open_match(&mut self, marker: usize) {
        let scrut = self.pop();
        let scrut_size = marker
            .checked_sub(1)
            .and_then(|n| self.size_node[n].clone());
        self.store.set_logging(true);
        let mark = self.store.mark();
        self.frames.push(MatchFrame {
            scrut,
            scrut_size,
            mark,
            arms: Vec::new(),
        });
    }

    /// The end of one arm: the escape check and the ends of its locals, then the arm's changes
    /// are recorded and rolled back so the next arm starts from the state before the match.
    pub(super) fn arm_end(&mut self, i: usize) {
        let body_top = i - 1;
        let mut result = self.pop();
        let bound = body_top_bound(self.body, i);
        self.check_escape(&mut result, body_top, bound.clone());
        self.end_locals(i, bound.clone(), body_top);
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        let mark = frame.mark;
        let touched = self.store.touched_since(mark);
        let deltas = touched
            .into_iter()
            .map(|id| (id, self.store.locals[id as usize].clone()))
            .collect();
        self.store.rollback(mark);
        // The rollback restores the binders' entries as they were before the arm bound them, so
        // they are unbound again: a binder is out of scope outside its arm.
        for id in bound {
            self.store.locals[id as usize] = None;
        }
        let exited = std::mem::take(&mut self.exited);
        if let Some(frame) = self.frames.last_mut() {
            frame.arms.push(ArmOutcome {
                deltas,
                result,
                exited,
            });
        }
    }

    /// The locals the arms of a match bind, sorted. Each arm node lists its binders in the body's
    /// extra payload, and a match's children are its scrutinee and its arms.
    pub(super) fn arm_binders(&self, node: usize) -> Vec<u32> {
        let body = self.body;
        let start = node + 1 - body.size[node] as usize;
        let mut out = Vec::new();
        let mut end = node;
        while end > start {
            let child = end - 1;
            if body.kind[child] == Kind::Arm {
                out.extend_from_slice(body.list(body.payload[child]));
            }
            end = child + 1 - body.size[child] as usize;
        }
        out.sort_unstable();
        out
    }

    pub(super) fn match_end(&mut self, node: usize) {
        let Some(frame) = self.frames.pop() else {
            self.vals.push(Val::Error);
            return;
        };
        self.store.set_logging(!self.frames.is_empty());
        let live: Vec<&ArmOutcome> = frame.arms.iter().filter(|a| !a.exited).collect();
        if live.is_empty() {
            self.exited = true;
        }
        let arms = live.len();
        let mut rows: Vec<(u32, Option<Entry>)> = live
            .iter()
            .flat_map(|a| a.deltas.iter().map(|(id, e)| (*id, e.clone())))
            .collect();
        rows.sort_unstable_by_key(|r| r.0);
        let arm_binders = self.arm_binders(node);
        let mut released = Vec::new();
        let mut start = 0;
        while start < rows.len() {
            let id = rows[start].0;
            let end = start + rows[start..].iter().take_while(|r| r.0 == id).count();
            let mut entries: Vec<Option<Entry>> =
                rows[start..end].iter().map(|r| r.1.clone()).collect();
            if arm_binders.binary_search(&id).is_ok() {
                start = end;
                continue;
            }
            let pre = self.store.locals[id as usize].clone();
            if end - start < arms {
                entries.push(pre);
            }
            // Run V2 `BelowV` join_contexts over this local's arm entries.
            if let Some(ty) = self.local_ty[id as usize] {
                let cap = self.env.program.cap_of(ty);
                let mut acc = vec![self.store.to_ventry(entries[0].as_ref(), cap)];
                let span = self.body.origin[node];
                for e in &entries[1..] {
                    let next = vec![self.store.to_ventry(e.as_ref(), cap)];
                    match super::super::borrow::join_contexts(&acc, &next) {
                        Ok(outcome) => acc = outcome.ctx,
                        Err(super::super::borrow::V2Error::StrictBranchMismatch { .. }) => {
                            let name = self.shown_local(id);
                            self.error(diag::strict_branch_mismatch(&name, span));
                            break;
                        }
                        Err(_) => {}
                    }
                }
            }
            let gone = entries.iter().any(|e| matches!(e, Some(Entry::Dead(_))));
            let owned = entries.iter().any(|e| matches!(e, Some(Entry::Owned)));
            if gone && owned {
                released.push(id);
            }
            if let Some(merged) = merge_entries(entries) {
                self.store.set_local(id, merged);
            }
            start = end;
        }
        let results: Vec<Val> = live.iter().map(|a| a.result.clone()).collect();
        let mut result = if live.is_empty() {
            Val::Error
        } else {
            merge_vals(results)
        };
        if let Val::Ref { paths, span, .. } = &result {
            for &id in &released {
                if paths.iter().any(|rp| rp.path.root == id) {
                    let name = self.shown_local(id);
                    self.error(diag::borrow_conflict(&name, *span, RefMode::Mut));
                    result = Val::Error;
                    break;
                }
            }
        }
        for id in released {
            self.drops.push(MatchDrop {
                matched: node as u32,
                local: id,
            });
        }
        self.vals.push(result);
    }
}

/// The entry arms leave a local in. Agreeing entries stay; a dead one wins over a live one;
/// references of one mode keep the deduplicated union of their paths.
pub(super) fn merge_entries(entries: Vec<Option<Entry>>) -> Option<Entry> {
    let present: Vec<Entry> = entries.into_iter().flatten().collect();
    let first = present.first()?.clone();
    if present.iter().all(|e| *e == first) {
        return Some(first);
    }
    if let Some(dead) = present.iter().find(|e| matches!(e, Entry::Dead(Some(_)))) {
        return Some(dead.clone());
    }
    if present.iter().any(|e| matches!(e, Entry::Dead(_))) {
        return Some(Entry::Dead(None));
    }
    if present.iter().all(|e| matches!(e, Entry::Owned)) {
        return Some(Entry::Owned);
    }
    let refs: Vec<(RefMode, Rc<[RefPath]>, Span)> = present
        .iter()
        .filter_map(|e| match e {
            Entry::Ref { mode, paths, span } => Some((*mode, paths.clone(), *span)),
            _ => None,
        })
        .collect();
    if refs.len() == present.len() && refs.iter().all(|r| r.0 == refs[0].0) {
        let union: Vec<RefPath> = refs.iter().flat_map(|r| r.1.iter().cloned()).collect();
        return Some(Entry::Ref {
            mode: refs[0].0,
            paths: dedup_paths(union),
            span: refs[0].2,
        });
    }
    Some(Entry::Dead(None))
}

/// The value arms leave an expression with.
pub(super) fn merge_vals(values: Vec<Val>) -> Val {
    if values.iter().any(|v| matches!(v, Val::Error)) || values.is_empty() {
        return Val::Error;
    }
    let refs: Vec<(RefMode, Rc<[RefPath]>, Span)> = values
        .iter()
        .filter_map(|v| match v {
            Val::Ref {
                mode, paths, span, ..
            } => Some((*mode, paths.clone(), *span)),
            _ => None,
        })
        .collect();
    if refs.is_empty() {
        return Val::Value;
    }
    if refs.len() != values.len() || refs.iter().any(|r| r.0 != refs[0].0) {
        return Val::Error;
    }
    let union: Vec<RefPath> = refs.iter().flat_map(|r| r.1.iter().cloned()).collect();
    Val::Ref {
        mode: refs[0].0,
        paths: dedup_paths(union),
        span: refs[0].2,
        local: None,
    }
}
