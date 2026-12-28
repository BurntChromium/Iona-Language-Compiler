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
        let events_start = self.store.events.len();
        self.frames.push(MatchFrame {
            scrut,
            scrut_size,
            mark,
            events_start,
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
        let events_start = frame.events_start;
        // The result's origins that this arm did not kill are settled at the match's join; see
        // [`settle_result`]. Checked here, before the rollback, against this arm's kills alone.
        pend_result(&self.store, &mut result);
        let touched = self.store.touched_since(mark);
        let deltas = touched
            .into_iter()
            .map(|id| (id, self.store.locals[id as usize].clone()))
            .collect();
        let events = self.store.events.split_off(events_start);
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
                events,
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
        // Every (local, entry) an arm touched, grouped by local. A local's join then costs the
        // arms that touched it; an arm that did not touch it holds the entry from before the match.
        // An arm that exited contributes nothing: the state after the match is the state of the
        // arms that reach its end. When none does, the path after the match is dead too.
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
                // A binder of one of the arms is out of scope after the match: the join and the
                // release leave it alone.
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
                    match super::super::v2::join_contexts(&acc, &next) {
                        Ok(outcome) => acc = outcome.ctx,
                        Err(super::super::v2::V2Error::StrictBranchMismatch { .. }) => {
                            let name = self.shown_local(id);
                            self.error(diag::strict_branch_mismatch(&name, span));
                            break;
                        }
                        Err(_) => {}
                    }
                }
            }
            // A local that one arm moved or dropped and another left owned is dropped after the
            // join: that drop kills what refers into it, so a result that refers to it is dead.
            let gone = entries.iter().any(|e| matches!(e, Some(Entry::Dead(_))));
            let owned = entries.iter().any(|e| matches!(e, Some(Entry::Owned)));
            if gone && owned {
                released.push(id);
            }
            if let Some(merged) = merge_entries(entries, &self.store) {
                self.store.set_local(id, merged);
            }
            start = end;
        }
        self.store.events.truncate(frame.events_start);
        // Kill slots are maxima, so an event repeated on one target with one payload set adds
        // nothing once the latest of them is applied. Coalescing keeps a nest of matches from
        // copying every inner kill to every level above it.
        let mut latest: std::collections::HashMap<(u32, u8, usize), Event> =
            std::collections::HashMap::new();
        for event in live.iter().flat_map(|a| a.events.iter()) {
            let (key, time) = match event {
                Event::Consume {
                    node, time, kind, ..
                } => ((*node, 0u8, *kind as usize), *time),
                Event::Write {
                    node,
                    time,
                    payloads,
                    ..
                } => {
                    let tag = payloads
                        .as_ref()
                        .map_or(0, |p| Rc::as_ptr(p) as *const u8 as usize);
                    ((*node, 1u8, tag), *time)
                }
            };
            let keep = match latest.get(&key) {
                Some(old) => event_time(old) < time,
                None => true,
            };
            if keep {
                latest.insert(key, event.clone());
            }
        }
        let mut applied: Vec<Event> = latest.into_values().collect();
        applied.sort_by_key(event_time);
        for event in applied {
            self.store.apply(event);
        }
        // The arms' results are settled at the join, after the arms' kills have been replayed: a
        // kill of another arm, replayed here, does not reach a reference this arm made.
        let joined = self.store.tick();
        let results: Vec<Val> = live
            .iter()
            .map(|a| settle_result(a.result.clone(), joined))
            .collect();
        // One drop per released local, after the arms' kills: each is an event at the end of
        // the match, so it kills every reference into the local, including the arms' results.
        let time = self.store.tick();
        let span = self.body.origin[node];
        for id in released {
            let ty = self.local_ty[id as usize].expect("a bound local has a type");
            let root = self.store.root_node(id, ty);
            self.store.apply(Event::Consume {
                node: root,
                time,
                span,
                kind: CauseKind::Dropped,
            });
            self.drops.push(MatchDrop {
                matched: node as u32,
                local: id,
            });
        }
        let result = if live.is_empty() {
            Val::Error
        } else {
            merge_vals(results, &mut self.store)
        };
        self.vals.push(result);
    }
}

/// The creation time of a result origin that its arm did not kill, until the match joins. The arms
/// are checked one after another, so a later arm's kills are replayed at times after this arm's
/// own; the origin takes the join's time instead, which those kills do not reach.
const PENDING: u32 = u32::MAX;

/// Marks the origins of an arm's result that the arm's own kills leave live. A dead origin keeps
/// its creation time, so the replayed kill that killed it still applies.
fn pend_result(store: &Store, result: &mut Val) {
    if let Val::Ref { origins, .. } = result {
        let pended: Vec<Origin> = origins
            .iter()
            .map(|&o| {
                if store.dead(o).is_none() {
                    Origin { time: PENDING, ..o }
                } else {
                    o
                }
            })
            .collect();
        *origins = Rc::from(pended);
    }
}

/// Gives the pending origins of an arm's result the join's time.
fn settle_result(result: Val, joined: u32) -> Val {
    match result {
        Val::Ref {
            mode,
            origins,
            span,
            local,
        } => {
            let settled: Vec<Origin> = origins
                .iter()
                .map(|&o| {
                    if o.time == PENDING {
                        Origin { time: joined, ..o }
                    } else {
                        o
                    }
                })
                .collect();
            Val::Ref {
                mode,
                origins: Rc::from(settled),
                span,
                local,
            }
        }
        other => other,
    }
}

/// The entry two arms leave a local in. Agreeing entries stay; a dead one wins over a live
/// one; references of one mode keep the union of their origins.
pub(super) fn merge_entries(entries: Vec<Option<Entry>>, store: &Store) -> Option<Entry> {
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
    let refs: Vec<(RefMode, Rc<[Origin]>, Span)> = present
        .iter()
        .filter_map(|e| match e {
            Entry::Ref {
                mode,
                origins,
                span,
            } => Some((*mode, origins.clone(), *span)),
            _ => None,
        })
        .collect();
    if refs.len() == present.len() && refs.iter().all(|r| r.0 == refs[0].0) {
        let union: Vec<Origin> = refs.iter().flat_map(|r| r.1.iter().copied()).collect();
        let origins: Rc<[Origin]> = Rc::from(store.cap(union));
        return Some(Entry::Ref {
            mode: refs[0].0,
            origins,
            span: refs[0].2,
        });
    }
    Some(Entry::Dead(None))
}

/// The value two arms leave an expression with.
pub(super) fn merge_vals(values: Vec<Val>, store: &mut Store) -> Val {
    if values.iter().any(|v| matches!(v, Val::Error)) || values.is_empty() {
        return Val::Error;
    }
    let refs: Vec<(RefMode, Rc<[Origin]>, Span)> = values
        .iter()
        .filter_map(|v| match v {
            Val::Ref {
                mode,
                origins,
                span,
                ..
            } => Some((*mode, origins.clone(), *span)),
            _ => None,
        })
        .collect();
    if refs.is_empty() {
        return Val::Value;
    }
    if refs.len() != values.len() || refs.iter().any(|r| r.0 != refs[0].0) {
        return Val::Error;
    }
    let union: Vec<Origin> = refs.iter().flat_map(|r| r.1.iter().copied()).collect();
    Val::Ref {
        mode: refs[0].0,
        origins: Rc::from(store.cap(union)),
        span: refs[0].2,
        local: None,
    }
}

pub(super) fn event_time(event: &Event) -> u32 {
    match event {
        Event::Consume { time, .. } | Event::Write { time, .. } => *time,
    }
}
