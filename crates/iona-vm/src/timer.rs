//! Monotonic timer queue supporting one-shot timer channels and `select` timeouts.
//!
//! Uses a `BinaryHeap<Reverse<TimerEntry>>` for O(log T) insert and O(log T) expiration draining.
//! [`TimerQueue::next_deadline`] lets idle workers sleep accurately via `Condvar::wait_timeout`
//! without busy-polling.

use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::sync::Mutex;
use std::time::Instant;

use crate::task::TaskId;

/// A scheduled one-shot timer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimerEntry {
    pub deadline: Instant,
    /// Monotonic token distinguishing entries with the same deadline (and supporting cancellation).
    pub token: u64,
    pub task: TaskId,
    /// Optional channel id resolved when the timer fires (for `timer : Duration -> Chan[?Unit.end]`).
    pub chan: Option<u32>,
    /// Optional `select` wait id associated with this timer branch.
    pub select_wait: Option<u32>,
}

impl Ord for TimerEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        self.deadline
            .cmp(&other.deadline)
            .then_with(|| self.token.cmp(&other.token))
    }
}

impl PartialOrd for TimerEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

struct TimerInner {
    next_token: u64,
    heap: BinaryHeap<Reverse<TimerEntry>>,
}

/// Thread-safe monotonic timer queue.
pub struct TimerQueue {
    inner: Mutex<TimerInner>,
}

impl Default for TimerQueue {
    fn default() -> TimerQueue {
        TimerQueue::new()
    }
}

impl TimerQueue {
    /// Creates an empty timer queue.
    pub fn new() -> TimerQueue {
        TimerQueue {
            inner: Mutex::new(TimerInner {
                next_token: 1,
                heap: BinaryHeap::new(),
            }),
        }
    }

    /// Schedules a timer expiring at `deadline` and returns its unique token.
    pub fn schedule(
        &self,
        deadline: Instant,
        task: TaskId,
        chan: Option<u32>,
        select_wait: Option<u32>,
    ) -> u64 {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let token = inner.next_token;
        inner.next_token = inner.next_token.wrapping_add(1);
        inner.heap.push(Reverse(TimerEntry {
            deadline,
            token,
            task,
            chan,
            select_wait,
        }));
        token
    }

    /// Returns the earliest pending deadline, if any.
    pub fn next_deadline(&self) -> Option<Instant> {
        let inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        inner.heap.peek().map(|Reverse(e)| e.deadline)
    }

    /// Returns whether no timers are currently scheduled.
    pub fn is_empty(&self) -> bool {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .heap
            .is_empty()
    }

    /// Moves all timers with `deadline <= now` into `out` in expiration order.
    pub fn drain_expired(&self, now: Instant, out: &mut Vec<TimerEntry>) {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        while let Some(Reverse(entry)) = inner.heap.peek() {
            if entry.deadline > now {
                break;
            }
            if let Some(Reverse(popped)) = inner.heap.pop() {
                out.push(popped);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;

    #[test]
    fn drains_in_deadline_order() {
        let q = TimerQueue::new();
        let base = Instant::now();
        let t_late = q.schedule(base + Duration::from_millis(50), TaskId(1), None, None);
        let t_early = q.schedule(base + Duration::from_millis(10), TaskId(2), None, None);
        let t_mid = q.schedule(base + Duration::from_millis(30), TaskId(3), None, None);

        assert_eq!(q.next_deadline(), Some(base + Duration::from_millis(10)));

        let mut expired = Vec::new();
        q.drain_expired(base + Duration::from_millis(35), &mut expired);
        let tokens: Vec<u64> = expired.iter().map(|e| e.token).collect();
        assert_eq!(tokens, vec![t_early, t_mid]);
        assert_eq!(q.next_deadline(), Some(base + Duration::from_millis(50)));

        expired.clear();
        q.drain_expired(base + Duration::from_millis(60), &mut expired);
        assert_eq!(expired.len(), 1);
        assert_eq!(expired[0].token, t_late);
        assert!(q.is_empty());
    }
}
