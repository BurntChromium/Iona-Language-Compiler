//! Bounded binary linear channels and atomic multi-channel `select` waiter registration.
//!
//! Each channel stores a FIFO queue of [`ChanMsg`] values (default capacity 64, configured via
//! `Limits::chan_capacity`), closed flags for both ends, at most one parked sender and one parked
//! receiver, and an optional [`SelectWait`] registration so the first ready branch or timer wakes
//! the selecting task exactly once.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use crate::task::TaskId;

/// Encodes a channel identifier and endpoint side (`0` or `1`) into a single 64-bit word.
#[inline]
pub fn encode_chan(chan_id: u32, end: u8) -> u64 {
    (u64::from(chan_id) << 1) | u64::from(end & 1)
}

/// Decodes a channel endpoint word into `(chan_id, end)`.
#[inline]
pub fn decode_chan(word: u64) -> (u32, usize) {
    ((word >> 1) as u32, (word & 1) as usize)
}

/// A value transferred across a channel.
#[derive(Debug, PartialEq, Eq)]
pub enum TransferItem {
    /// An unboxed scalar word or an already-promoted `SHARED_ARENA` pointer.
    Word(u64),
    /// A uniquely owned heap object moved with zero byte copy (`Vec<u8>` move).
    Owned { layout: u32, bytes: Vec<u8> },
}

/// One message buffered in a channel.
#[derive(Debug, PartialEq, Eq)]
pub enum ChanMsg {
    /// A value sent by `!T.S`.
    Value(TransferItem),
    /// A label tag sent by `⊕E{...}`.
    Choice(u32),
}

/// Outcome of a non-blocking [`ChannelRegistry::try_send`].
#[derive(Debug, PartialEq, Eq)]
pub enum SendOutcome {
    /// Message enqueued; optionally returns a receiver or winning select task to wake.
    Sent { wake: Option<TaskId> },
    /// Queue is at capacity; caller should park on this channel and retry when woken.
    Full,
    /// Peer end is already closed.
    Closed,
}

/// Outcome of a non-blocking [`ChannelRegistry::try_recv`].
#[derive(Debug, PartialEq, Eq)]
pub enum RecvOutcome {
    /// Message received; optionally returns a parked sender to wake.
    Received { msg: ChanMsg, wake: Option<TaskId> },
    /// Queue is empty; caller should park on this channel and retry when woken.
    Empty,
    /// Queue is empty and peer end is closed.
    Closed,
}

/// Shared claim guard for a multi-channel/timer `select` wait.
///
/// The first channel or timer event to flip `claimed` from `false` to `true` wins and wakes the
/// waiting task; subsequent events from losing branches are silently ignored.
pub struct SelectWait {
    pub id: u32,
    pub task: TaskId,
    claimed: AtomicBool,
}

impl SelectWait {
    /// Creates a fresh unclaimed wait guard.
    pub fn new(id: u32, task: TaskId) -> SelectWait {
        SelectWait {
            id,
            task,
            claimed: AtomicBool::new(false),
        }
    }

    /// Attempts to claim this select wait. Returns `Some(task)` for exactly one caller.
    pub fn try_claim(&self) -> Option<TaskId> {
        (!self.claimed.swap(true, Ordering::AcqRel)).then_some(self.task)
    }

    /// Whether some branch has already claimed this wait.
    pub fn is_claimed(&self) -> bool {
        self.claimed.load(Ordering::Acquire)
    }
}

struct ChanState {
    capacity: usize,
    queue: VecDeque<ChanMsg>,
    closed: [bool; 2],
    sender_waiter: Option<TaskId>,
    receiver_waiter: Option<TaskId>,
    select_waiter: Option<Arc<SelectWait>>,
}

impl ChanState {
    fn new(capacity: usize) -> ChanState {
        ChanState {
            capacity: capacity.max(1),
            queue: VecDeque::new(),
            closed: [false, false],
            sender_waiter: None,
            receiver_waiter: None,
            select_waiter: None,
        }
    }

    fn take_recv_wake(&mut self) -> Option<TaskId> {
        if let Some(task) = self.receiver_waiter.take() {
            return Some(task);
        }
        if let Some(wait) = self.select_waiter.take() {
            return wait.try_claim();
        }
        None
    }
}

struct RegistryInner {
    default_capacity: usize,
    next_wait_id: u32,
    slots: Vec<Option<ChanState>>,
    free: VecDeque<u32>,
}

/// Thread-safe registry of live local channels for one VM invocation.
pub struct ChannelRegistry {
    inner: Mutex<RegistryInner>,
}

impl ChannelRegistry {
    /// Creates an empty registry using `default_capacity` for newly created channels.
    pub fn new(default_capacity: usize) -> ChannelRegistry {
        ChannelRegistry {
            inner: Mutex::new(RegistryInner {
                default_capacity: default_capacity.max(1),
                next_wait_id: 1,
                slots: Vec::new(),
                free: VecDeque::new(),
            }),
        }
    }

    /// Allocates a new channel with the registry's default capacity.
    pub fn create(&self) -> u32 {
        let cap = self
            .inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .default_capacity;
        self.create_with_capacity(cap)
    }

    /// Allocates a new channel with explicit bounded `capacity`.
    pub fn create_with_capacity(&self, capacity: usize) -> u32 {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(id) = inner.free.pop_front() {
            inner.slots[id as usize] = Some(ChanState::new(capacity));
            return id;
        }
        let id = inner.slots.len() as u32;
        inner.slots.push(Some(ChanState::new(capacity)));
        id
    }

    /// Attempts a non-blocking send of `msg` onto `chan_id`.
    ///
    /// If the queue is full and `park_task` is `Some(tid)`, registers `tid` as the sender waiter.
    pub fn try_send(&self, chan_id: u32, msg: ChanMsg, park_task: Option<TaskId>) -> SendOutcome {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let Some(Some(chan)) = inner.slots.get_mut(chan_id as usize) else {
            return SendOutcome::Closed;
        };
        if chan.closed[0] || chan.closed[1] {
            return SendOutcome::Closed;
        }
        if chan.queue.len() >= chan.capacity {
            if let Some(task) = park_task {
                chan.sender_waiter = Some(task);
            }
            return SendOutcome::Full;
        }
        chan.queue.push_back(msg);
        let wake = chan.take_recv_wake();
        SendOutcome::Sent { wake }
    }

    /// Attempts a non-blocking receive from `chan_id`.
    ///
    /// If the queue is empty and `park_task` is `Some(tid)`, registers `tid` as the receiver waiter.
    pub fn try_recv(&self, chan_id: u32, park_task: Option<TaskId>) -> RecvOutcome {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let Some(Some(chan)) = inner.slots.get_mut(chan_id as usize) else {
            return RecvOutcome::Closed;
        };
        if let Some(msg) = chan.queue.pop_front() {
            let wake = chan.sender_waiter.take();
            return RecvOutcome::Received { msg, wake };
        }
        if chan.closed[0] || chan.closed[1] {
            return RecvOutcome::Closed;
        }
        if let Some(task) = park_task {
            chan.receiver_waiter = Some(task);
        }
        RecvOutcome::Empty
    }

    /// Registers a multi-channel `select` wait across `chan_ids`.
    ///
    /// Returns `Ok(ready_idx)` immediately if any channel already has a buffered message (without
    /// parking), or `Err(wait)` after registering `wait` on every offered channel.
    pub fn prepare_select(&self, chan_ids: &[u32], task: TaskId) -> Result<usize, Arc<SelectWait>> {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        for (idx, &cid) in chan_ids.iter().enumerate() {
            if let Some(Some(chan)) = inner.slots.get(cid as usize)
                && (!chan.queue.is_empty() || chan.closed[0] || chan.closed[1])
            {
                return Ok(idx);
            }
        }
        let wait_id = inner.next_wait_id;
        inner.next_wait_id = inner.next_wait_id.wrapping_add(1);
        let wait = Arc::new(SelectWait::new(wait_id, task));
        for &cid in chan_ids {
            if let Some(Some(chan)) = inner.slots.get_mut(cid as usize) {
                chan.select_waiter = Some(Arc::clone(&wait));
            }
        }
        Err(wait)
    }

    /// Marks `end` (`0` or `1`) of `chan_id` closed, returning any waiters to wake.
    ///
    /// Once both ends are closed, the channel slot is reclaimed and the function returns any
    /// un-drained messages count via `leftover`.
    pub fn close_end(&self, chan_id: u32, end: usize) -> (Vec<TaskId>, usize) {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let mut wakes = Vec::new();
        let mut leftover = 0usize;
        let remove = if let Some(Some(chan)) = inner.slots.get_mut(chan_id as usize) {
            chan.closed[end.min(1)] = true;
            if let Some(t) = chan.sender_waiter.take() {
                wakes.push(t);
            }
            if let Some(t) = chan.receiver_waiter.take() {
                wakes.push(t);
            }
            if let Some(w) = chan.select_waiter.take()
                && let Some(t) = w.try_claim()
            {
                wakes.push(t);
            }
            if chan.closed[0] && chan.closed[1] {
                leftover = chan.queue.len();
                true
            } else {
                false
            }
        } else {
            false
        };
        if remove {
            inner.slots[chan_id as usize] = None;
            inner.free.push_back(chan_id);
        }
        (wakes, leftover)
    }

    /// Returns the number of live (not yet doubly-closed) channels.
    pub fn live_count(&self) -> usize {
        let inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        inner.slots.iter().filter(|s| s.is_some()).count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_backpressure_and_wakeup() {
        let reg = ChannelRegistry::new(2);
        let ch = reg.create();
        let sender = TaskId(1);
        let receiver = TaskId(2);

        assert_eq!(
            reg.try_send(ch, ChanMsg::Value(TransferItem::Word(10)), Some(sender)),
            SendOutcome::Sent { wake: None }
        );
        assert_eq!(
            reg.try_send(ch, ChanMsg::Value(TransferItem::Word(20)), Some(sender)),
            SendOutcome::Sent { wake: None }
        );
        assert_eq!(
            reg.try_send(ch, ChanMsg::Value(TransferItem::Word(30)), Some(sender)),
            SendOutcome::Full
        );

        assert_eq!(
            reg.try_recv(ch, Some(receiver)),
            RecvOutcome::Received {
                msg: ChanMsg::Value(TransferItem::Word(10)),
                wake: Some(sender),
            }
        );
        assert_eq!(
            reg.try_send(ch, ChanMsg::Value(TransferItem::Word(30)), Some(sender)),
            SendOutcome::Sent { wake: None }
        );
        assert_eq!(
            reg.try_recv(ch, None),
            RecvOutcome::Received {
                msg: ChanMsg::Value(TransferItem::Word(20)),
                wake: None,
            }
        );
        assert_eq!(
            reg.try_recv(ch, None),
            RecvOutcome::Received {
                msg: ChanMsg::Value(TransferItem::Word(30)),
                wake: None,
            }
        );
        assert_eq!(reg.try_recv(ch, Some(receiver)), RecvOutcome::Empty);
        assert_eq!(
            reg.try_send(ch, ChanMsg::Choice(7), None),
            SendOutcome::Sent {
                wake: Some(receiver)
            }
        );
        assert_eq!(
            reg.try_recv(ch, None),
            RecvOutcome::Received {
                msg: ChanMsg::Choice(7),
                wake: None,
            }
        );

        assert_eq!(reg.close_end(ch, 0).1, 0);
        assert_eq!(reg.close_end(ch, 1).1, 0);
        assert_eq!(reg.live_count(), 0);
    }

    #[test]
    fn select_wakes_exactly_once_across_multiple_channels() {
        let reg = ChannelRegistry::new(4);
        let c1 = reg.create();
        let c2 = reg.create();
        let selector = TaskId(9);

        let wait = reg.prepare_select(&[c1, c2], selector).unwrap_err();
        assert!(!wait.is_claimed());

        // First ready channel claims the select wait.
        assert_eq!(
            reg.try_send(c1, ChanMsg::Choice(1), None),
            SendOutcome::Sent {
                wake: Some(selector)
            }
        );
        assert!(wait.is_claimed());

        // Second channel must NOT double-wake the selector.
        assert_eq!(
            reg.try_send(c2, ChanMsg::Choice(2), None),
            SendOutcome::Sent { wake: None }
        );
        assert_eq!(reg.prepare_select(&[c1, c2], selector).ok(), Some(0));

        reg.close_end(c1, 0);
        reg.close_end(c1, 1);
        reg.close_end(c2, 0);
        reg.close_end(c2, 1);
        assert_eq!(reg.live_count(), 0);
    }
}
