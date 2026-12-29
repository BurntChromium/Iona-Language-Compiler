//! Batched remote-free queues for returning freed arena slot indices across workers.
//!
//! When a worker frees a slot whose origin arena belongs to another worker, it buffers the index
//! in a local [`RemoteFreeBatcher`] and flushes in batches (at [`BATCH_FLUSH_THRESHOLD`], on yield,
//! or when going idle) into the owning worker's [`RemoteFreeQueue`]. The owning worker drains its
//! queue into its local free list without locking per free.

use std::sync::Mutex;

/// Flush a target arena's pending remote-free batch once it reaches this many slot indices.
pub const BATCH_FLUSH_THRESHOLD: usize = 32;

/// Inbound queue of freed slot indices owned by one worker arena.
#[derive(Default)]
pub struct RemoteFreeQueue {
    incoming: Mutex<Vec<u32>>,
}

impl RemoteFreeQueue {
    /// Creates an empty remote-free queue.
    pub fn new() -> RemoteFreeQueue {
        RemoteFreeQueue {
            incoming: Mutex::new(Vec::new()),
        }
    }

    /// Appends a batch of freed slot indices belonging to this queue's arena.
    pub fn push_batch(&self, indices: &mut Vec<u32>) {
        if indices.is_empty() {
            return;
        }
        let mut guard = self.incoming.lock().unwrap_or_else(|e| e.into_inner());
        guard.append(indices);
    }

    /// Moves all pending freed slot indices into `out` in O(batch).
    pub fn drain_into(&self, out: &mut Vec<u32>) {
        let mut guard = self.incoming.lock().unwrap_or_else(|e| e.into_inner());
        if !guard.is_empty() {
            out.append(&mut guard);
        }
    }

    /// Returns whether any freed indices are currently queued.
    pub fn is_empty(&self) -> bool {
        self.incoming
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_empty()
    }
}

/// Sender-side batch buffer owned by a single worker.
pub struct RemoteFreeBatcher {
    /// Pending indices indexed by `target_worker_idx`.
    pending: Vec<Vec<u32>>,
}

impl RemoteFreeBatcher {
    /// Creates a batcher covering `worker_count` arenas.
    pub fn new(worker_count: usize) -> RemoteFreeBatcher {
        RemoteFreeBatcher {
            pending: (0..worker_count).map(|_| Vec::new()).collect(),
        }
    }

    /// Queues `slot_index` for `target_worker`, flushing if the batch reaches
    /// [`BATCH_FLUSH_THRESHOLD`].
    pub fn push(&mut self, target_worker: usize, slot_index: u32, queues: &[RemoteFreeQueue]) {
        if let Some(buf) = self.pending.get_mut(target_worker) {
            buf.push(slot_index);
            if buf.len() >= BATCH_FLUSH_THRESHOLD
                && let Some(queue) = queues.get(target_worker)
            {
                queue.push_batch(buf);
            }
        }
    }

    /// Flushes all non-empty pending batches into `queues`.
    pub fn flush_all(&mut self, queues: &[RemoteFreeQueue]) {
        for (worker, buf) in self.pending.iter_mut().enumerate() {
            if !buf.is_empty()
                && let Some(queue) = queues.get(worker)
            {
                queue.push_batch(buf);
            }
        }
    }

    /// Returns the number of buffered indices not yet flushed.
    pub fn pending_count(&self) -> usize {
        self.pending.iter().map(Vec::len).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batcher_flushes_at_threshold_and_on_flush_all() {
        let queues = vec![RemoteFreeQueue::new(), RemoteFreeQueue::new()];
        let mut batcher = RemoteFreeBatcher::new(2);

        for i in 0..(BATCH_FLUSH_THRESHOLD as u32 - 1) {
            batcher.push(1, i, &queues);
        }
        assert!(queues[1].is_empty());
        assert_eq!(batcher.pending_count(), BATCH_FLUSH_THRESHOLD - 1);

        // Next push triggers automatic batch flush.
        batcher.push(1, 999, &queues);
        assert_eq!(batcher.pending_count(), 0);
        let mut drained = Vec::new();
        queues[1].drain_into(&mut drained);
        assert_eq!(drained.len(), BATCH_FLUSH_THRESHOLD);
        assert_eq!(*drained.last().unwrap(), 999);

        batcher.push(0, 7, &queues);
        assert_eq!(batcher.pending_count(), 1);
        batcher.flush_all(&queues);
        assert_eq!(batcher.pending_count(), 0);
        drained.clear();
        queues[0].drain_into(&mut drained);
        assert_eq!(drained, vec![7]);
    }
}
