//! Shared object store (`SHARED_ARENA`): promoted cross-task objects with atomic refcounts.
//!
//! Objects that are uniquely owned (`rc == 1`) when sent across a channel move their `Vec<u8>`
//! payload directly to the receiver's local arena without touching this store. Objects that are
//! shared (`rc > 1`) when crossing a task boundary are promoted here by moving their `Vec<u8>`
//! buffer in O(1) (zero byte copy) into an immutable [`SharedObject`] managed by an `AtomicU32`
//! reference count.
//!
//! All reads of a promoted [`SharedObject`] are lock-free once an `Arc<SharedObject>` is
//! obtained. Workers keep a small direct-mapped [`SharedCache`] to avoid even the brief
//! `RwLock::read` on repeated accesses to the same shared object.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, RwLock};

use iona_bc::unit::Layout;

use crate::heap::{BIGINT_LAYOUT, CLOSURE_LAYOUT, Refused};
use crate::pointer::{self, FIRST_HEAP_INDEX, OFFSET_MAX, SHARED_ARENA};
use crate::report::{Access, Leak};

/// An immutable heap object shared across tasks via atomic reference counting.
pub struct SharedObject {
    pub layout: u32,
    /// Payload bytes moved from the originating arena with zero copy. Immutable while shared.
    pub bytes: Vec<u8>,
    /// Atomic reference count: `Relaxed` on retain, `Release` + `Acquire` fence on release to 0.
    pub count: AtomicU32,
}

impl SharedObject {
    /// Reads the current reference count (relaxed observation; useful for stats/tests).
    #[inline]
    pub fn refcount(&self) -> u32 {
        self.count.load(Ordering::Relaxed)
    }
}

struct SharedSlot {
    generation: u8,
    object: Option<Arc<SharedObject>>,
}

struct SharedTable {
    slots: Vec<SharedSlot>,
    free: VecDeque<u32>,
}

/// Process-wide (per-VM-invocation) store for promoted objects in [`SHARED_ARENA`].
pub struct SharedStore {
    inner: RwLock<SharedTable>,
    byte_limit: u64,
    object_limit: usize,
    live_bytes: AtomicU64,
    live_objects: AtomicUsize,
}

impl SharedStore {
    /// Creates an empty shared store enforcing `byte_limit` and `object_limit`.
    pub fn new(byte_limit: u64, object_limit: usize) -> SharedStore {
        let mut slots = Vec::with_capacity(FIRST_HEAP_INDEX as usize);
        for _ in 0..FIRST_HEAP_INDEX {
            slots.push(SharedSlot {
                generation: 0,
                object: None,
            });
        }
        SharedStore {
            inner: RwLock::new(SharedTable {
                slots,
                free: VecDeque::new(),
            }),
            byte_limit,
            object_limit,
            live_bytes: AtomicU64::new(0),
            live_objects: AtomicUsize::new(0),
        }
    }

    /// Inserts `bytes` with `initial_count` references and returns a [`SHARED_ARENA`] pointer.
    ///
    /// Moving `bytes` into `SharedObject` is O(1) (three-word move, zero byte copy).
    pub fn insert(&self, layout: u32, bytes: Vec<u8>, initial_count: u32) -> Result<u64, Refused> {
        let len = bytes.len() as u64;
        if len > OFFSET_MAX {
            return Err(Refused::Size { limit: OFFSET_MAX });
        }
        if initial_count == 0 {
            return Ok(0);
        }
        let prev_bytes = self.live_bytes.fetch_add(len, Ordering::Relaxed);
        if prev_bytes.saturating_add(len) > self.byte_limit {
            self.live_bytes.fetch_sub(len, Ordering::Relaxed);
            return Err(Refused::Bytes {
                limit: self.byte_limit,
            });
        }
        let mut table = self.inner.write().unwrap_or_else(|e| e.into_inner());
        let index = match table.free.pop_front() {
            Some(index) => index,
            None => {
                let objects = table.slots.len() - FIRST_HEAP_INDEX as usize;
                if objects >= self.object_limit || table.slots.len() > pointer::INDEX_MAX as usize {
                    self.live_bytes.fetch_sub(len, Ordering::Relaxed);
                    return Err(Refused::Objects {
                        limit: self.object_limit,
                    });
                }
                table.slots.push(SharedSlot {
                    generation: 0,
                    object: None,
                });
                (table.slots.len() - 1) as u32
            }
        };
        let slot = &mut table.slots[index as usize];
        let generation = slot.generation;
        slot.object = Some(Arc::new(SharedObject {
            layout,
            bytes,
            count: AtomicU32::new(initial_count),
        }));
        self.live_objects.fetch_add(1, Ordering::Relaxed);
        Ok(pointer::make_in(SHARED_ARENA, index, generation, 0))
    }

    /// Looks up a live shared object by handle index and generation.
    pub fn get(&self, index: u32, generation: u8) -> Option<Arc<SharedObject>> {
        if index < FIRST_HEAP_INDEX {
            return None;
        }
        let table = self.inner.read().unwrap_or_else(|e| e.into_inner());
        let slot = table.slots.get(index as usize)?;
        if slot.generation != generation {
            return None;
        }
        slot.object.clone()
    }

    /// Increments the atomic reference count of a live shared object.
    ///
    /// Returns `Ok(false)` on `u32::MAX` overflow.
    pub fn retain(&self, index: u32, generation: u8) -> Result<bool, Access> {
        let obj = self.get(index, generation).ok_or(Access::UseAfterFree)?;
        let mut current = obj.count.load(Ordering::Relaxed);
        loop {
            if current == 0 {
                return Err(Access::Dropped);
            }
            let Some(next) = current.checked_add(1) else {
                return Ok(false);
            };
            match obj.count.compare_exchange_weak(
                current,
                next,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Ok(true),
                Err(actual) => current = actual,
            }
        }
    }

    /// Decrements the atomic reference count of a live shared object.
    ///
    /// Returns `Ok(Some((layout, bytes)))` to the thread that decrements the count to `0` so it
    /// can drop child pointers. Returns `Ok(None)` when other references still remain.
    pub fn release(&self, index: u32, generation: u8) -> Result<Option<(u32, Vec<u8>)>, Access> {
        let obj = self.get(index, generation).ok_or(Access::UseAfterFree)?;
        let mut current = obj.count.load(Ordering::Relaxed);
        loop {
            if current == 0 {
                return Err(Access::Dropped);
            }
            match obj.count.compare_exchange_weak(
                current,
                current - 1,
                Ordering::Release,
                Ordering::Relaxed,
            ) {
                Ok(_) => {
                    if current == 1 {
                        // Synchronize with all prior Release decrements before reclaiming payload.
                        fence(Ordering::Acquire);
                        drop(obj);
                        let removed = {
                            let mut table = self.inner.write().unwrap_or_else(|e| e.into_inner());
                            let slot = table
                                .slots
                                .get_mut(index as usize)
                                .ok_or(Access::UnknownHandle)?;
                            if slot.generation != generation {
                                return Err(Access::UseAfterFree);
                            }
                            let arc = slot.object.take().ok_or(Access::UseAfterFree)?;
                            slot.generation = slot.generation.wrapping_add(1);
                            table.free.push_back(index);
                            arc
                        };
                        let payload = match Arc::try_unwrap(removed) {
                            Ok(inner) => (inner.layout, inner.bytes),
                            // Another worker still holds a transient read `Arc` clone from `get()`;
                            // copy its bytes only on that rare race so the caller can drop children.
                            Err(shared) => (shared.layout, shared.bytes.clone()),
                        };
                        self.live_bytes
                            .fetch_sub(payload.1.len() as u64, Ordering::Relaxed);
                        self.live_objects.fetch_sub(1, Ordering::Relaxed);
                        return Ok(Some(payload));
                    }
                    return Ok(None);
                }
                Err(actual) => current = actual,
            }
        }
    }

    /// Reclaims a shared object whose refcount is currently `1`, moving its `Vec<u8>` back to a
    /// worker's local arena with zero byte copy. Returns `None` if shared (`rc > 1`) or stale.
    pub fn try_take_unique(&self, index: u32, generation: u8) -> Option<(u32, Vec<u8>)> {
        if index < FIRST_HEAP_INDEX {
            return None;
        }
        let removed = {
            let mut table = self.inner.write().unwrap_or_else(|e| e.into_inner());
            let slot = table.slots.get_mut(index as usize)?;
            if slot.generation != generation {
                return None;
            }
            let arc = slot.object.as_ref()?;
            if arc.count.load(Ordering::Acquire) != 1 {
                return None;
            }
            if Arc::strong_count(arc) != 1 {
                return None;
            }
            let arc = slot.object.take()?;
            slot.generation = slot.generation.wrapping_add(1);
            table.free.push_back(index);
            arc
        };
        let inner = Arc::try_unwrap(removed).ok()?;
        self.live_bytes
            .fetch_sub(inner.bytes.len() as u64, Ordering::Relaxed);
        self.live_objects.fetch_sub(1, Ordering::Relaxed);
        Some((inner.layout, inner.bytes))
    }

    /// Number of currently live objects in the shared store.
    pub fn live_objects(&self) -> usize {
        self.live_objects.load(Ordering::Relaxed)
    }

    /// Total payload bytes of currently live objects in the shared store.
    pub fn live_bytes(&self) -> u64 {
        self.live_bytes.load(Ordering::Relaxed)
    }

    /// Live shared objects formatted for the exit leak check.
    pub fn live(&self, layouts: &[Layout]) -> Vec<Leak> {
        let table = self.inner.read().unwrap_or_else(|e| e.into_inner());
        let mut leaks = Vec::new();
        for (index, slot) in table
            .slots
            .iter()
            .enumerate()
            .skip(FIRST_HEAP_INDEX as usize)
        {
            let Some(obj) = &slot.object else {
                continue;
            };
            let name = if obj.layout == BIGINT_LAYOUT {
                "BigInt".to_owned()
            } else if obj.layout == CLOSURE_LAYOUT {
                "Closure".to_owned()
            } else {
                layouts
                    .get(obj.layout as usize)
                    .map_or_else(String::new, |layout| layout.name.clone())
            };
            leaks.push(Leak {
                index: index as u32,
                layout: name,
                size: obj.bytes.len() as u32,
                count: obj.refcount(),
            });
        }
        leaks
    }
}

/// Number of entries in a worker's direct-mapped [`SharedCache`].
const CACHE_SIZE: usize = 64;

/// Per-worker direct-mapped read cache for [`SharedStore`] handles.
///
/// Entries are invalidated lazily on mismatch or explicitly via [`SharedCache::invalidate`] when
/// a worker frees/releases a shared object.
pub struct SharedCache {
    entries: Vec<Option<(u64, Arc<SharedObject>)>>,
}

impl Default for SharedCache {
    fn default() -> SharedCache {
        SharedCache::new()
    }
}

impl SharedCache {
    /// Creates an empty read cache.
    pub fn new() -> SharedCache {
        let mut entries = Vec::with_capacity(CACHE_SIZE);
        entries.resize_with(CACHE_SIZE, || None);
        SharedCache { entries }
    }

    #[inline]
    fn slot_for(key: u64) -> usize {
        // Mix index and generation bits into the cache index.
        let index = pointer::index(key) as usize;
        let generation = pointer::generation(key) as usize;
        (index ^ (generation.wrapping_mul(31))) & (CACHE_SIZE - 1)
    }

    /// Returns a cached or freshly fetched `Arc<SharedObject>` for `pointer` (`offset` ignored).
    pub fn get(&mut self, store: &SharedStore, pointer: u64) -> Option<Arc<SharedObject>> {
        let key = pointer::make_in(
            SHARED_ARENA,
            pointer::index(pointer),
            pointer::generation(pointer),
            0,
        );
        let slot = Self::slot_for(key);
        if let Some((cached_key, cached_obj)) = &self.entries[slot]
            && *cached_key == key
        {
            return Some(Arc::clone(cached_obj));
        }
        let obj = store.get(pointer::index(key), pointer::generation(key))?;
        self.entries[slot] = Some((key, Arc::clone(&obj)));
        Some(obj)
    }

    /// Drops any cached entry for `pointer`.
    pub fn invalidate(&mut self, pointer: u64) {
        let key = pointer::make_in(
            SHARED_ARENA,
            pointer::index(pointer),
            pointer::generation(pointer),
            0,
        );
        let slot = Self::slot_for(key);
        if let Some((cached_key, _)) = &self.entries[slot]
            && *cached_key == key
        {
            self.entries[slot] = None;
        }
    }

    /// Clears all cached references (call before exit leak checks so transient `Arc`s are dropped).
    pub fn clear(&mut self) {
        self.entries.fill(None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_copy_insert_and_unique_take() {
        let store = SharedStore::new(4096, 16);
        let payload = vec![0x42u8; 128];
        let raw_ptr = payload.as_ptr();
        let raw_cap = payload.capacity();

        let ptr = store.insert(7, payload, 1).unwrap();
        assert!(pointer::is_shared(ptr));
        assert_eq!(ptr & 1, 0);
        assert_eq!(store.live_objects(), 1);
        assert_eq!(store.live_bytes(), 128);

        let obj = store
            .get(pointer::index(ptr), pointer::generation(ptr))
            .unwrap();
        assert_eq!(
            obj.bytes.as_ptr(),
            raw_ptr,
            "insert must move Vec without copying"
        );
        drop(obj);

        let (layout, taken) = store
            .try_take_unique(pointer::index(ptr), pointer::generation(ptr))
            .expect("rc == 1 object can be taken back");
        assert_eq!(layout, 7);
        assert_eq!(taken.as_ptr(), raw_ptr, "try_take_unique must be zero-copy");
        assert_eq!(taken.capacity(), raw_cap);
        assert_eq!(store.live_objects(), 0);
        assert_eq!(store.live_bytes(), 0);
        assert!(store.live(&[]).is_empty());
    }

    #[test]
    fn concurrent_retain_and_release_reclaims_once() {
        let store = Arc::new(SharedStore::new(4096, 16));
        let ptr = store.insert(0, vec![1, 2, 3, 4], 1).unwrap();
        let idx = pointer::index(ptr);
        let generation = pointer::generation(ptr);

        let threads = 4usize;
        let ops = 200usize;
        for _ in 0..threads {
            assert_eq!(store.retain(idx, generation), Ok(true));
        }

        let mut reclaimed_total = 0usize;
        std::thread::scope(|s| {
            let handles: Vec<_> = (0..threads)
                .map(|_| {
                    let store = Arc::clone(&store);
                    s.spawn(move || {
                        let mut reclaimed = 0usize;
                        for _ in 0..ops {
                            assert_eq!(store.retain(idx, generation), Ok(true));
                            if store.release(idx, generation).unwrap().is_some() {
                                reclaimed += 1;
                            }
                        }
                        if store.release(idx, generation).unwrap().is_some() {
                            reclaimed += 1;
                        }
                        reclaimed
                    })
                })
                .collect();
            for h in handles {
                reclaimed_total += h.join().unwrap();
            }
        });
        assert_eq!(reclaimed_total, 0, "initial ref still held");
        assert!(store.try_take_unique(idx, generation).is_some());
        assert_eq!(store.live_objects(), 0);
        assert!(store.live(&[]).is_empty());
    }

    #[test]
    fn cache_hits_and_invalidates() {
        let store = SharedStore::new(1024, 8);
        let mut cache = SharedCache::new();
        let p = store.insert(0, b"hello".to_vec(), 1).unwrap();
        let a = cache.get(&store, p).unwrap();
        let b = cache.get(&store, p).unwrap();
        assert!(Arc::ptr_eq(&a, &b));
        drop(a);
        drop(b);
        cache.invalidate(p);
        assert_eq!(
            store
                .release(pointer::index(p), pointer::generation(p))
                .unwrap()
                .unwrap()
                .1,
            b"hello"
        );
        assert!(cache.get(&store, p).is_none());
    }
}
