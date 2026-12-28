//! The heap: objects named by generation-tagged pointers, with reference counts and checked access.
//!
//! The handle table has one entry per index. An entry holds the slab slot of the object that
//! has the index (or `FREED`), and the index's generation. Allocation takes the index at the
//! front of a FIFO queue of freed indices, and only when that queue is empty does the table
//! grow. So the table is as large as the peak number of live objects, not the number of
//! allocations. Freeing bumps the entry's generation. A pointer made before the free carries the
//! old generation, so it is detected as stale, until the generation wraps after 256 frees of the
//! index.
//!
//! Objects larger than the offset field can name, and more live objects than the index field
//! can name, are refused: the run stops with the resource's limit.

use std::collections::VecDeque;

use iona_bc::unit::Layout;

use crate::pointer::{self, FIRST_HEAP_INDEX, OFFSET_MAX};
use crate::report::Leak;

/// The slab slot of a freed index.
const FREED: u32 = u32::MAX;

/// Why an allocation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The live bytes would exceed the heap's byte limit.
    Bytes { limit: u64 },
    /// The object is larger than the offset field can address.
    Size { limit: u64 },
    /// Every index is live, or the object limit is reached.
    Objects { limit: usize },
}

/// The outcome of looking up a pointer's index and generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lookup {
    /// A live object, by slab slot.
    Live(usize),
    /// The index names an object that is freed, or the generation is stale.
    Dead,
    /// The index is reserved, or was never given to an object.
    Unknown,
}

#[derive(Clone, Copy)]
struct Entry {
    slot: u32,
    generation: u8,
}

/// A heap object.
pub struct Object {
    pub index: u32,
    pub layout: u32,
    pub count: u32,
    pub bytes: Vec<u8>,
}

/// The counters of a heap over one run. They are kept as the heap works, a few integer operations
/// per allocation and per free, and the driver reports them only when asked (`iona run --stats`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapStats {
    /// The objects allocated over the run.
    pub allocations: u64,
    /// The bytes allocated over the run, summed over every allocation.
    pub allocated_bytes: u64,
    /// The most objects live at once.
    pub peak_objects: usize,
    /// The most bytes of live objects at once.
    pub peak_bytes: u64,
}

/// The heap of one run.
pub struct Heap {
    table: Vec<Entry>,
    /// Freed indices, reused first in, first out.
    free: VecDeque<u32>,
    slab: Vec<Object>,
    free_slots: Vec<u32>,
    live_bytes: u64,
    live_objects: usize,
    byte_limit: u64,
    object_limit: usize,
    stats: HeapStats,
}

impl Heap {
    /// An empty heap whose live objects may total `byte_limit` bytes, and number `object_limit`.
    pub fn new(byte_limit: u64, object_limit: usize) -> Heap {
        Heap {
            table: vec![
                Entry {
                    slot: FREED,
                    generation: 0,
                };
                FIRST_HEAP_INDEX as usize
            ],
            free: VecDeque::new(),
            slab: Vec::new(),
            free_slots: Vec::new(),
            live_bytes: 0,
            live_objects: 0,
            byte_limit,
            object_limit,
            stats: HeapStats::default(),
        }
    }

    /// Allocates a zeroed object of `size` bytes with a count of one. Returns a pointer to it.
    ///
    /// Every check is made before the bytes are allocated, so a layout cannot make the VM
    /// allocate more than the limits allow.
    pub fn alloc(&mut self, layout: u32, size: u32) -> Result<u64, Refused> {
        if u64::from(size) > OFFSET_MAX {
            return Err(Refused::Size { limit: OFFSET_MAX });
        }
        if self.live_bytes + u64::from(size) > self.byte_limit {
            return Err(Refused::Bytes {
                limit: self.byte_limit,
            });
        }
        let index = match self.free.pop_front() {
            Some(index) => index,
            None => {
                let objects = self.table.len() - FIRST_HEAP_INDEX as usize;
                if objects >= self.object_limit || self.table.len() > pointer::INDEX_MAX as usize {
                    return Err(Refused::Objects {
                        limit: self.object_limit,
                    });
                }
                self.table.push(Entry {
                    slot: FREED,
                    generation: 0,
                });
                (self.table.len() - 1) as u32
            }
        };
        let object = Object {
            index,
            layout,
            count: 1,
            bytes: vec![0; size as usize],
        };
        let slot = match self.free_slots.pop() {
            Some(slot) => {
                self.slab[slot as usize] = object;
                slot
            }
            None => {
                self.slab.push(object);
                (self.slab.len() - 1) as u32
            }
        };
        let entry = &mut self.table[index as usize];
        entry.slot = slot;
        let generation = entry.generation;
        self.live_bytes += u64::from(size);
        self.live_objects += 1;
        self.stats.allocations += 1;
        self.stats.allocated_bytes += u64::from(size);
        self.stats.peak_bytes = self.stats.peak_bytes.max(self.live_bytes);
        self.stats.peak_objects = self.stats.peak_objects.max(self.live_objects);
        Ok(pointer::make(index, generation, 0))
    }

    /// Resizes a live object's bytes to `size`, zeroing the new ones, and keeps the byte counters
    /// true to it. A size above the byte limit, in all live bytes, is refused and nothing changes.
    pub fn resize(&mut self, slot: usize, size: u32) -> Result<(), Refused> {
        let old = self.slab[slot].bytes.len() as u64;
        let new = u64::from(size);
        if new > old && self.live_bytes + (new - old) > self.byte_limit {
            return Err(Refused::Bytes {
                limit: self.byte_limit,
            });
        }
        self.slab[slot].bytes.resize(size as usize, 0);
        self.live_bytes = self.live_bytes - old + new;
        self.stats.allocated_bytes += new.saturating_sub(old);
        self.stats.peak_bytes = self.stats.peak_bytes.max(self.live_bytes);
        Ok(())
    }

    /// Looks up the object a pointer's index and generation name.
    pub fn lookup(&self, index: u32, generation: u8) -> Lookup {
        if index < FIRST_HEAP_INDEX {
            return Lookup::Unknown;
        }
        match self.table.get(index as usize) {
            None => Lookup::Unknown,
            Some(entry) if entry.slot != FREED && entry.generation == generation => {
                Lookup::Live(entry.slot as usize)
            }
            Some(_) => Lookup::Dead,
        }
    }

    /// The slab slot of the live object a pointer names, or `None` for a pointer that is not live.
    pub fn resolve(&self, pointer: u64) -> Option<usize> {
        match self.lookup(pointer::index(pointer), pointer::generation(pointer)) {
            Lookup::Live(slot) => Some(slot),
            Lookup::Dead | Lookup::Unknown => None,
        }
    }

    /// The object in a slab slot.
    pub fn object(&self, slot: usize) -> &Object {
        &self.slab[slot]
    }

    /// The object in a slab slot, mutably.
    pub fn object_mut(&mut self, slot: usize) -> &mut Object {
        &mut self.slab[slot]
    }

    /// Frees a live object's storage. Its index is freed and its generation bumped, so pointers
    /// made for the object become stale.
    pub fn free(&mut self, slot: usize) {
        let object = &mut self.slab[slot];
        let index = object.index;
        let size = object.bytes.len() as u64;
        object.bytes = Vec::new();
        object.count = 0;
        let entry = &mut self.table[index as usize];
        entry.slot = FREED;
        entry.generation = entry.generation.wrapping_add(1);
        self.free.push_back(index);
        self.live_bytes -= size;
        self.live_objects -= 1;
        self.free_slots.push(slot as u32);
    }

    /// The counters of the heap so far.
    pub fn stats(&self) -> HeapStats {
        self.stats
    }

    /// The objects still live, in index order, with their layouts' names.
    pub fn live(&self, layouts: &[Layout]) -> Vec<Leak> {
        let mut leaks = Vec::new();
        for (index, entry) in self
            .table
            .iter()
            .enumerate()
            .skip(FIRST_HEAP_INDEX as usize)
        {
            if entry.slot == FREED {
                continue;
            }
            let object = &self.slab[entry.slot as usize];
            let name = layouts
                .get(object.layout as usize)
                .map_or_else(String::new, |layout| layout.name.clone());
            leaks.push(Leak {
                index: index as u32,
                layout: name,
                size: object.bytes.len() as u32,
                count: object.count,
            });
        }
        leaks
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_layout(name: &str) -> Layout {
        Layout {
            name: name.to_owned(),
            size: 0,
            align: 1,
            pointers: Vec::new(),
        }
    }

    #[test]
    fn alloc_lookup_free_and_stale_generation() {
        let mut heap = Heap::new(1024, 16);
        let p1 = heap.alloc(0, 16).unwrap();
        let slot1 = heap.resolve(p1).expect("fresh pointer is live");
        assert_eq!(heap.object(slot1).bytes.len(), 16);
        assert!(heap.object(slot1).bytes.iter().all(|&b| b == 0));

        // Write a sentinel byte so we can verify reuse zeroes payload memory.
        heap.object_mut(slot1).bytes.fill(0xAB);
        heap.free(slot1);

        assert_eq!(heap.resolve(p1), None);
        assert_eq!(
            heap.lookup(pointer::index(p1), pointer::generation(p1)),
            Lookup::Dead
        );

        let p2 = heap.alloc(0, 16).unwrap();
        assert_eq!(pointer::index(p2), pointer::index(p1));
        assert_ne!(pointer::generation(p2), pointer::generation(p1));
        assert_eq!(heap.resolve(p1), None);

        let slot2 = heap.resolve(p2).expect("reused handle is live");
        assert!(
            heap.object(slot2).bytes.iter().all(|&b| b == 0),
            "reused allocation must be zeroed"
        );
        heap.free(slot2);
        assert!(heap.live(&[]).is_empty());
    }

    #[test]
    fn fifo_reuse_delays_generation_wrap() {
        let mut heap = Heap::new(4096, 16);
        let first = heap.alloc(0, 8).unwrap();
        let first_slot = heap.resolve(first).unwrap();
        heap.free(first_slot);

        // Allocate a second object to ensure FIFO rotates freed handles.
        let mut live = Vec::new();
        for _ in 0..4 {
            live.push(heap.alloc(0, 8).unwrap());
        }
        assert_eq!(pointer::index(live[0]), pointer::index(first));
        for p in live {
            let s = heap.resolve(p).unwrap();
            heap.free(s);
        }
        // Old handle stays dead while generation has not wrapped.
        assert_eq!(heap.resolve(first), None);
    }

    #[test]
    fn churn_across_sizes_keeps_memory_zeroed_and_stats_accurate() {
        let mut heap = Heap::new(1024 * 1024, 256);
        let sizes = [8u32, 16, 24, 32, 48, 64, 128, 256, 300, 1024];
        let mut expected_allocs = 0u64;
        let mut expected_bytes = 0u64;

        for round in 0..20u8 {
            let mut ptrs = Vec::new();
            for &sz in &sizes {
                let p = heap.alloc(0, sz).unwrap();
                let slot = heap.resolve(p).unwrap();
                assert!(
                    heap.object(slot).bytes.iter().all(|&b| b == 0),
                    "dirty bytes on round {round} size {sz}"
                );
                heap.object_mut(slot).bytes.fill(round.wrapping_add(1));
                ptrs.push(p);
                expected_allocs += 1;
                expected_bytes += u64::from(sz);
            }
            for p in ptrs {
                let slot = heap.resolve(p).unwrap();
                heap.free(slot);
            }
        }

        let stats = heap.stats();
        assert_eq!(stats.allocations, expected_allocs);
        assert_eq!(stats.allocated_bytes, expected_bytes);
        assert_eq!(stats.peak_objects, sizes.len());
        assert_eq!(
            stats.peak_bytes,
            sizes.iter().map(|&s| u64::from(s)).sum::<u64>()
        );
        assert!(heap.live(&[]).is_empty());
    }

    #[test]
    fn resize_tracks_bytes_and_enforces_limit() {
        let mut heap = Heap::new(64, 8);
        let p = heap.alloc(0, 16).unwrap();
        let slot = heap.resolve(p).unwrap();
        heap.object_mut(slot).bytes.fill(7);

        heap.resize(slot, 32).unwrap();
        assert_eq!(heap.object(slot).bytes.len(), 32);
        assert!(heap.object(slot).bytes[..16].iter().all(|&b| b == 7));
        assert!(heap.object(slot).bytes[16..].iter().all(|&b| b == 0));

        assert_eq!(heap.resize(slot, 128), Err(Refused::Bytes { limit: 64 }));
        assert_eq!(heap.object(slot).bytes.len(), 32);

        heap.resize(slot, 8).unwrap();
        assert_eq!(heap.object(slot).bytes.len(), 8);
        assert_eq!(heap.stats().peak_bytes, 32);

        heap.free(slot);
        assert!(heap.live(&[]).is_empty());
    }

    #[test]
    fn enforces_size_bytes_and_object_limits() {
        let mut heap = Heap::new(64, 2);
        assert_eq!(
            heap.alloc(0, (OFFSET_MAX + 1) as u32),
            Err(Refused::Size { limit: OFFSET_MAX })
        );
        let p1 = heap.alloc(0, 32).unwrap();
        let p2 = heap.alloc(0, 16).unwrap();
        assert_eq!(heap.alloc(0, 32), Err(Refused::Bytes { limit: 64 }));
        assert_eq!(heap.alloc(0, 1), Err(Refused::Objects { limit: 2 }));

        let layouts = [empty_layout("Pair")];
        let live = heap.live(&layouts);
        assert_eq!(live.len(), 2);
        assert_eq!(live[0].layout, "Pair");

        let s1 = heap.resolve(p1).unwrap();
        let s2 = heap.resolve(p2).unwrap();
        heap.free(s1);
        heap.free(s2);
        assert!(heap.live(&layouts).is_empty());
    }
}
