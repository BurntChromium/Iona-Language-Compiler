//! The heap: objects named by generation-tagged pointers, with reference counts and checked access.
//!
//! Each handle index maps directly to one slot holding the object (when live), its `live` flag,
//! and its generation. Allocation takes the index at the front of a FIFO queue of freed indices,
//! and only when that queue is empty does the slot vector grow. So the table is as large as the
//! peak number of live objects, not the number of allocations. Freeing bumps the slot's
//! generation. A pointer made before the free carries the old generation, so it is detected as
//! stale, until the generation wraps after 256 frees of the index.
//!
//! Freed payload buffers in common small/medium size classes are recycled in per-class free lists
//! (capped to avoid hoarding memory) so allocation/free churn avoids repeated system allocator
//! calls. Objects larger than the offset field can name, and more live objects than the index
//! field can name, are refused: the run stops with the resource's limit.

use std::collections::VecDeque;

use iona_bc::unit::Layout;

use crate::pointer::{self, FIRST_HEAP_INDEX, FIRST_WORKER_ARENA, OFFSET_MAX};
use crate::report::Leak;
use crate::shared::SharedStore;

/// Reserved layout id for heap-allocated cold-path `BigInt` values (`LSB = 0` pointer).
pub const BIGINT_LAYOUT: u32 = u32::MAX;

/// Reserved layout id for heap-allocated closures (`[func_id: u32, cap_count: u32, mask_words: u32, _pad: u32, mask..., caps...]`).
pub const CLOSURE_LAYOUT: u32 = u32::MAX - 1;

/// Element pointer classification for dynamically sized buffers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BufElemKind {
    /// Homogeneous raw scalars (e.g. `Byte`, `U64`, `Float`, optimizer-unboxed plain values).
    Scalar,
    /// Word elements that may contain heap pointers (e.g. `String`, `Option[T]`, tagged `Int`).
    Ptr,
}

/// Size classes for recycled payload buffers (bytes).
const BUCKET_SIZES: [usize; 7] = [16, 32, 64, 128, 256, 512, 1024];

/// Maximum number of recycled buffers retained per size class.
const BUCKET_CAP: usize = 256;

/// Returns the bucket index for an allocation of `size` bytes, or `None` if it is larger than the
/// largest recycled size class.
fn bucket_for_alloc(size: usize) -> Option<usize> {
    BUCKET_SIZES.iter().position(|&cap| size <= cap)
}

/// Returns the bucket index matching a freed buffer's exact capacity, if any.
fn bucket_for_cap(cap: usize) -> Option<usize> {
    BUCKET_SIZES.iter().position(|&size| cap == size)
}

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
    /// A live object, by slot index.
    Live(usize),
    /// The index names an object that is freed, or the generation is stale.
    Dead,
    /// The index is reserved, or was never given to an object.
    Unknown,
}

/// A heap object.
pub struct Object {
    pub layout: u32,
    pub count: u32,
    pub bytes: Vec<u8>,
}

struct Slot {
    live: bool,
    generation: u8,
    object: Object,
}

impl Slot {
    fn empty() -> Slot {
        Slot {
            live: false,
            generation: 0,
            object: Object {
                layout: 0,
                count: 0,
                bytes: Vec::new(),
            },
        }
    }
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

/// A per-worker arena (or the single heap of a single-threaded run).
pub struct Heap {
    arena_id: u8,
    /// Handle table and object storage merged into one vector, indexed directly by handle index.
    slots: Vec<Slot>,
    /// Freed indices, reused first in, first out.
    free: VecDeque<u32>,
    /// Recycled payload buffers, grouped by [`BUCKET_SIZES`].
    free_bufs: [Vec<Vec<u8>>; BUCKET_SIZES.len()],
    live_bytes: u64,
    live_objects: usize,
    byte_limit: u64,
    object_limit: usize,
    stats: HeapStats,
}

impl Heap {
    /// An empty heap in [`FIRST_WORKER_ARENA`] whose live objects may total `byte_limit` bytes,
    /// and number `object_limit`.
    pub fn new(byte_limit: u64, object_limit: usize) -> Heap {
        Heap::new_in(FIRST_WORKER_ARENA, byte_limit, object_limit)
    }

    /// An empty heap tagged with `arena_id` whose live objects may total `byte_limit` bytes,
    /// and number `object_limit`.
    pub fn new_in(arena_id: u8, byte_limit: u64, object_limit: usize) -> Heap {
        debug_assert!((FIRST_WORKER_ARENA..=pointer::MAX_WORKER_ARENA).contains(&arena_id));
        let mut slots = Vec::with_capacity(FIRST_HEAP_INDEX as usize);
        for _ in 0..FIRST_HEAP_INDEX {
            slots.push(Slot::empty());
        }
        Heap {
            arena_id,
            slots,
            free: VecDeque::new(),
            free_bufs: std::array::from_fn(|_| Vec::new()),
            live_bytes: 0,
            live_objects: 0,
            byte_limit,
            object_limit,
            stats: HeapStats::default(),
        }
    }

    /// The arena identifier stamped into every pointer allocated by this heap.
    #[inline]
    pub fn arena_id(&self) -> u8 {
        self.arena_id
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
                let objects = self.slots.len() - FIRST_HEAP_INDEX as usize;
                if objects >= self.object_limit || self.slots.len() > pointer::INDEX_MAX as usize {
                    return Err(Refused::Objects {
                        limit: self.object_limit,
                    });
                }
                self.slots.push(Slot::empty());
                (self.slots.len() - 1) as u32
            }
        };
        let len = size as usize;
        let bytes = match bucket_for_alloc(len) {
            Some(bucket) => match self.free_bufs[bucket].pop() {
                Some(mut buf) => {
                    buf.clear();
                    buf.resize(len, 0);
                    buf
                }
                None => {
                    let mut buf = Vec::with_capacity(BUCKET_SIZES[bucket]);
                    buf.resize(len, 0);
                    buf
                }
            },
            None => vec![0; len],
        };
        let slot = &mut self.slots[index as usize];
        slot.live = true;
        slot.object.layout = layout;
        slot.object.count = 1;
        slot.object.bytes = bytes;
        let generation = slot.generation;
        self.live_bytes += u64::from(size);
        self.live_objects += 1;
        self.stats.allocations += 1;
        self.stats.allocated_bytes += u64::from(size);
        self.stats.peak_bytes = self.stats.peak_bytes.max(self.live_bytes);
        self.stats.peak_objects = self.stats.peak_objects.max(self.live_objects);
        Ok(pointer::make_in(self.arena_id, index, generation, 0))
    }

    /// Resizes a live object's bytes to `size`, zeroing the new ones, and keeps the byte counters
    /// true to it. A size above the byte limit, in all live bytes, is refused and nothing changes.
    pub fn resize(&mut self, slot: usize, size: u32) -> Result<(), Refused> {
        let old = self.slots[slot].object.bytes.len() as u64;
        let new = u64::from(size);
        if new > old && self.live_bytes + (new - old) > self.byte_limit {
            return Err(Refused::Bytes {
                limit: self.byte_limit,
            });
        }
        self.slots[slot].object.bytes.resize(size as usize, 0);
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
        match self.slots.get(index as usize) {
            None => Lookup::Unknown,
            Some(slot) if slot.live && slot.generation == generation => {
                Lookup::Live(index as usize)
            }
            Some(_) => Lookup::Dead,
        }
    }

    /// The slot index of the live object a pointer names, or `None` for a pointer that is not live.
    pub fn resolve(&self, pointer: u64) -> Option<usize> {
        match self.lookup(pointer::index(pointer), pointer::generation(pointer)) {
            Lookup::Live(slot) => Some(slot),
            Lookup::Dead | Lookup::Unknown => None,
        }
    }

    /// The object in a slot.
    pub fn object(&self, slot: usize) -> &Object {
        &self.slots[slot].object
    }

    /// The object in a slot, mutably.
    pub fn object_mut(&mut self, slot: usize) -> &mut Object {
        &mut self.slots[slot].object
    }

    /// Frees a live object's storage. Its index is freed and its generation bumped, so pointers
    /// made for the object become stale. Small/medium payload buffers are returned to size-class
    /// free lists for reuse.
    pub fn free(&mut self, slot: usize) {
        let entry = &mut self.slots[slot];
        let bytes = std::mem::take(&mut entry.object.bytes);
        let size = bytes.len() as u64;
        entry.live = false;
        entry.object.count = 0;
        entry.generation = entry.generation.wrapping_add(1);
        if let Some(bucket) = bucket_for_cap(bytes.capacity())
            && self.free_bufs[bucket].len() < BUCKET_CAP
        {
            self.free_bufs[bucket].push(bytes);
        }
        self.free.push_back(slot as u32);
        self.live_bytes -= size;
        self.live_objects -= 1;
    }

    /// Whether the live object in `slot` is uniquely owned (`rc == 1`), allowing branchless
    /// in-place mutation (`mut_cow_zero_copy_when_uniq` in `formalization/Iona/V2/Soundness.lean`).
    pub fn is_unique(&self, slot: usize) -> bool {
        self.slots[slot].object.count == 1
    }

    /// Increments the reference count of the live object in `slot` (`incVal` in `V2/Heap.lean`).
    /// Returns `false` if the count would overflow.
    pub fn retain(&mut self, slot: usize) -> bool {
        debug_assert!(self.slots[slot].live);
        let obj = &mut self.slots[slot].object;
        match obj.count.checked_add(1) {
            Some(next) => {
                obj.count = next;
                true
            }
            None => false,
        }
    }

    /// Decrements the reference count of the live object in `slot` (`decVal` in `V2/Heap.lean`).
    /// Returns `None` if the count was already `0`, or `Some(true)` when it reaches `0`.
    pub fn release(&mut self, slot: usize) -> Option<bool> {
        debug_assert!(self.slots[slot].live);
        let obj = &mut self.slots[slot].object;
        if obj.count == 0 {
            return None;
        }
        obj.count -= 1;
        Some(obj.count == 0)
    }

    /// Perceus copy-on-write guard (`cowBuf` in `V2/Heap.lean`):
    /// - When `rc == 1`, returns a handle to `slot` directly with zero allocation and zero copying.
    /// - When `rc > 1`, decrements `slot`'s refcount and allocates a unique clone (`rc == 1`).
    pub fn cow_clone(&mut self, slot: usize) -> Result<u64, Refused> {
        let generation = self.slots[slot].generation;
        if self.slots[slot].object.count == 1 {
            return Ok(pointer::make_in(self.arena_id, slot as u32, generation, 0));
        }
        let layout = self.slots[slot].object.layout;
        let len = self.slots[slot].object.bytes.len() as u32;
        let ptr = self.alloc(layout, len)?;
        let new_slot = self.resolve(ptr).expect("freshly allocated slot is live");
        let copied = self.slots[slot].object.bytes.clone();
        self.slots[new_slot].object.bytes = copied;
        self.slots[slot].object.count -= 1;
        Ok(ptr)
    }

    /// Removes a uniquely owned (`rc == 1`) object's `Vec<u8>` payload in O(1) with zero byte
    /// copy, freeing its slot and bumping its generation so old handles become stale.
    pub fn take_unique_bytes(&mut self, slot: usize) -> Option<(u32, Vec<u8>)> {
        let entry = &mut self.slots[slot];
        if !entry.live || entry.object.count != 1 {
            return None;
        }
        let layout = entry.object.layout;
        let bytes = std::mem::take(&mut entry.object.bytes);
        let size = bytes.len() as u64;
        entry.live = false;
        entry.object.count = 0;
        entry.generation = entry.generation.wrapping_add(1);
        self.free.push_back(slot as u32);
        self.live_bytes -= size;
        self.live_objects -= 1;
        Some((layout, bytes))
    }

    /// Adopts an already-allocated `Vec<u8>` payload into this arena as a fresh `rc == 1` object
    /// with zero byte copy. Used when receiving uniquely transferred objects across channels.
    pub fn adopt_bytes(&mut self, layout: u32, bytes: Vec<u8>) -> Result<u64, Refused> {
        let len = bytes.len() as u64;
        if len > OFFSET_MAX {
            return Err(Refused::Size { limit: OFFSET_MAX });
        }
        if self.live_bytes + len > self.byte_limit {
            return Err(Refused::Bytes {
                limit: self.byte_limit,
            });
        }
        let index = match self.free.pop_front() {
            Some(index) => index,
            None => {
                let objects = self.slots.len() - FIRST_HEAP_INDEX as usize;
                if objects >= self.object_limit || self.slots.len() > pointer::INDEX_MAX as usize {
                    return Err(Refused::Objects {
                        limit: self.object_limit,
                    });
                }
                self.slots.push(Slot::empty());
                (self.slots.len() - 1) as u32
            }
        };
        let slot = &mut self.slots[index as usize];
        slot.live = true;
        slot.object.layout = layout;
        slot.object.count = 1;
        slot.object.bytes = bytes;
        let generation = slot.generation;
        self.live_bytes += len;
        self.live_objects += 1;
        self.stats.allocations += 1;
        self.stats.allocated_bytes += len;
        self.stats.peak_bytes = self.stats.peak_bytes.max(self.live_bytes);
        self.stats.peak_objects = self.stats.peak_objects.max(self.live_objects);
        Ok(pointer::make_in(self.arena_id, index, generation, 0))
    }

    /// Reclaims slots returned through this arena's [`RemoteFreeQueue`](crate::remote_free::RemoteFreeQueue).
    pub fn drain_remote_indices(&mut self, indices: &[u32]) {
        for &index in indices {
            if index >= FIRST_HEAP_INDEX
                && let Some(entry) = self.slots.get_mut(index as usize)
                && entry.live
            {
                let bytes = std::mem::take(&mut entry.object.bytes);
                let size = bytes.len() as u64;
                entry.live = false;
                entry.object.count = 0;
                entry.generation = entry.generation.wrapping_add(1);
                if let Some(bucket) = bucket_for_cap(bytes.capacity())
                    && self.free_bufs[bucket].len() < BUCKET_CAP
                {
                    self.free_bufs[bucket].push(bytes);
                }
                self.free.push_back(index);
                self.live_bytes -= size;
                self.live_objects -= 1;
            }
        }
    }

    /// Iteratively promotes `root` (and all reachable local objects in this arena) into `store`
    /// (`SHARED_ARENA`) by moving each `Vec<u8>` buffer with zero byte copy.
    ///
    /// Uses an explicit worklist so deeply nested graphs cannot overflow the Rust stack.
    /// Tagged `i63` integers (`LSB = 1`), null pointers, and already-shared pointers are left
    /// unchanged.
    pub fn promote_to_shared(
        &mut self,
        root: u64,
        layouts: &[Layout],
        store: &SharedStore,
    ) -> Result<u64, Refused> {
        let is_local_ptr = |w: u64| {
            (w & 1) == 0
                && !pointer::is_null(w)
                && !pointer::is_slot(w)
                && pointer::arena(w) == self.arena_id
                && pointer::index(w) >= FIRST_HEAP_INDEX
        };
        if !is_local_ptr(root) {
            return Ok(root);
        }

        let root_off = pointer::offset(root);
        let root_base = pointer::make_in(
            self.arena_id,
            pointer::index(root),
            pointer::generation(root),
            0,
        );

        // Phase 1: iterative DFS collecting every reachable local object into `extracted`.
        let mut extracted: Vec<(u64, u32, u32, Vec<u8>)> = Vec::new();
        let mut seen: std::collections::HashSet<u64> = std::collections::HashSet::new();
        let mut worklist: Vec<u64> = vec![root_base];
        while let Some(ptr) = worklist.pop() {
            if !seen.insert(ptr) {
                continue;
            }
            let Some(slot) = self.resolve(ptr) else {
                continue;
            };
            let layout_id = self.slots[slot].object.layout;
            let count = self.slots[slot].object.count.max(1);
            let bytes = std::mem::take(&mut self.slots[slot].object.bytes);
            let size = bytes.len() as u64;

            Self::push_child_local_ptrs(layout_id, &bytes, layouts, &is_local_ptr, &mut worklist);

            self.slots[slot].live = false;
            self.slots[slot].object.count = 0;
            self.slots[slot].generation = self.slots[slot].generation.wrapping_add(1);
            self.free.push_back(slot as u32);
            self.live_bytes -= size;
            self.live_objects -= 1;

            extracted.push((ptr, layout_id, count, bytes));
        }

        // Phase 2: pop in reverse DFS order so children are inserted into `SharedStore` before
        // their parents, rewriting child pointers from local handles to `SHARED_ARENA` handles.
        let mut map: std::collections::HashMap<u64, u64> =
            std::collections::HashMap::with_capacity(extracted.len());
        let mut inserted_root = root_base;
        while let Some((old_ptr, layout_id, count, mut bytes)) = extracted.pop() {
            Self::for_each_child_ptr_mut(layout_id, &mut bytes, layouts, &mut |word| {
                let base = pointer::make_in(
                    pointer::arena(*word),
                    pointer::index(*word),
                    pointer::generation(*word),
                    0,
                );
                if let Some(&new_base) = map.get(&base) {
                    let off = u64::from(pointer::offset(*word));
                    *word = pointer::with_offset(new_base, off).unwrap_or(new_base);
                }
            });
            let shared_ptr = store.insert(layout_id, bytes, count)?;
            map.insert(old_ptr, shared_ptr);
            if old_ptr == root_base {
                inserted_root = shared_ptr;
            }
        }
        Ok(pointer::with_offset(inserted_root, u64::from(root_off)).unwrap_or(inserted_root))
    }

    fn for_each_child_ptr_mut(
        layout_id: u32,
        bytes: &mut [u8],
        layouts: &[Layout],
        f: &mut impl FnMut(&mut u64),
    ) {
        if layout_id == BIGINT_LAYOUT {
            return;
        }
        if layout_id == CLOSURE_LAYOUT {
            if bytes.len() < 16 {
                return;
            }
            let cap_count = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
            let mask_words = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
            let mask_start = 16;
            let caps_start = mask_start + mask_words * 8;
            for i in 0..cap_count {
                let word_idx = i / 64;
                let bit = i % 64;
                let m_off = mask_start + word_idx * 8;
                if m_off + 8 > bytes.len() {
                    break;
                }
                let mask = u64::from_le_bytes(bytes[m_off..m_off + 8].try_into().unwrap());
                if (mask & (1u64 << bit)) == 0 {
                    continue;
                }
                let c_off = caps_start + i * 8;
                if c_off + 8 > bytes.len() {
                    break;
                }
                let mut word = u64::from_le_bytes(bytes[c_off..c_off + 8].try_into().unwrap());
                f(&mut word);
                bytes[c_off..c_off + 8].copy_from_slice(&word.to_le_bytes());
            }
            return;
        }
        if let Some(layout) = layouts.get(layout_id as usize) {
            for &off in &layout.pointers {
                let at = off as usize;
                if at + 8 > bytes.len() {
                    break;
                }
                let mut word = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
                f(&mut word);
                bytes[at..at + 8].copy_from_slice(&word.to_le_bytes());
            }
        }
    }

    fn push_child_local_ptrs(
        layout_id: u32,
        bytes: &[u8],
        layouts: &[Layout],
        is_local_ptr: &impl Fn(u64) -> bool,
        worklist: &mut Vec<u64>,
    ) {
        if layout_id == BIGINT_LAYOUT {
            return;
        }
        if layout_id == CLOSURE_LAYOUT {
            if bytes.len() < 16 {
                return;
            }
            let cap_count = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
            let mask_words = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
            let mask_start = 16;
            let caps_start = mask_start + mask_words * 8;
            for i in 0..cap_count {
                let word_idx = i / 64;
                let bit = i % 64;
                let m_off = mask_start + word_idx * 8;
                if m_off + 8 > bytes.len() {
                    break;
                }
                let mask = u64::from_le_bytes(bytes[m_off..m_off + 8].try_into().unwrap());
                if (mask & (1u64 << bit)) == 0 {
                    continue;
                }
                let c_off = caps_start + i * 8;
                if c_off + 8 > bytes.len() {
                    break;
                }
                let word = u64::from_le_bytes(bytes[c_off..c_off + 8].try_into().unwrap());
                if is_local_ptr(word) {
                    worklist.push(pointer::make_in(
                        pointer::arena(word),
                        pointer::index(word),
                        pointer::generation(word),
                        0,
                    ));
                }
            }
            return;
        }
        if let Some(layout) = layouts.get(layout_id as usize) {
            for &off in &layout.pointers {
                let at = off as usize;
                if at + 8 > bytes.len() {
                    break;
                }
                let word = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
                if is_local_ptr(word) {
                    worklist.push(pointer::make_in(
                        pointer::arena(word),
                        pointer::index(word),
                        pointer::generation(word),
                        0,
                    ));
                }
            }
        }
    }

    /// Allocates a closure on this arena under [`CLOSURE_LAYOUT`].
    ///
    /// Layout: `[func_id: u32, cap_count: u32, mask_words: u32, _pad: u32, mask..., caps...]`.
    pub fn alloc_closure(
        &mut self,
        func_id: u32,
        caps: &[u64],
        ptr_mask: &[u64],
    ) -> Result<u64, Refused> {
        let mask_words = caps.len().div_ceil(64);
        let size = 16 + mask_words * 8 + caps.len() * 8;
        let size_u32 = u32::try_from(size).map_err(|_| Refused::Size { limit: OFFSET_MAX })?;
        let ptr = self.alloc(CLOSURE_LAYOUT, size_u32)?;
        let slot = self
            .resolve(ptr)
            .expect("freshly allocated closure is live");
        let bytes = &mut self.slots[slot].object.bytes;
        bytes[0..4].copy_from_slice(&func_id.to_le_bytes());
        bytes[4..8].copy_from_slice(&(caps.len() as u32).to_le_bytes());
        bytes[8..12].copy_from_slice(&(mask_words as u32).to_le_bytes());
        for i in 0..mask_words {
            let word = ptr_mask.get(i).copied().unwrap_or(0);
            let off = 16 + i * 8;
            bytes[off..off + 8].copy_from_slice(&word.to_le_bytes());
        }
        let caps_start = 16 + mask_words * 8;
        for (i, &cap) in caps.iter().enumerate() {
            let off = caps_start + i * 8;
            bytes[off..off + 8].copy_from_slice(&cap.to_le_bytes());
        }
        Ok(ptr)
    }

    /// Reads `(func_id, cap_count, caps_byte_offset)` from a live [`CLOSURE_LAYOUT`] object.
    pub fn read_closure_header(&self, slot: usize) -> Option<(u32, usize, usize)> {
        let obj = &self.slots[slot].object;
        if obj.layout != CLOSURE_LAYOUT || obj.bytes.len() < 16 {
            return None;
        }
        let func_id = u32::from_le_bytes(obj.bytes[0..4].try_into().ok()?);
        let cap_count = u32::from_le_bytes(obj.bytes[4..8].try_into().ok()?) as usize;
        let mask_words = u32::from_le_bytes(obj.bytes[8..12].try_into().ok()?) as usize;
        let caps_start = 16 + mask_words * 8;
        if caps_start + cap_count * 8 > obj.bytes.len() {
            return None;
        }
        Some((func_id, cap_count, caps_start))
    }

    /// The counters of the heap so far.
    pub fn stats(&self) -> HeapStats {
        self.stats
    }

    /// Reserved layout id for heap-allocated cold-path `BigInt` values (`LSB = 0` pointer).
    pub const BIGINT_LAYOUT: u32 = BIGINT_LAYOUT;

    /// Reserved layout id for heap-allocated closures (`LSB = 0` pointer).
    pub const CLOSURE_LAYOUT: u32 = CLOSURE_LAYOUT;

    /// Allocates a `BigInt` object on the heap (`rc == 1`, `LSB = 0` pointer).
    pub fn alloc_bigint(&mut self, value: &iona_bc::bigint::BigInt) -> Result<u64, Refused> {
        let bytes = value.to_bytes();
        let len = u32::try_from(bytes.len()).map_err(|_| Refused::Bytes {
            limit: self.byte_limit,
        })?;
        let ptr = self.alloc(Self::BIGINT_LAYOUT, len)?;
        let slot = self.resolve(ptr).expect("freshly allocated BigInt is live");
        self.slots[slot].object.bytes = bytes;
        debug_assert_eq!(ptr & 1, 0);
        Ok(ptr)
    }

    /// Reads a `BigInt` from a heap pointer (`LSB = 0`). Returns `None` if stale or not a `BigInt`.
    pub fn read_bigint(&self, ptr: u64) -> Option<iona_bc::bigint::BigInt> {
        if (ptr & 1) == 1 {
            return None;
        }
        let slot = self.resolve(ptr)?;
        let obj = &self.slots[slot].object;
        if obj.layout != Self::BIGINT_LAYOUT {
            return None;
        }
        iona_bc::bigint::BigInt::from_bytes(&obj.bytes)
    }

    /// Decodes a tagged `Int` word (`LSB = 1` unboxed `i63`, `LSB = 0` heap `BigInt` pointer).
    pub fn decode_int(&self, word: u64) -> Option<iona_bc::bigint::BigInt> {
        if let Some(n) = iona_bc::eval::untag_i63(word) {
            Some(iona_bc::bigint::BigInt::from_i64(n))
        } else {
            self.read_bigint(word)
        }
    }

    /// Encodes a `BigInt` as a tagged `i63` when it fits, otherwise allocates it on the heap.
    pub fn encode_int(&mut self, value: &iona_bc::bigint::BigInt) -> Result<u64, Refused> {
        if let Some(n) = value.to_i63() {
            Ok(iona_bc::eval::tag_i63(n).expect("to_i63 fits in i63"))
        } else {
            self.alloc_bigint(value)
        }
    }

    /// Perceus retain for a tagged `Int` word: no-op for unboxed `i63` (`LSB = 1`), otherwise
    /// increments the refcount of the heap `BigInt`. Returns `false` on overflow or invalid ptr.
    #[inline]
    pub fn retain_int(&mut self, word: u64) -> bool {
        if iona_bc::eval::is_tagged_int(word) {
            return true;
        }
        let Some(slot) = self.resolve(word) else {
            return false;
        };
        if self.slots[slot].object.layout != Self::BIGINT_LAYOUT {
            return false;
        }
        self.retain(slot)
    }

    /// Perceus release for a tagged `Int` word: no-op for unboxed `i63` (`LSB = 1`), otherwise
    /// decrements the refcount of the heap `BigInt` and frees it when it reaches zero.
    /// Returns `Some(true)` if freed, `Some(false)` if still live or tagged, `None` if invalid.
    #[inline]
    pub fn release_int(&mut self, word: u64) -> Option<bool> {
        if iona_bc::eval::is_tagged_int(word) {
            return Some(false);
        }
        let slot = self.resolve(word)?;
        if self.slots[slot].object.layout != Self::BIGINT_LAYOUT {
            return None;
        }
        let zero = self.release(slot)?;
        if zero {
            self.free(slot);
        }
        Some(zero)
    }

    /// The objects still live, in index order, with their layouts' names.
    pub fn live(&self, layouts: &[Layout]) -> Vec<Leak> {
        let mut leaks = Vec::new();
        for (index, slot) in self
            .slots
            .iter()
            .enumerate()
            .skip(FIRST_HEAP_INDEX as usize)
        {
            if !slot.live {
                continue;
            }
            let object = &slot.object;
            let name = if object.layout == Self::BIGINT_LAYOUT {
                "BigInt".to_owned()
            } else if object.layout == Self::CLOSURE_LAYOUT {
                "Closure".to_owned()
            } else {
                layouts
                    .get(object.layout as usize)
                    .map_or_else(String::new, |layout| layout.name.clone())
            };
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

    #[test]
    fn cow_in_place_when_unique_and_clones_when_shared() {
        let mut heap = Heap::new(1024, 16);
        let p = heap.alloc(0, 8).unwrap();
        let slot = heap.resolve(p).unwrap();
        heap.object_mut(slot).bytes.copy_from_slice(b"abcdefgh");
        assert!(heap.is_unique(slot));
        let allocs_before = heap.stats().allocations;

        // Unique fast path: zero allocation, same handle.
        let p_same = heap.cow_clone(slot).unwrap();
        assert_eq!(p_same, p);
        assert_eq!(heap.stats().allocations, allocs_before);

        // Shared path: clones payload and leaves original untouched.
        assert!(heap.retain(slot));
        assert!(!heap.is_unique(slot));
        let p_copy = heap.cow_clone(slot).unwrap();
        assert_ne!(p_copy, p);
        let copy_slot = heap.resolve(p_copy).unwrap();
        assert!(heap.is_unique(slot));
        assert!(heap.is_unique(copy_slot));
        heap.object_mut(copy_slot).bytes[0] = b'Z';
        assert_eq!(&heap.object(slot).bytes, b"abcdefgh");
        assert_eq!(&heap.object(copy_slot).bytes, b"Zbcdefgh");
        assert_eq!(heap.release(copy_slot), Some(true));
        heap.free(copy_slot);
        assert_eq!(heap.release(slot), Some(true));
        heap.free(slot);
        assert_eq!(heap.stats().peak_objects, 2);
        assert_eq!(heap.live_objects, 0);
    }

    #[test]
    fn bigint_encode_decode_and_rc() {
        let mut heap = Heap::new(1024, 16);
        let small = iona_bc::bigint::BigInt::from_i64(42);
        let w_small = heap.encode_int(&small).unwrap();
        assert!(iona_bc::eval::is_tagged_int(w_small));
        assert_eq!(heap.live(&[]).len(), 0);
        assert_eq!(heap.decode_int(w_small), Some(small));

        let big = iona_bc::bigint::BigInt::from_i64(iona_bc::bigint::I63_MAX)
            .add(&iona_bc::bigint::BigInt::from_i64(1));
        let w_big = heap.encode_int(&big).unwrap();
        assert!(!iona_bc::eval::is_tagged_int(w_big));
        assert_eq!(heap.decode_int(w_big), Some(big));
        let live = heap.live(&[]);
        assert_eq!(live.len(), 1);
        assert_eq!(live[0].layout, "BigInt");

        assert!(heap.retain_int(w_small));
        assert_eq!(heap.release_int(w_small), Some(false));
        assert!(heap.retain_int(w_big));
        assert_eq!(heap.release_int(w_big), Some(false));
        assert_eq!(heap.release_int(w_big), Some(true));
        assert_eq!(heap.live(&[]).len(), 0);
        assert_eq!(heap.release_int(w_big), None);
    }

    #[test]
    fn take_unique_and_adopt_are_zero_copy() {
        let mut a1 = Heap::new_in(1, 4096, 16);
        let mut a2 = Heap::new_in(2, 4096, 16);
        let p1 = a1.alloc(3, 64).unwrap();
        assert_eq!(pointer::arena(p1), 1);
        let s1 = a1.resolve(p1).unwrap();
        a1.object_mut(s1).bytes.fill(0xCD);
        let raw_ptr = a1.object(s1).bytes.as_ptr();

        let (layout, bytes) = a1.take_unique_bytes(s1).unwrap();
        assert_eq!(layout, 3);
        assert_eq!(bytes.as_ptr(), raw_ptr);
        assert_eq!(a1.resolve(p1), None);
        assert!(a1.live(&[]).is_empty());

        let p2 = a2.adopt_bytes(layout, bytes).unwrap();
        assert_eq!(pointer::arena(p2), 2);
        let s2 = a2.resolve(p2).unwrap();
        assert_eq!(a2.object(s2).bytes.as_ptr(), raw_ptr);
        assert!(a2.object(s2).bytes.iter().all(|&b| b == 0xCD));
        a2.free(s2);
        assert!(a2.live(&[]).is_empty());
    }

    #[test]
    fn promote_deep_list_is_iterative_and_rewrites_children() {
        let node_layout = Layout {
            name: "Node".to_owned(),
            size: 16,
            align: 8,
            pointers: vec![8],
        };
        let layouts = [node_layout];
        let mut arena = Heap::new_in(1, 16 * 1024 * 1024, 20_000);
        let store = SharedStore::new(16 * 1024 * 1024, 20_000);

        let depth = 10_000u64;
        let mut tail = 0u64;
        for i in 0..depth {
            let p = arena.alloc(0, 16).unwrap();
            let s = arena.resolve(p).unwrap();
            let bytes = &mut arena.object_mut(s).bytes;
            bytes[0..8].copy_from_slice(&i.to_le_bytes());
            bytes[8..16].copy_from_slice(&tail.to_le_bytes());
            tail = p;
        }

        let shared_head = arena.promote_to_shared(tail, &layouts, &store).unwrap();
        assert!(pointer::is_shared(shared_head));
        assert!(arena.live(&layouts).is_empty());
        assert_eq!(store.live_objects(), depth as usize);

        // Walk promoted chain and release each node.
        let mut cur = shared_head;
        let mut visited = 0u64;
        while cur != 0 {
            assert!(pointer::is_shared(cur));
            let (_, bytes) = store
                .release(pointer::index(cur), pointer::generation(cur))
                .unwrap()
                .expect("unique refcount");
            let val = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            assert_eq!(val, depth - 1 - visited);
            cur = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            visited += 1;
        }
        assert_eq!(visited, depth);
        assert_eq!(store.live_objects(), 0);
    }

    #[test]
    fn closure_alloc_read_and_promote_respects_ptr_mask() {
        let mut arena = Heap::new_in(1, 4096, 16);
        let store = SharedStore::new(4096, 16);
        let captured_obj = arena.alloc(0, 8).unwrap();
        let fake_scalar_that_looks_like_ptr = captured_obj;

        // Only capture index 0 is marked as a pointer; index 1 is a raw scalar word.
        let clo = arena
            .alloc_closure(
                42,
                &[captured_obj, fake_scalar_that_looks_like_ptr],
                &[0b01],
            )
            .unwrap();
        let s = arena.resolve(clo).unwrap();
        assert_eq!(arena.read_closure_header(s), Some((42, 2, 24)));

        let shared_clo = arena.promote_to_shared(clo, &[], &store).unwrap();
        assert!(pointer::is_shared(shared_clo));
        let (_, bytes) = store
            .release(pointer::index(shared_clo), pointer::generation(shared_clo))
            .unwrap()
            .unwrap();
        let cap0 = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
        let cap1 = u64::from_le_bytes(bytes[32..40].try_into().unwrap());
        assert!(pointer::is_shared(cap0), "masked pointer capture promoted");
        assert_eq!(
            cap1, fake_scalar_that_looks_like_ptr,
            "unmasked scalar capture left untouched"
        );
        store
            .release(pointer::index(cap0), pointer::generation(cap0))
            .unwrap()
            .unwrap();
        assert!(arena.live(&[]).is_empty());
        assert!(store.live(&[]).is_empty());
    }
}
