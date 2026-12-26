//! The heap: objects addressed by handles, with reference counts and checked access.
//!
//! **Choice (not in the design).** The design keeps objects in a slab with a free list and
//! reuses slots. A reused slot would make a stale pointer to a freed object read the new
//! object, and use-after-free could not be detected. So handles are never reused: each
//! allocation takes the next handle, and a table maps handles to the slab slot of a live object
//! (or to "freed"). The table costs four bytes per allocation ever made, and the slab slots are
//! reused as the design says. Exhausting the 32-bit handle space is a stop.

use iona_bc::unit::Layout;

use crate::pointer::FIRST_HEAP_HANDLE;

/// The table entry of a handle whose object is freed.
const FREED: u32 = u32::MAX;

/// Why an allocation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The live bytes would exceed the heap's limit.
    Bytes { limit: u64 },
    /// The handle space is exhausted.
    Handles,
}

/// A heap object.
pub struct Object {
    pub handle: u32,
    pub layout: u32,
    pub count: u32,
    pub bytes: Vec<u8>,
}

/// The heap of one run.
pub struct Heap {
    /// The slab slot of each handle, or `FREED`. The first two entries are never used.
    table: Vec<u32>,
    slab: Vec<Object>,
    free_slots: Vec<u32>,
    live_bytes: u64,
    limit: u64,
}

impl Heap {
    /// An empty heap whose live objects may total `limit` bytes.
    pub fn new(limit: u64) -> Heap {
        Heap {
            table: vec![FREED; FIRST_HEAP_HANDLE as usize],
            slab: Vec::new(),
            free_slots: Vec::new(),
            live_bytes: 0,
            limit,
        }
    }

    /// Allocates a zeroed object of `size` bytes with a count of one, and returns its handle.
    ///
    /// The bytes are allocated only after the limit is checked, so a layout cannot make the VM
    /// allocate more than the limit allows.
    pub fn alloc(&mut self, layout: u32, size: u32) -> Result<u32, Refused> {
        if self.live_bytes + u64::from(size) > self.limit {
            return Err(Refused::Bytes { limit: self.limit });
        }
        let handle = self.table.len();
        if handle > u32::MAX as usize - 1 {
            return Err(Refused::Handles);
        }
        let handle = handle as u32;
        let object = Object {
            handle,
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
        self.table.push(slot);
        self.live_bytes += u64::from(size);
        Ok(handle)
    }

    /// The slab slot of a live object, or `None` when the handle was freed or never given.
    pub fn slot_of(&self, handle: u32) -> Option<usize> {
        match self.table.get(handle as usize) {
            Some(&slot) if slot != FREED => Some(slot as usize),
            _ => None,
        }
    }

    /// Whether a handle was given to an object that is now freed.
    pub fn was_freed(&self, handle: u32) -> bool {
        (handle as usize) < self.table.len()
            && self.table[handle as usize] == FREED
            && handle >= FIRST_HEAP_HANDLE
    }

    /// The object in a slab slot.
    pub fn object(&self, slot: usize) -> &Object {
        &self.slab[slot]
    }

    /// The object in a slab slot, mutably.
    pub fn object_mut(&mut self, slot: usize) -> &mut Object {
        &mut self.slab[slot]
    }

    /// Frees a live object's storage and marks its handle as freed.
    pub fn free(&mut self, slot: usize) {
        let object = &mut self.slab[slot];
        let handle = object.handle;
        let size = object.bytes.len() as u64;
        object.bytes = Vec::new();
        object.count = 0;
        self.table[handle as usize] = FREED;
        self.live_bytes -= size;
        self.free_slots.push(slot as u32);
    }

    /// The objects still live, in handle order, with their layouts' names.
    pub fn live(&self, layouts: &[Layout]) -> Vec<crate::report::Leak> {
        let mut leaks = Vec::new();
        for (handle, &slot) in self
            .table
            .iter()
            .enumerate()
            .skip(FIRST_HEAP_HANDLE as usize)
        {
            if slot == FREED {
                continue;
            }
            let object = &self.slab[slot as usize];
            let name = layouts
                .get(object.layout as usize)
                .map_or_else(String::new, |layout| layout.name.clone());
            leaks.push(crate::report::Leak {
                handle: handle as u32,
                layout: name,
                size: object.bytes.len() as u32,
                count: object.count,
            });
        }
        leaks
    }
}
