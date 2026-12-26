//! Run-time values: integers, constructed values, references and holes.
//!
//! Cloning and dropping a value are iterative. A list of 100,000 cells is a chain 100,000
//! levels deep, and neither operation may recurse down it.

use iona_core::DefId;

use crate::path::PathId;

/// A place: a frame's local and a path into it. The frame is named by its index and by its
/// serial number, so a reference to a frame that has returned, and whose index was reused,
/// does not resolve. The path is interned in the machine's [`Paths`], so a place is `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    pub frame: usize,
    pub serial: u64,
    pub local: u32,
    pub path: PathId,
}

/// A constructed value. Its fields are taken out before it is dropped, so dropping a chain of
/// them never recurses.
#[derive(Debug)]
pub struct Ctor {
    pub def: DefId,
    pub fields: Vec<Value>,
}

#[derive(Debug, Default)]
pub enum Value {
    Int(i64),
    Ctor(Box<Ctor>),
    /// A reference: the place it names.
    Ref(Place),
    /// What a moved-out location holds. Reading it is a fault.
    #[default]
    Hole,
}

impl Drop for Ctor {
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.fields);
        while let Some(value) = pending.pop() {
            if let Value::Ctor(mut inner) = value {
                pending.append(&mut inner.fields);
                // `inner` is dropped here with no fields, so its own drop is shallow.
            }
        }
    }
}

impl Clone for Value {
    /// Clones iteratively: the work stack holds the values still to visit, and a constructor
    /// is rebuilt once its fields are done.
    fn clone(&self) -> Value {
        enum Work<'v> {
            Visit(&'v Value),
            Build(DefId, usize),
        }
        let mut work = vec![Work::Visit(self)];
        let mut done: Vec<Value> = Vec::new();
        while let Some(item) = work.pop() {
            match item {
                Work::Visit(value) => match value {
                    Value::Int(n) => done.push(Value::Int(*n)),
                    Value::Hole => done.push(Value::Hole),
                    Value::Ref(place) => done.push(Value::Ref(*place)),
                    Value::Ctor(ctor) => {
                        work.push(Work::Build(ctor.def, ctor.fields.len()));
                        for field in ctor.fields.iter().rev() {
                            work.push(Work::Visit(field));
                        }
                    }
                },
                Work::Build(def, count) => {
                    let fields = done.split_off(done.len() - count);
                    done.push(Value::Ctor(Box::new(Ctor { def, fields })));
                }
            }
        }
        done.pop().expect("one value is cloned")
    }
}

impl Value {
    pub fn ctor(def: DefId, fields: Vec<Value>) -> Value {
        Value::Ctor(Box::new(Ctor { def, fields }))
    }
}
