//! Run-time values: integers, constructed values, references and holes.
//!
//! Cloning and dropping a value are iterative. A list of 100,000 cells is a chain 100,000
//! levels deep, and neither operation may recurse down it.

use iona_core::DefId;

/// One step of a path from a root local into a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// The field at this index of a record.
    Field(u32),
    /// The field at this index of a constructor's payload. Walking it fails if the value is
    /// now a different constructor, which is how a reference into a changed variant is caught.
    Payload { ctor: DefId, index: u32 },
}

// TODO: profile. A reference extended by a field copies its whole path. Recursion that passes a
// reference deeper at each level therefore costs time proportional to its depth at every step.
/// A place: a frame's local and a path into it. The frame is named by its index and by its
/// serial number, so a reference to a frame that has returned, and whose index was reused,
/// does not resolve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub frame: usize,
    pub serial: u64,
    pub local: u32,
    pub steps: Vec<Step>,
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
                    Value::Ref(place) => done.push(Value::Ref(place.clone())),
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
