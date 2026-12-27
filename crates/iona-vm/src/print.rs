//! Printing a returned value from the unit's type descriptors.
//!
//! The printer reads only the unit: its type table, and the result type of the entry point. A
//! value is printed from its word and the heap objects it names, which the printer frees, so a
//! printed result is not a leak. The walk keeps its own stack, so a deep structure cannot overflow
//! the Rust stack, and each value costs one table lookup, so the walk is linear in the value.

use iona_bc::unit::{CtorDesc, DescTy, TAG_OFFSET, TypeDesc, Unit, field_offset};

use crate::heap::Heap;

/// One step of the walk: a value still to print, or text to print as it is.
enum Item<'u> {
    Value(u64, DescTy),
    Name(&'u str),
    Text(&'static str),
}

/// Prints a value of type `ty` from the first of the words a run returned, and frees the heap
/// objects it reads. A heap object whose tag names no constructor of its type is a bug, and so
/// is a type the unit does not have.
pub fn render(
    unit: &Unit,
    heap: &mut Heap,
    words: &[u64],
    ty: DescTy,
    out: &mut String,
) -> Result<(), String> {
    let mut stack: Vec<Item<'_>> = Vec::new();
    stack.push(Item::Value(words.first().copied().unwrap_or(0), ty));
    while let Some(item) = stack.pop() {
        match item {
            Item::Text(text) => out.push_str(text),
            Item::Name(name) => out.push_str(name),
            Item::Value(word, ty) => match ty {
                DescTy::Int => out.push_str(&(word as i64).to_string()),
                DescTy::Ref => out.push_str("&?"),
                DescTy::Data(index) => {
                    let desc = type_at(unit, index)?;
                    if !is_heap(desc) {
                        // A tag type's value is its constructor's tag.
                        out.push_str(&ctor_of_tag(desc, word)?.name);
                        continue;
                    }
                    let Some(slot) = heap.resolve(word) else {
                        out.push_str("<dangling>");
                        continue;
                    };
                    let (_, ctor, field_words) = take_object(desc, heap, slot)?;
                    if field_words.is_empty() {
                        out.push_str(&ctor.name);
                        continue;
                    }
                    // Pushed last first, so that the name comes first and each field's space
                    // comes before its value.
                    stack.push(Item::Text(")"));
                    for (k, &field_word) in field_words.iter().enumerate().rev() {
                        stack.push(Item::Value(field_word, ctor.fields[k].ty));
                        stack.push(Item::Text(" "));
                    }
                    stack.push(Item::Name(&ctor.name));
                    stack.push(Item::Text("("));
                }
            },
        }
    }
    Ok(())
}

/// A returned value read structurally, rather than printed: the name of its constructor in its
/// type, and its fields, each of which is an `Int`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataValue {
    pub ctor: String,
    /// The constructor's tag: its position in the type, as the type declares its constructors.
    pub tag: u64,
    pub fields: Vec<i64>,
}

/// Reads a returned value of a data type from the first of the words a run returned, and frees the
/// heap objects it reads, as [`render`] does. The constructor is found from the tag, and every
/// field must be an `Int`: a result of any other shape is an error.
pub fn read_data(
    unit: &Unit,
    heap: &mut Heap,
    words: &[u64],
    ty: DescTy,
) -> Result<DataValue, String> {
    let DescTy::Data(index) = ty else {
        return Err("the result is not a data type".to_owned());
    };
    let desc = type_at(unit, index)?;
    let word = words.first().copied().unwrap_or(0);
    if !is_heap(desc) {
        let ctor = ctor_of_tag(desc, word)?;
        return Ok(DataValue {
            ctor: ctor.name.clone(),
            tag: word,
            fields: Vec::new(),
        });
    }
    let slot = heap
        .resolve(word)
        .ok_or_else(|| "the result is a dangling value".to_owned())?;
    let (tag, ctor, field_words) = take_object(desc, heap, slot)?;
    let mut fields = Vec::with_capacity(field_words.len());
    for (field, word) in ctor.fields.iter().zip(field_words) {
        if field.ty != DescTy::Int {
            return Err(format!("a field of `{}` is not an Int", ctor.name));
        }
        fields.push(word as i64);
    }
    Ok(DataValue {
        ctor: ctor.name.clone(),
        tag,
        fields,
    })
}

/// Reads a heap object of a data type, its constructor and its fields, and frees it. The
/// constructor comes from the object's tag, which is checked against the type.
fn take_object<'u>(
    desc: &'u TypeDesc,
    heap: &mut Heap,
    slot: usize,
) -> Result<(u64, &'u CtorDesc, Vec<u64>), String> {
    let (tag, ctor, field_words) = {
        let bytes = &heap.object(slot).bytes;
        let tag = read_word(bytes, TAG_OFFSET)?;
        let ctor = ctor_of_tag(desc, tag)?;
        let mut field_words = Vec::with_capacity(ctor.fields.len());
        for k in 0..ctor.fields.len() {
            field_words.push(read_word(bytes, field_offset(k))?);
        }
        (tag, ctor, field_words)
    };
    heap.free(slot);
    Ok((tag, ctor, field_words))
}

/// The type a `Data` index names.
fn type_at(unit: &Unit, index: u32) -> Result<&TypeDesc, String> {
    unit.types
        .get(index as usize)
        .ok_or_else(|| format!("a value has type {index}, which the unit does not have"))
}

/// Whether a data type is a heap type, whose values are pointers. Its constructors all have a
/// layout, or none does, so the first constructor decides it: the unit's verifier checks the rest.
fn is_heap(desc: &TypeDesc) -> bool {
    desc.constructors
        .first()
        .is_some_and(|ctor| ctor.layout.is_some())
}

/// The constructor a tag names: a tag is its constructor's position in the type.
fn ctor_of_tag(desc: &TypeDesc, tag: u64) -> Result<&CtorDesc, String> {
    usize::try_from(tag)
        .ok()
        .and_then(|index| desc.constructors.get(index))
        .ok_or_else(|| {
            format!(
                "a value has tag {tag}, which its type `{}` does not have",
                desc.name
            )
        })
}

/// The little-endian word at byte `at` of an object.
fn read_word(bytes: &[u8], at: u32) -> Result<u64, String> {
    let at = at as usize;
    let word = bytes
        .get(at..at + 8)
        .ok_or_else(|| "an object is too small for its type".to_owned())?;
    let mut out = [0u8; 8];
    out.copy_from_slice(word);
    Ok(u64::from_le_bytes(out))
}
