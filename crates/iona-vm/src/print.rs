//! Printing a returned value from the unit's type descriptors.
//!
//! The printer reads only the unit: its type table, and the result type of the entry point. A
//! value is printed from its word and the heap objects it names. Heap objects are counted: a
//! reference that the printer owns is one count, and it is released as the object is read. An
//! object whose last count goes is freed, and its own references pass to the printer, so they are
//! released in turn. A reference that is only read (because the object it sits in is still alive)
//! is not released. Every object's owned reads equal its count, so no object outlives the print. The
//! walk keeps its own stack, so a deep structure cannot overflow the Rust stack, and each value costs
//! one table lookup, so the walk is linear in the printed output.

use iona_bc::unit::{CtorDesc, DescTy, TAG_OFFSET, TypeDesc, Unit, field_offset};

use crate::heap::Heap;
use crate::machine::BUFFER_HEADER_BYTES;

/// One step of the walk: a value still to print, with whether the printer owns its reference, or text
/// to print as it is.
enum Item<'u> {
    Value(u64, DescTy, bool),
    Name(&'u str),
    Text(&'static str),
}

/// Prints a value of type `ty` from the first of the words a run returned, releasing the references
/// it owns. A heap object whose tag names no constructor of its type is a bug, and so is a type the
/// unit does not have.
pub fn render(
    unit: &Unit,
    heap: &mut Heap,
    words: &[u64],
    ty: DescTy,
    out: &mut String,
) -> Result<(), String> {
    let first = words.first().copied().unwrap_or(0);
    if ty == DescTy::Str {
        // A string at the top is printed as its text, without quotes.
        out.push_str(&string_at(heap, first, true)?);
        return Ok(());
    }
    render_value(unit, heap, first, ty, true, out)
}

/// Prints one value, owning its reference when `owned` is set. The walk is a stack of values and
/// text, so nesting costs no Rust stack.
fn render_value(
    unit: &Unit,
    heap: &mut Heap,
    word: u64,
    ty: DescTy,
    owned: bool,
    out: &mut String,
) -> Result<(), String> {
    let mut stack: Vec<Item<'_>> = vec![Item::Value(word, ty, owned)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Text(text) => out.push_str(text),
            Item::Name(name) => out.push_str(name),
            Item::Value(word, ty, owned) => match ty {
                DescTy::Int => {
                    let value = heap
                        .decode_int(word)
                        .ok_or_else(|| "an Int value is invalid or dangling".to_owned())?;
                    out.push_str(&value.to_string());
                    if owned {
                        heap.release_int(word)
                            .ok_or_else(|| "an Int value is released more than once".to_owned())?;
                    }
                }
                DescTy::Byte => out.push_str(&(word as u8).to_string()),
                DescTy::U64 => out.push_str(&word.to_string()),
                DescTy::Ref => out.push_str("&?"),
                DescTy::Str => out.push_str(&format!("{:?}", string_at(heap, word, owned)?)),
                DescTy::Data(index) => {
                    let desc = type_at(unit, index)?;
                    if !is_heap(desc) {
                        // A tag type's value is its constructor's tag.
                        out.push_str(&ctor_of_tag(desc, word)?.name);
                        continue;
                    }
                    let slot = heap
                        .resolve(word)
                        .ok_or_else(|| "a value is dangling".to_owned())?;
                    let (_, ctor, field_words, children_owned) =
                        take_object(desc, heap, slot, owned)?;
                    if field_words.is_empty() {
                        out.push_str(&ctor.name);
                        continue;
                    }
                    // Pushed last first, so that the name comes first and each field's space
                    // comes before its value.
                    stack.push(Item::Text(")"));
                    for (k, &field_word) in field_words.iter().enumerate().rev() {
                        stack.push(Item::Value(field_word, ctor.fields[k].ty, children_owned));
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

/// A returned outcome read structurally: its constructor's tag, and each field printed as [`render`]
/// prints it. A field whose type the printer cannot print (a reference) is `None`. The outcome's
/// references are released as [`render`] releases them.
pub fn read_outcome(
    unit: &Unit,
    heap: &mut Heap,
    words: &[u64],
    ty: DescTy,
) -> Result<(u64, Vec<Option<String>>), String> {
    let DescTy::Data(index) = ty else {
        return Err("the result is not a data type".to_owned());
    };
    let desc = type_at(unit, index)?;
    let word = words.first().copied().unwrap_or(0);
    if !is_heap(desc) {
        ctor_of_tag(desc, word)?;
        return Ok((word, Vec::new()));
    }
    let slot = heap
        .resolve(word)
        .ok_or_else(|| "the result is a dangling value".to_owned())?;
    let (tag, ctor, field_words, children_owned) = take_object(desc, heap, slot, true)?;
    let mut fields = Vec::with_capacity(field_words.len());
    for (field, word) in ctor.fields.iter().zip(field_words) {
        if field.ty == DescTy::Ref {
            fields.push(None);
            continue;
        }
        let mut text = String::new();
        render_value(unit, heap, word, field.ty, children_owned, &mut text)?;
        fields.push(Some(text));
    }
    Ok((tag, fields))
}

/// The one rule of the printer's references. A reference the printer owns is one count of its
/// object: the count goes down, and the object is freed when it reaches zero. Returns whether the
/// object was freed, which passes the object's own references to the printer. A reference the
/// printer does not own leaves the count alone and passes nothing on.
fn release(heap: &mut Heap, slot: usize, owned: bool) -> Result<bool, String> {
    if !owned {
        return Ok(false);
    }
    let zero = heap
        .release(slot)
        .ok_or_else(|| "an object is released more times than it is counted".to_owned())?;
    if zero {
        heap.free(slot);
        return Ok(true);
    }
    Ok(false)
}

/// Reads a heap object of a data type, its constructor and its fields, then releases the reference
/// to it. The constructor comes from the object's tag, which is checked against the type. Returns
/// whether the object was freed, so that its fields' references are owned by the caller.
fn take_object<'u>(
    desc: &'u TypeDesc,
    heap: &mut Heap,
    slot: usize,
    owned: bool,
) -> Result<(u64, &'u CtorDesc, Vec<u64>, bool), String> {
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
    let freed = release(heap, slot, owned)?;
    Ok((tag, ctor, field_words, freed))
}

/// The text of a string value. A string is a record of one field, the bytes record, which holds the
/// frozen buffer's pointer, the start and the length. The buffer's elements are its bytes from the
/// header on. Each reference on the way is released as [`release`] releases it.
pub(crate) fn string_at(heap: &mut Heap, word: u64, owned: bool) -> Result<String, String> {
    let ([bytes_word], string_freed) = take_fields::<1>(heap, word, owned)?;
    let ([data, start, len], bytes_freed) = take_fields::<3>(heap, bytes_word, string_freed)?;
    let start_n = heap
        .decode_int(start)
        .and_then(|b| b.to_i63())
        .ok_or_else(|| "a string's start offset is not a valid index".to_owned())?
        as usize;
    let len_n =
        heap.decode_int(len)
            .and_then(|b| b.to_i63())
            .ok_or_else(|| "a string's length is not a valid index".to_owned())? as usize;
    if bytes_freed {
        let _ = heap.release_int(start);
        let _ = heap.release_int(len);
    }
    let slot = heap
        .resolve(data)
        .ok_or_else(|| "a string's buffer is dangling".to_owned())?;
    let from = BUFFER_HEADER_BYTES as usize + start_n;
    let text = heap
        .object(slot)
        .bytes
        .get(from..from + len_n)
        .ok_or_else(|| "a string is longer than its buffer".to_owned())?
        .to_vec();
    release(heap, slot, bytes_freed)?;
    Ok(String::from_utf8_lossy(&text).into_owned())
}

/// Reads the fields of a heap object, which holds `N` of them, then releases the reference to it.
/// Returns the fields and whether the object was freed.
fn take_fields<const N: usize>(
    heap: &mut Heap,
    pointer: u64,
    owned: bool,
) -> Result<([u64; N], bool), String> {
    let slot = heap
        .resolve(pointer)
        .ok_or_else(|| "a string's record is dangling".to_owned())?;
    let mut fields = [0u64; N];
    for (k, field) in fields.iter_mut().enumerate() {
        *field = read_word(&heap.object(slot).bytes, field_offset(k))?;
    }
    let freed = release(heap, slot, owned)?;
    Ok((fields, freed))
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
