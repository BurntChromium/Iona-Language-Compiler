//! Placing items as words, with jump relaxation.
//!
//! A jump starts as one word. A jump whose offset does not fit its field becomes two words, an
//! `EXT` word and the jump, and stays two. Growing a jump moves every later item, so the pass
//! repeats until no jump grows. A jump only ever grows, so this ends after at most one pass per
//! jump, and each pass is linear in the number of items.

use iona_bc::Insn;
use iona_bc::insn::{encode_insn, words_needed};
use iona_bc::op::Op;

use crate::emit::code::Item;

/// The result of placing a function's items.
pub struct Placed {
    pub words: Vec<u32>,
    /// The word offset of each item, and of the end of the code at index `items.len()`.
    pub item_word: Vec<u32>,
}

/// The error of an item that cannot be encoded. Emission fails only on a compiler bug.
#[derive(Debug)]
pub struct PlaceError(pub String);

/// The number of bits of a short jump's offset, by opcode.
fn short_bits(op: Op) -> u32 {
    match op {
        Op::Jmp => 24,
        _ => 16,
    }
}

/// Places the items of one function. `label_at` maps each label to its item index.
pub fn place(items: &[Item], label_at: &[u32]) -> Result<Placed, PlaceError> {
    let n = items.len();
    // The size of every item that is not a jump is fixed.
    let mut fixed = vec![0u32; n];
    for (i, item) in items.iter().enumerate() {
        if let Item::Insn(insn) = item {
            fixed[i] = words_needed(insn).map_err(|e| PlaceError(format!("{e:?}")))? as u32;
        }
    }
    let mut wide = vec![false; n];
    let mut item_word = vec![0u32; n + 1];
    loop {
        let mut at = 0u32;
        for i in 0..n {
            item_word[i] = at;
            at += match items[i] {
                Item::Insn(_) => fixed[i],
                Item::Jump { .. } => {
                    if wide[i] {
                        2
                    } else {
                        1
                    }
                }
            };
        }
        item_word[n] = at;

        let mut grew = false;
        for i in 0..n {
            if let Item::Jump { op, label, .. } = items[i] {
                if wide[i] {
                    continue;
                }
                let target_item = *label_at
                    .get(label as usize)
                    .ok_or_else(|| PlaceError(format!("label {label} is not placed")))?;
                if target_item == u32::MAX {
                    return Err(PlaceError(format!("label {label} is not placed")));
                }
                let next = item_word[i] + 1;
                let offset = i64::from(item_word[target_item as usize]) - i64::from(next);
                let bits = short_bits(op);
                let limit = 1i64 << (bits - 1);
                if offset < -limit || offset >= limit {
                    wide[i] = true;
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }

    let mut words = Vec::with_capacity(item_word[n] as usize);
    for i in 0..n {
        match items[i] {
            Item::Insn(insn) => {
                encode_insn(&insn, &mut words).map_err(|e| PlaceError(format!("{e:?}")))?;
            }
            Item::Jump { op, a, label } => {
                let target_item = label_at[label as usize];
                let target = item_word[target_item as usize];
                let size = if wide[i] { 2 } else { 1 };
                let next = item_word[i] + size;
                let offset = i64::from(target) - i64::from(next);
                if wide[i] {
                    push_wide_jump(op, a, offset, &mut words);
                } else {
                    encode_insn(&Insn::new(op, a, 0, offset), &mut words)
                        .map_err(|e| PlaceError(format!("{e:?}")))?;
                }
            }
        }
    }
    debug_assert_eq!(words.len() as u32, item_word[n]);
    Ok(Placed { words, item_word })
}

/// Writes a jump as an `EXT` word and its base word, whatever the offset. `encode_insn` only
/// widens an operand that does not fit, so the wide form is written here.
fn push_wide_jump(op: Op, a: u8, offset: i64, words: &mut Vec<u32>) {
    let width = if op == Op::Jmp { 24 } else { 16 };
    let raw = offset as u64 & ((1u64 << (width + 16)) - 1);
    let low = (raw & ((1u64 << width) - 1)) as u32;
    let high = (raw >> width) as u32;
    words.push(Op::Ext as u32 | high << 16);
    let base = if op == Op::Jmp {
        op as u32 | low << 8
    } else {
        op as u32 | u32::from(a) << 8 | low << 16
    };
    words.push(base);
}
