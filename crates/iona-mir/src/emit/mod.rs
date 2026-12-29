//! Emission: a verified module to an iona-bc unit.
//!
//! The stages run per function, in order: [`alloc::plan`] decides where every value lives,
//! [`code::select`] turns the instructions into items, and [`layout::place`] turns the items into
//! words with jump relaxation. The unit's tables, constants, intrinsics, entries and debug
//! entries are then assembled from the per-function results.

pub mod alloc;
pub mod code;
pub mod layout;

use iona_bc::unit::{self, CtorDesc, DebugEntry, Entry, FieldDesc, Intrinsic, JumpTable, Unit};

use crate::emit::code::{ConstPool, select};
use crate::model::Ty;
use crate::verify::Verified;

/// An error in emission. It is a compiler bug when it happens for a verified module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmitError {
    pub message: String,
}

impl std::fmt::Display for EmitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for EmitError {}

/// A 64-bit FNV-1a hash, used for the signatures of intrinsics.
fn fnv1a(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

fn ty_list(tys: &[Ty]) -> String {
    tys.iter().map(|t| t.name()).collect::<Vec<_>>().join(",")
}

/// Emits a verified module as a unit.
pub fn emit(verified: Verified) -> Result<Unit, EmitError> {
    let Verified { module, cfgs } = verified;
    let mut consts = ConstPool::default();
    let mut out = Unit {
        module: module.name.clone(),
        ..Unit::default()
    };
    let err = |message: String| EmitError { message };

    for layout in &module.layouts {
        out.layouts.push(unit::Layout {
            name: module.name(layout.name).to_owned(),
            size: layout.size,
            align: layout.align,
            pointers: layout.pointers.clone(),
        });
    }
    for table in &module.providers {
        out.providers.push(unit::ProviderTable {
            resource: table.resource,
            methods: table.methods.iter().map(|f| f.0).collect(),
        });
    }
    for res in &module.resources {
        out.resources.push(unit::ResourceDesc {
            name: res.name.clone(),
            ops: res.ops.clone(),
        });
    }
    for ty in &module.types {
        out.types.push(unit::TypeDesc {
            name: module.name(ty.name).to_owned(),
            constructors: ty
                .constructors
                .iter()
                .map(|ctor| CtorDesc {
                    name: module.name(ctor.name).to_owned(),
                    layout: ctor.layout.map(|layout| layout.0),
                    fields: ctor
                        .fields
                        .iter()
                        .map(|field| FieldDesc {
                            name: module.name(field.name).to_owned(),
                            ty: field.ty,
                        })
                        .collect(),
                })
                .collect(),
        });
    }
    for decl in &module.intrinsics {
        let signature = format!(
            "{}({})->({})",
            module.name(decl.name),
            ty_list(&decl.params),
            ty_list(&decl.results)
        );
        out.intrinsics.push(Intrinsic::new(
            module.name(decl.name).to_owned(),
            fnv1a(signature.as_bytes()),
        ));
    }

    for (f, func) in module.functions.iter().enumerate() {
        let cfg = &cfgs[f];
        let plan = alloc::plan(func, cfg);
        let table_base = out.tables.len();
        let code = select(&module, func, cfg, &plan, &mut consts, table_base);
        let placed = layout::place(&code.items, &code.label_at)
            .map_err(|e| err(format!("in `{}`: {}", module.name(func.name), e.0)))?;

        let word_of = |label: u32| placed.item_word[code.label_at[label as usize] as usize];
        for (targets, default) in &code.tables {
            out.tables.push(JumpTable {
                owner: f as u32,
                default: word_of(*default),
                targets: targets.iter().map(|&l| word_of(l)).collect(),
            });
        }

        for &(item, span) in &code.spans {
            let offset = placed.item_word[item as usize];
            let source = &module.spans[span.ix()];
            out.debug.push(DebugEntry {
                function: f as u32,
                offset,
                span: unit::Span {
                    file: module.name(source.file).to_owned(),
                    start: source.start,
                    end: source.end,
                },
            });
        }

        let mut slots: Vec<unit::Slot> = func
            .slots
            .iter()
            .map(|s| unit::Slot {
                name: module.name(s.name).to_owned(),
                size: s.size,
                align: s.align,
            })
            .collect();
        for _ in 0..plan.spills {
            slots.push(unit::Slot {
                name: "spill".to_owned(),
                size: 8,
                align: 8,
            });
        }
        out.functions.push(unit::Function {
            name: module.name(func.name).to_owned(),
            params: func.params().len() as u16,
            results: func.results.len() as u16,
            regs: plan.regs as u16,
            slots,
            code: placed.words,
        });
    }

    out.constants = consts.values;
    for entry in &module.entries {
        out.entries.push(Entry {
            name: module.name(entry.name).to_owned(),
            function: entry.function.0,
            atoms: Vec::new(),
            result: entry.result,
        });
    }
    // Spans sort by function and then offset, as the unit's debug table requires. A word
    // offset holds one instruction's span: the first span at an offset wins.
    out.debug.sort_by_key(|d| (d.function, d.offset));
    out.debug.dedup_by_key(|d| (d.function, d.offset));
    Ok(out)
}
