//! Rewrites self-tail-calls into jumps to a loop header under a fresh entry block.
//!
//! MIR's verifier forbids jumping to the entry block (block 0). When a function contains at least
//! one direct tail call to itself, this pass:
//! 1. Moves the old entry block to index 1 (becoming the loop header).
//! 2. Inserts a fresh entry block at index 0 with freshly allocated parameters of the same types,
//!    immediately jumping to the loop header with those parameters.
//! 3. Rewrites every `Term::Tail { callee: Callee::Direct(self_id), args }` to
//!    `Term::Jump(Target { block: loop_header, args })`.

use crate::model::{
    Block, BlockId, Callee, FuncId, Function, Range, Sym, Target, Term, ValueDef, ValueId,
};

/// Rewrites self-tail-calls to loop jumps in O(blocks) time.
pub fn run(func_id: FuncId, func: &mut Function) -> bool {
    let has_self_tail = func.blocks.iter().any(|b| {
        matches!(
            b.term,
            Term::Tail {
                callee: Callee::Direct(target),
                ..
            } if target == func_id
        )
    });
    if !has_self_tail || func.blocks.is_empty() {
        return false;
    }

    // Create fresh parameters for the new entry block so the old entry block's params become the
    // loop header's params without renaming any uses.
    let old_params: Vec<ValueId> = func.params().to_vec();
    let new_param_start = func.lists.len() as u32;
    for &p in &old_params {
        let def = func.values[p.ix()];
        let new_id = ValueId(func.values.len() as u32);
        func.values.push(ValueDef {
            ty: def.ty,
            name: def.name,
            annotated: def.annotated,
        });
        func.lists.push(new_id);
    }
    let new_param_range = Range {
        start: new_param_start,
        len: old_params.len() as u32,
    };

    // The old entry block moves from index 0 to index 1; shift every existing BlockId target by +1.
    let loop_header = BlockId(1);
    for block in &mut func.blocks {
        match &mut block.term {
            Term::Jump(t) => t.block.0 += 1,
            Term::Branch {
                then, otherwise, ..
            } => {
                then.block.0 += 1;
                otherwise.block.0 += 1;
            }
            Term::Switch { cases, default, .. } => {
                for case in &mut func.cases[cases.ix()] {
                    case.target.block.0 += 1;
                }
                default.block.0 += 1;
            }
            Term::Tail { callee, args } if *callee == Callee::Direct(func_id) => {
                block.term = Term::Jump(Target {
                    block: loop_header,
                    args: *args,
                });
            }
            Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }

    let entry = Block {
        name: Sym(func.blocks[0].name.0),
        params: new_param_range,
        insts: Range::default(),
        term: Term::Jump(Target {
            block: loop_header,
            args: new_param_range,
        }),
        term_span: None,
    };
    func.blocks.insert(0, entry);
    true
}
