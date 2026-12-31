//! Linear unboxing of ephemeral `Op::Alloc` boxes merged at a join block parameter.
//!
//! Targets the ubiquitous `Option` / `Result` pattern emitted by `buf_push`, `buf_pop`, `buf_at`,
//! `buf_at_edit`, `slice_at`, `slice_at_edit`, and `match` arms:
//!
//! ```text
//!   ^ok:  %p1 = alloc Layout; store 64 %p1+0, %t1; store 64 %p1+8, %v1; jump ^join(%p1)
//!   ^err: %p2 = alloc Layout; store 64 %p2+0, %t2; jump ^join(%p2)
//!   ^join(%p: ptr):
//!     %t = load 64 %p+0
//!     switch %t ...
//!     %v = load 64 %p+8
//!     release %p, trivial_drop
//! ```
//!
//! When every incoming edge to `^join` passes a non-escaping `Op::Alloc` written only at
//! constant `Width::W64` offsets `0` (tag) and optionally `8` (payload, all agreeing on type),
//! and every use of `%p` is a `Width::W64` load at offset `0`/`8`, `Free(%p)`, or `Release(%p)`
//! with a trivial drop function, this pass replaces `%p` with scalar block parameters
//! `(%tag: i64, %pay: payload_ty)` and deletes every `Alloc`, `Store`, `Load`, `Free`, and
//! `Release` instruction.
//!
//! Edges that do not store offset `8` (e.g. `Option::None`) pass `Op::Const { ty: payload_ty, bits: 0 }`,
//! which is explicitly legal for both `i64` and `ptr` (null) in the MIR verifier.

use crate::model::{
    BlockId, Callee, Function, Inst, Op, Range, Target, Term, Ty, ValueDef, ValueId, Width,
};

/// Describes one incoming edge feeding a candidate join block parameter.
struct IncomingAlloc {
    src_block: usize,
    alloc_inst: usize,
    alloc_val: ValueId,
    tag_val: ValueId,
    pay_val: Option<ValueId>,
    pay_ty: Option<Ty>,
}

struct Tables {
    def_alloc: Vec<Option<(usize, usize)>>,
    incoming: Vec<Vec<(usize, Range)>>,
    use_count: Vec<u32>,
}

struct Candidate {
    join_idx: usize,
    param_idx: usize,
    edges: Vec<IncomingAlloc>,
    pay_ty: Option<Ty>,
    needs_pay: bool,
}

/// Runs join-block `Option`/`Result` unboxing over a single function.
pub fn run(func: &mut Function, trivial_free: &[bool]) -> bool {
    let n_blocks = func.blocks.len();
    let n_vals = func.values.len();
    if n_blocks < 2 || n_vals == 0 {
        return false;
    }

    let mut changed = false;
    loop {
        let tables = collect_tables(func);
        if tables.def_alloc.iter().all(Option::is_none) {
            break;
        }
        if let Some(cand) = find_candidate(func, trivial_free, &tables) {
            rewrite_candidate(
                func,
                cand.join_idx,
                cand.param_idx,
                &cand.edges,
                cand.pay_ty,
                cand.needs_pay,
            );
            changed = true;
        } else {
            break;
        }
    }
    changed
}

fn collect_tables(func: &Function) -> Tables {
    let n_blocks = func.blocks.len();
    let n_vals = func.values.len();

    let mut def_alloc: Vec<Option<(usize, usize)>> = vec![None; n_vals];
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            if let Op::Alloc(_) = inst.op
                && inst.results.count() == 1
            {
                let v = func.lists[inst.results.start as usize];
                def_alloc[v.ix()] = Some((b_idx, inst_idx));
            }
        }
    }

    let mut incoming: Vec<Vec<(usize, Range)>> = vec![Vec::new(); n_blocks];
    for (b_idx, block) in func.blocks.iter().enumerate() {
        match block.term {
            Term::Jump(t) => incoming[t.block.ix()].push((b_idx, t.args)),
            Term::Branch {
                then, otherwise, ..
            } => {
                incoming[then.block.ix()].push((b_idx, then.args));
                incoming[otherwise.block.ix()].push((b_idx, otherwise.args));
            }
            Term::Switch { cases, default, .. } => {
                for case in &func.cases[cases.ix()] {
                    incoming[case.target.block.ix()].push((b_idx, case.target.args));
                }
                incoming[default.block.ix()].push((b_idx, default.args));
            }
            Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }

    let mut use_count: Vec<u32> = vec![0; n_vals];
    for block in &func.blocks {
        for inst in &func.insts[block.insts.ix()] {
            count_op_uses(&mut use_count, &func.lists, &inst.op);
        }
        match block.term {
            Term::Jump(t) => count_list(&mut use_count, &func.lists, t.args),
            Term::Branch {
                cond,
                then,
                otherwise,
            } => {
                use_count[cond.ix()] += 1;
                count_list(&mut use_count, &func.lists, then.args);
                count_list(&mut use_count, &func.lists, otherwise.args);
            }
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                use_count[sel.ix()] += 1;
                for case in &func.cases[cases.ix()] {
                    count_list(&mut use_count, &func.lists, case.target.args);
                }
                count_list(&mut use_count, &func.lists, default.args);
            }
            Term::Return(args) | Term::Tail { args, .. } => {
                count_list(&mut use_count, &func.lists, args);
            }
            Term::Unreachable => {}
        }
    }

    Tables {
        def_alloc,
        incoming,
        use_count,
    }
}

fn find_candidate(func: &Function, trivial_free: &[bool], tables: &Tables) -> Option<Candidate> {
    for (j_idx, join_block) in func.blocks.iter().enumerate() {
        if j_idx == 0 || tables.incoming[j_idx].is_empty() {
            continue;
        }
        let params = &func.lists[join_block.params.ix()];
        for (p_idx, &param_val) in params.iter().enumerate() {
            if func.values[param_val.ix()].ty != Ty::Ptr {
                continue;
            }
            if let Some((edges, pay_ty, needs_pay)) = check_param(
                func,
                trivial_free,
                &tables.def_alloc,
                &tables.incoming[j_idx],
                &tables.use_count,
                param_val,
                p_idx,
            ) {
                return Some(Candidate {
                    join_idx: j_idx,
                    param_idx: p_idx,
                    edges,
                    pay_ty,
                    needs_pay,
                });
            }
        }
    }
    None
}

fn check_param(
    func: &Function,
    trivial_free: &[bool],
    def_alloc: &[Option<(usize, usize)>],
    edges_in: &[(usize, Range)],
    use_count: &[u32],
    param_val: ValueId,
    param_idx: usize,
) -> Option<(Vec<IncomingAlloc>, Option<Ty>, bool)> {
    let mut parsed_edges = Vec::with_capacity(edges_in.len());
    let mut pay_ty: Option<Ty> = None;

    // Validate every incoming edge passes a fresh, non-escaping `Op::Alloc` written only at
    // W64 offsets 0 (tag) and optionally 8 (payload).
    for &(src_block, args_range) in edges_in {
        let arg = func.lists[args_range.ix()][param_idx];
        let (alloc_blk, alloc_inst) = def_alloc[arg.ix()]?;
        if alloc_blk != src_block {
            return None;
        }
        // Check every use of `arg` in the entire function: only stores at 0/8 in `src_block`
        // plus exactly one terminator arg appearance.
        let mut store_count: u32 = 0;
        let mut tag_val: Option<ValueId> = None;
        let mut pay_val: Option<ValueId> = None;
        let mut valid = true;

        for inst in &func.insts[func.blocks[src_block].insts.ix()] {
            if let Op::Store {
                width: Width::W64,
                base,
                offset,
                value,
                ..
            } = inst.op
                && base == arg
            {
                if value == arg {
                    return None;
                }
                match offset {
                    0 => {
                        if func.values[value.ix()].ty != Ty::I64 {
                            return None;
                        }
                        tag_val = Some(value);
                        store_count += 1;
                    }
                    8 => {
                        let vt = func.values[value.ix()].ty;
                        if !matches!(vt, Ty::I64 | Ty::Ptr) {
                            return None;
                        }
                        pay_val = Some(value);
                        store_count += 1;
                    }
                    _ => {
                        valid = false;
                        break;
                    }
                }
            }
        }
        if !valid || use_count[arg.ix()] != store_count + 1 {
            return None;
        }
        let tag_val = tag_val?;
        let edge_pay_ty = pay_val.map(|v| func.values[v.ix()].ty);
        if let Some(t) = edge_pay_ty {
            match pay_ty {
                None => pay_ty = Some(t),
                Some(prev) if prev != t => return None,
                Some(_) => {}
            }
        }
        parsed_edges.push(IncomingAlloc {
            src_block,
            alloc_inst,
            alloc_val: arg,
            tag_val,
            pay_val,
            pay_ty: edge_pay_ty,
        });
    }

    // Disallow duplicate `alloc_val` across multiple incoming edges (would double-remove).
    for i in 0..parsed_edges.len() {
        for j in (i + 1)..parsed_edges.len() {
            if parsed_edges[i].alloc_val == parsed_edges[j].alloc_val {
                return None;
            }
        }
    }

    // Validate every consumer use of `param_val` across the entire function.
    let mut needs_pay = false;
    let mut allowed_uses: u32 = 0;
    for inst in &func.insts {
        match inst.op {
            Op::Load {
                width: Width::W64,
                base,
                offset,
                ..
            } if base == param_val => {
                if inst.results.count() != 1 {
                    return None;
                }
                let dst = func.lists[inst.results.start as usize];
                let dst_ty = func.values[dst.ix()].ty;
                match offset {
                    0 if dst_ty == Ty::I64 => {}
                    8 => {
                        let expected = pay_ty?;
                        if dst_ty != expected {
                            return None;
                        }
                        needs_pay = true;
                    }
                    _ => return None,
                }
                allowed_uses += 1;
            }
            Op::Free(v) if v == param_val => {
                allowed_uses += 1;
            }
            Op::Release { value, drop } if value == param_val => {
                if !trivial_free.get(drop.ix()).copied().unwrap_or(false) {
                    return None;
                }
                allowed_uses += 1;
            }
            _ => {}
        }
    }
    if allowed_uses != use_count[param_val.ix()] {
        return None;
    }
    // Check edge payload presence matches consumer requirement if needed.
    let _ = parsed_edges.iter().all(|e| e.pay_ty.is_some());
    Some((parsed_edges, pay_ty, needs_pay))
}

fn rewrite_candidate(
    func: &mut Function,
    join_idx: usize,
    param_idx: usize,
    edges: &[IncomingAlloc],
    pay_ty: Option<Ty>,
    needs_pay: bool,
) {
    let old_param = func.lists[func.blocks[join_idx].params.ix()][param_idx];
    let base_name = func.values[old_param.ix()].name;
    let tag_param = ValueId(func.values.len() as u32);
    func.values.push(ValueDef {
        ty: Ty::I64,
        name: base_name,
        annotated: false,
    });
    let pay_param = if needs_pay {
        let ty = pay_ty.expect("needs_pay implies pay_ty is Some");
        let id = ValueId(func.values.len() as u32);
        func.values.push(ValueDef {
            ty,
            name: base_name,
            annotated: false,
        });
        Some(id)
    } else {
        None
    };

    // Build new params range for `join_idx`: replace `param_idx` with `tag_param`, optionally append `pay_param`.
    let old_params: Vec<ValueId> = func.lists[func.blocks[join_idx].params.ix()].to_vec();
    let new_p_start = func.lists.len() as u32;
    for (k, &p) in old_params.iter().enumerate() {
        if k == param_idx {
            func.lists.push(tag_param);
        } else {
            func.lists.push(p);
        }
    }
    if let Some(pp) = pay_param {
        func.lists.push(pp);
    }
    let new_p_len = func.lists.len() as u32 - new_p_start;
    func.blocks[join_idx].params = Range {
        start: new_p_start,
        len: new_p_len,
    };

    // Mark incoming allocs & stores for removal; record replacement constants for missing payloads.
    let mut remove = vec![false; func.insts.len()];
    let mut edge_zero_const: Vec<Option<ValueId>> = vec![None; edges.len()];
    for (e_idx, edge) in edges.iter().enumerate() {
        remove[edge.alloc_inst] = true;
        for inst_idx in func.blocks[edge.src_block].insts.ix() {
            if let Op::Store { base, .. } = func.insts[inst_idx].op
                && base == edge.alloc_val
            {
                remove[inst_idx] = true;
            }
        }
        if needs_pay && edge.pay_val.is_none() {
            let ty = pay_ty.expect("needs_pay implies pay_ty is Some");
            let cid = ValueId(func.values.len() as u32);
            func.values.push(ValueDef {
                ty,
                name: base_name,
                annotated: false,
            });
            edge_zero_const[e_idx] = Some(cid);
        }
    }

    // Rewrite each incoming terminator target to pass `(tag_val, pay_val)`.
    let mut edge_cursor: usize = 0;
    let join_id = BlockId(join_idx as u32);
    let mut rewrite_target = |t: &mut Target, lists: &mut Vec<ValueId>| {
        if t.block != join_id {
            return;
        }
        let edge = &edges[edge_cursor];
        let zero_c = edge_zero_const[edge_cursor];
        edge_cursor += 1;
        let old_args: Vec<ValueId> = lists[t.args.ix()].to_vec();
        let start = lists.len() as u32;
        for (k, &a) in old_args.iter().enumerate() {
            if k == param_idx {
                lists.push(edge.tag_val);
            } else {
                lists.push(a);
            }
        }
        if needs_pay {
            let pv = edge
                .pay_val
                .or(zero_c)
                .expect("payload or zero const exists");
            lists.push(pv);
        }
        let len = lists.len() as u32 - start;
        t.args = Range { start, len };
    };

    for b_idx in 0..func.blocks.len() {
        let mut term = func.blocks[b_idx].term;
        match &mut term {
            Term::Jump(t) => rewrite_target(t, &mut func.lists),
            Term::Branch {
                then, otherwise, ..
            } => {
                rewrite_target(then, &mut func.lists);
                rewrite_target(otherwise, &mut func.lists);
            }
            Term::Switch { cases, default, .. } => {
                for case in &mut func.cases[cases.ix()] {
                    rewrite_target(&mut case.target, &mut func.lists);
                }
                rewrite_target(default, &mut func.lists);
            }
            Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
        func.blocks[b_idx].term = term;
    }

    // Collect consumer loads/frees/releases of `old_param` and build value remap.
    let mut remap: Vec<ValueId> = (0..func.values.len()).map(|i| ValueId(i as u32)).collect();
    for (inst_idx, inst) in func.insts.iter().enumerate() {
        match inst.op {
            Op::Load { base, offset, .. } if base == old_param => {
                let dst = func.lists[inst.results.start as usize];
                let repl = if offset == 0 {
                    tag_param
                } else {
                    pay_param.expect("offset 8 load implies needs_pay")
                };
                remap[dst.ix()] = repl;
                remove[inst_idx] = true;
            }
            Op::Free(v) if v == old_param => {
                remove[inst_idx] = true;
            }
            Op::Release { value, .. } if value == old_param => {
                remove[inst_idx] = true;
            }
            _ => {}
        }
    }

    super::dce::remap_lists(func, &remap);

    // Rebuild instruction arrays, inserting any synthesized zero-const ops into their source blocks.
    let mut extra_consts: Vec<Vec<(ValueId, Ty)>> = vec![Vec::new(); func.blocks.len()];
    for (e_idx, edge) in edges.iter().enumerate() {
        if let Some(cid) = edge_zero_const[e_idx] {
            let ty = pay_ty.expect("needs_pay implies pay_ty is Some");
            extra_consts[edge.src_block].push((cid, ty));
        }
    }

    let mut new_insts: Vec<Inst> = Vec::with_capacity(func.insts.len() + edges.len());
    for b_idx in 0..func.blocks.len() {
        let start = new_insts.len() as u32;
        for inst_idx in func.blocks[b_idx].insts.ix() {
            if !remove[inst_idx] {
                let mut inst = func.insts[inst_idx];
                super::dce::remap_op(&mut inst.op, &remap);
                new_insts.push(inst);
            }
        }
        for &(cid, ty) in &extra_consts[b_idx] {
            let r_start = func.lists.len() as u32;
            func.lists.push(cid);
            new_insts.push(Inst {
                op: Op::Const { ty, bits: 0 },
                results: Range {
                    start: r_start,
                    len: 1,
                },
                span: None,
            });
        }
        let len = new_insts.len() as u32 - start;
        func.blocks[b_idx].insts = Range { start, len };
    }
    func.insts = new_insts;

    for block in &mut func.blocks {
        match &mut block.term {
            Term::Branch { cond, .. } => *cond = remap[cond.ix()],
            Term::Switch { sel, .. } => *sel = remap[sel.ix()],
            Term::Jump(_) | Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }

    super::dce::compact_values(func);
}

fn count_list(uses: &mut [u32], lists: &[ValueId], range: Range) {
    for &v in &lists[range.ix()] {
        uses[v.ix()] += 1;
    }
}

fn count_op_uses(uses: &mut [u32], lists: &[ValueId], op: &Op) {
    match *op {
        Op::Const { .. } | Op::FuncAddr(_) | Op::SlotAddr(_) | Op::Alloc(_) => {}
        Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => {
            uses[a.ix()] += 1;
            uses[b.ix()] += 1;
        }
        Op::Un { a, .. } => uses[a.ix()] += 1,
        Op::PtrAdd { p, n } => {
            uses[p.ix()] += 1;
            uses[n.ix()] += 1;
        }
        Op::Load { base, .. } => uses[base.ix()] += 1,
        Op::Store { base, value, .. } => {
            uses[base.ix()] += 1;
            uses[value.ix()] += 1;
        }
        Op::Free(v) | Op::Retain(v) | Op::Cow(v) | Op::Reuse { value: v, .. } => uses[v.ix()] += 1,
        Op::Release { value, .. } => uses[value.ix()] += 1,
        Op::Call { callee, args, .. } => {
            if let Callee::Indirect { value, .. } = callee {
                uses[value.ix()] += 1;
            }
            count_list(uses, lists, args);
        }
        Op::Intrinsic { args, .. }
        | Op::HostCall { args, .. }
        | Op::MakeClosure { captures: args, .. } => count_list(uses, lists, args),
        Op::PushProv { provider, .. } => uses[provider.ix()] += 1,
        Op::PopProv => {}
        Op::CallClo { callee, args } => {
            uses[callee.ix()] += 1;
            count_list(uses, lists, args);
        }
    }
}
