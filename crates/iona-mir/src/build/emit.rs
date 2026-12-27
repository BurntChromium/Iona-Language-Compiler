//! A buffer for one MIR function under construction.
//!
//! The builder emits into blocks that are open at the same time: a match opens its arms and
//! its join before it fills the first arm. A block's instructions are kept apart until the
//! function is finished, and then they are laid out block by block, which the MIR model
//! requires. Value lists, switch cases and aliases are appended whole, so each is one run.

use crate::model::SpanId;
use crate::model::{
    Block, BlockId, Callee, Case, FuncId, Function, Inst, Op, Range, SlotDef, SlotId, Sym, Target,
    Term, Ty, ValueDef, ValueId,
};

/// A block being built: its parameters, its instructions and its terminator once known, with the
/// span of the statement that set the terminator.
#[derive(Default)]
struct Buf {
    params: Vec<ValueId>,
    insts: Vec<Inst>,
    term: Option<Term>,
    term_span: Option<SpanId>,
}

/// One MIR function under construction.
pub struct Emit {
    pub name: Sym,
    pub results: Vec<Ty>,
    /// Whether a result is a reference, as [`Function::borrows`] says.
    pub borrows: bool,
    values: Vec<ValueDef>,
    slots: Vec<SlotDef>,
    blocks: Vec<Buf>,
    lists: Vec<ValueId>,
    cases: Vec<Case>,
    aliases: Vec<Sym>,
    /// The source span of the statement being built. Every instruction and terminator emitted
    /// while it is set takes it.
    pub span: Option<SpanId>,
}

impl Emit {
    pub fn new(name: Sym, results: Vec<Ty>) -> Emit {
        Emit {
            name,
            results,
            borrows: false,
            values: Vec::new(),
            slots: Vec::new(),
            blocks: Vec::new(),
            lists: Vec::new(),
            cases: Vec::new(),
            aliases: Vec::new(),
            span: None,
        }
    }

    /// A new value of a type. Every value is annotated, so the verifier reads its type as written.
    pub fn value(&mut self, ty: Ty) -> ValueId {
        self.values.push(ValueDef {
            ty,
            name: Sym(0),
            annotated: true,
        });
        ValueId(self.values.len() as u32 - 1)
    }

    /// A new block with no parameters yet.
    pub fn block(&mut self) -> BlockId {
        self.blocks.push(Buf::default());
        BlockId(self.blocks.len() as u32 - 1)
    }

    /// Adds a parameter of a type to a block, and returns its value.
    pub fn param(&mut self, block: BlockId, ty: Ty) -> ValueId {
        let v = self.value(ty);
        self.blocks[block.0 as usize].params.push(v);
        v
    }

    /// A new stack slot of a size, eight-byte aligned.
    pub fn slot(&mut self, size: u32) -> SlotId {
        self.slots.push(SlotDef {
            name: Sym(0),
            size,
            align: 8,
        });
        SlotId(self.slots.len() as u32 - 1)
    }

    /// Appends an instruction to a block, with its results.
    pub fn inst(&mut self, block: BlockId, op: Op, results: &[ValueId]) {
        let start = self.lists.len() as u32;
        self.lists.extend_from_slice(results);
        let results = Range {
            start,
            len: results.len() as u32,
        };
        self.blocks[block.0 as usize].insts.push(Inst {
            op,
            results,
            span: self.span,
        });
    }

    /// Appends an instruction with one result, and returns the result.
    pub fn op1(&mut self, block: BlockId, ty: Ty, op: Op) -> ValueId {
        let v = self.value(ty);
        self.inst(block, op, &[v]);
        v
    }

    /// Appends an instruction with no result.
    pub fn op0(&mut self, block: BlockId, op: Op) {
        self.inst(block, op, &[]);
    }

    /// A run of the value lists.
    pub fn list(&mut self, values: &[ValueId]) -> Range {
        let start = self.lists.len() as u32;
        self.lists.extend_from_slice(values);
        Range {
            start,
            len: values.len() as u32,
        }
    }

    /// A jump target: a block and the values it takes.
    pub fn target(&mut self, block: BlockId, args: &[ValueId]) -> Target {
        Target {
            block,
            args: self.list(args),
        }
    }

    /// Ends a block with a jump to another block, passing values.
    pub fn jump(&mut self, from: BlockId, to: BlockId, args: &[ValueId]) {
        let target = self.target(to, args);
        self.term(from, Term::Jump(target));
    }

    /// Ends a block with a tail call: the callee's results are this function's.
    pub fn tail_call(&mut self, from: BlockId, callee: FuncId, args: Range) {
        self.term(
            from,
            Term::Tail {
                callee: Callee::Direct(callee),
                args,
            },
        );
    }

    /// Ends a block by returning values.
    pub fn ret(&mut self, from: BlockId, values: &[ValueId]) {
        let list = self.list(values);
        self.term(from, Term::Return(list));
    }

    /// Sets a block's terminator. A block gets exactly one.
    pub fn term(&mut self, block: BlockId, term: Term) {
        let span = self.span;
        let buf = &mut self.blocks[block.0 as usize];
        debug_assert!(buf.term.is_none(), "a block has one terminator");
        buf.term = Some(term);
        buf.term_span = span;
    }

    /// A switch's cases, as a run of the case array.
    pub fn cases(&mut self, cases: &[Case]) -> Range {
        let start = self.cases.len() as u32;
        self.cases.extend_from_slice(cases);
        Range {
            start,
            len: cases.len() as u32,
        }
    }

    /// The name of an effect's alias class, as a run of the alias array.
    pub fn alias_run(&mut self, names: &[Sym]) -> Range {
        let start = self.aliases.len() as u32;
        self.aliases.extend_from_slice(names);
        Range {
            start,
            len: names.len() as u32,
        }
    }

    /// Lays the blocks out in creation order and returns the function. Every block must have a
    /// terminator, which the builder guarantees.
    /// Finishes the function. Names are for printing only: a block is `bN`, a value `vN` and a
    /// slot `sN`, where N is its index, so every name in the function is distinct. `intern`
    /// gives each name its symbol.
    pub fn finish(self, intern: &mut dyn FnMut(String) -> Sym) -> Function {
        let mut values = self.values;
        for (i, v) in values.iter_mut().enumerate() {
            v.name = intern(format!("v{i}"));
        }
        let mut slots = self.slots;
        for (i, s) in slots.iter_mut().enumerate() {
            s.name = intern(format!("s{i}"));
        }
        let mut insts = Vec::new();
        let mut blocks = Vec::with_capacity(self.blocks.len());
        let mut lists = self.lists;
        for buf in self.blocks {
            let start = insts.len() as u32;
            insts.extend(buf.insts);
            let params_start = lists.len() as u32;
            lists.extend(buf.params.iter().copied());
            let params = Range {
                start: params_start,
                len: buf.params.len() as u32,
            };
            blocks.push(Block {
                name: intern(format!("b{}", blocks.len())),
                params,
                insts: Range {
                    start,
                    len: insts.len() as u32 - start,
                },
                term: buf.term.expect("every block has a terminator"),
                term_span: buf.term_span,
            });
        }
        Function {
            name: self.name,
            results: self.results,
            borrows: self.borrows,
            slots,
            values,
            blocks,
            insts,
            lists,
            cases: self.cases,
            aliases: self.aliases,
            sigs: Vec::new(),
        }
    }
}
