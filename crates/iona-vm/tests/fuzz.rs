//! Property tests of the VM: no input makes it panic, and a verified program never breaks the
//! VM's own invariants.
//!
//! The programs are random, so they exercise paths no hand-written test reaches. Each one is
//! verified first, as the loader does. Those that pass are run under small limits, and the run
//! must end with a result, a stop or a fault that a program can cause, never `Internal`.

use iona_bc::insn::{Insn, encode_insn};
use iona_bc::op::{Kind, Op};
use iona_bc::unit::{Entry, Function, Intrinsic, Layout, Unit};
use iona_vm::{Fault, Limits, Outcome, load, run};

/// A small deterministic generator, so the property tests need no dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
}

const LIMITS: fn() -> Limits = || Limits {
    heap_bytes: 4096,
    frames: 64,
    registers: 512,
    slot_bytes: 256,
    budget: 5000,
    objects: 64,
    ..Limits::default()
};

/// A random operand of the given kind, within the unit's tables.
fn operand(rng: &mut Rng, kind: Kind, regs: u64, functions: u64) -> i64 {
    match kind {
        Kind::Unused | Kind::Payload => 0,
        Kind::Reg => rng.below(regs) as i64,
        Kind::UImm => rng.below(16) as i64,
        Kind::SImm => rng.below(16) as i64 - 8,
        Kind::Func => rng.below(functions) as i64,
        Kind::Const => rng.below(2) as i64,
        Kind::Layout => rng.below(2) as i64,
        Kind::Slot => rng.below(2) as i64,
        Kind::Table => 0,
        Kind::Intr => 0,
        Kind::Jump => rng.below(9) as i64 - 4,
        Kind::Prov => 0,
    }
}

/// A random unit of one to three functions, each ending in a return. Operands are drawn from
/// their kinds' ranges, so many programs verify and run.
fn random_unit(rng: &mut Rng) -> Unit {
    let functions = 1 + rng.below(3) as usize;
    let mut unit = Unit {
        module: "fuzz".into(),
        layouts: vec![
            Layout {
                name: "small".into(),
                size: 16,
                align: 8,
                pointers: vec![8],
            },
            Layout {
                name: "big".into(),
                size: 64,
                align: 8,
                pointers: Vec::new(),
            },
        ],
        constants: vec![7, u64::MAX],
        intrinsics: vec![Intrinsic::new("print".into(), 1)],
        ..Unit::default()
    };
    for fi in 0..functions {
        let regs = 2 + rng.below(7) as u16;
        let params = rng.below(2) as u16;
        let results = rng.below(2) as u16;
        let mut code = Vec::new();
        let count = 1 + rng.below(12);
        for _ in 0..count {
            let op = Op::ALL[rng.below(Op::ALL.len() as u64) as usize];
            if matches!(op, Op::Ext | Op::Switch) {
                continue;
            }
            let info = op.info();
            let mut insn = Insn::new(op, 0, 0, 0);
            insn.a = operand(rng, info.a, u64::from(regs), functions as u64) as u8;
            insn.b = operand(rng, info.b, u64::from(regs), functions as u64) as u8;
            insn.x = operand(rng, info.x, u64::from(regs), functions as u64);
            if op == Op::Ret {
                insn.b = results as u8;
            }
            let _ = encode_insn(&insn, &mut code);
        }
        // The last instruction must not fall through.
        let ret = Insn::new(Op::Ret, 0, results as u8, 0);
        encode_insn(&ret, &mut code).expect("a return encodes");
        unit.functions.push(Function {
            name: format!("f{fi}"),
            params,
            results,
            regs,
            slots: vec![iona_bc::unit::Slot {
                name: "s".into(),
                size: 16,
                align: 8,
            }],
            code,
        });
    }
    unit.entries.push(Entry {
        name: "main".into(),
        function: 0,
        atoms: Vec::new(),
        result: None,
    });
    unit
}

fn run_checked(unit: Unit) -> Option<Outcome> {
    let program = load(unit).ok()?;
    let entry = program.entry("main")?;
    let params = program.verified.unit.functions[entry as usize].params;
    let args = vec![3u64; usize::from(params)];
    let report = run(&program, "main", &args, &LIMITS()).expect("the entry runs");
    if let Outcome::Faulted(Fault::Internal(message)) = &report.outcome {
        panic!("a verified program broke a VM invariant: {message}");
    }
    Some(report.outcome)
}

#[test]
fn random_verified_programs_never_break_the_vm() {
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let mut verified = 0;
    for _ in 0..4000 {
        let unit = random_unit(&mut rng);
        if run_checked(unit).is_some() {
            verified += 1;
        }
    }
    assert!(verified > 200, "only {verified} random programs verified");
}

#[test]
fn random_instruction_words_never_panic_the_loader_or_the_vm() {
    let mut rng = Rng(0xfeed_face_cafe_beef);
    let mut verified = 0;
    for _ in 0..20_000 {
        let len = 1 + rng.below(10) as usize;
        let mut code: Vec<u32> = (0..len).map(|_| rng.next() as u32).collect();
        // Ending in a return lets some random programs verify; the words before it are noise.
        code.push(Op::Ret as u32);
        let unit = Unit {
            functions: vec![Function {
                name: "main".into(),
                params: 0,
                results: 0,
                regs: 4,
                slots: Vec::new(),
                code,
            }],
            entries: vec![Entry {
                name: "main".into(),
                function: 0,
                atoms: Vec::new(),
                result: None,
            }],
            ..Unit::default()
        };
        if run_checked(unit).is_some() {
            verified += 1;
        }
    }
    assert!(verified < 20_000, "every random word program verified");
}

#[test]
fn truncated_and_corrupted_files_never_panic_the_loader() {
    use iona_bc::asm::assemble;
    use iona_bc::codec::{decode, encode};
    let text = "entry main main\nlayout c 8 8\nfn main() -> 1 regs 3\n  alloc r1, c\n  loadi r0, 5\n  free r1\n  ret r0, 1\nend\n";
    let base = encode(&assemble(text).expect("assembles"));
    let mut rng = Rng(0x1357_9bdf_2468_ace0);
    for round in 0..5000 {
        let mut bytes = base.clone();
        if round % 2 == 0 {
            bytes.truncate(rng.below(bytes.len() as u64 + 1) as usize);
        } else {
            let at = rng.below(bytes.len() as u64) as usize;
            bytes[at] = rng.next() as u8;
        }
        if let Ok(unit) = decode(&bytes) {
            let _ = run_checked(unit);
        }
    }
}
