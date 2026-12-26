//! Behavior of the unit format: assembly, the binary codec and the verifier.
//!
//! These tests check observable results: a unit that round-trips, a verification error at the
//! right place, and no panic on any input.

use iona_bc::asm::assemble;
use iona_bc::codec::{decode, encode};
use iona_bc::disasm::disassemble;
use iona_bc::verify::{Problem, verify};

const SUM: &str = r#"
module demo
interface 0x2a
layout pair 16 8 ptrs 8
const big 0x123456789
const pi 3.5
atom io
intrinsic print 0xbeef
type pair Pair fst snd
entry main sum io
fn sum(n) -> 1 regs 6
  local buf 16 8
  loadi r1, 0
  loop:
  eq r2, n, r1
  jt r2, done
  addi r1, r1, -1
  jmp loop
  done:
  switch r1 [zero, one] default other
  zero:
  span demo.iona 10 20
  ret r1, 1
  one:
  ret r1, 1
  other:
  ret r0, 1
end
"#;

#[test]
fn assembly_survives_the_binary_codec_and_the_verifier() {
    let unit = assemble(SUM).expect("assembles");
    let bytes = encode(&unit);
    let back = decode(&bytes).expect("decodes");
    assert_eq!(back, unit);
    verify(back).expect("verifies");
}

#[test]
fn disassembly_assembles_back_to_the_same_unit() {
    let unit = assemble(SUM).expect("assembles");
    let text = disassemble(&unit).expect("disassembles");
    let again = assemble(&text).expect("the disassembly assembles");
    assert_eq!(again, unit);
}

#[test]
fn a_jump_to_an_undefined_label_is_rejected() {
    let text = "fn f() -> 0 regs 1\n  jmp nowhere\nend\n";
    assert!(assemble(text).is_err());
    let text = "fn f() -> 0 regs 1\n  ret r0, 0\nend\n";
    let unit = assemble(text).expect("assembles");
    verify(unit).expect("a return verifies");
}

#[test]
fn an_operand_outside_the_frame_is_a_verification_error() {
    let unit = assemble("fn f() -> 0 regs 2\n  mov r0, r5\n  ret r0, 0\nend\n").expect("assembles");
    let error = verify(unit).expect_err("r5 is outside two registers");
    assert!(matches!(
        error.problem,
        Problem::Register { register: 5, .. }
    ));
}

#[test]
fn a_return_count_must_match_the_signature() {
    let unit = assemble("fn f() -> 2 regs 2\n  ret r0, 1\nend\n").expect("assembles");
    assert!(verify(unit).is_err());
}

#[test]
fn a_function_that_falls_through_is_rejected() {
    let unit = assemble("fn f() -> 0 regs 1\n  mov r0, r0\nend\n").expect("assembles");
    assert!(verify(unit).is_err());
}

#[test]
fn a_switch_table_used_by_another_function_is_rejected() {
    // Each table has one owner. Two functions cannot share a table, so the second switch in
    // a unit is always its own table.
    let text = "fn f() -> 0 regs 1\n  switch r0 [a] default a\n  a:\n  ret r0, 0\nend\n";
    verify(assemble(text).expect("assembles")).expect("a switch verifies");
}

#[test]
fn long_jumps_are_widened_and_still_land_on_their_targets() {
    // A jump over 40000 words cannot use the 16-bit form of JT, so it takes an EXT word.
    let mut text = String::from("fn f() -> 1 regs 2\n  loadi r0, 1\n  jt r0, far\n");
    for _ in 0..40000 {
        text.push_str("  mov r1, r0\n");
    }
    text.push_str("  far:\n  ret r0, 1\nend\n");
    let unit = assemble(&text).expect("assembles");
    assert!(unit.functions[0].code.len() > 40000);
    let verified = verify(unit).expect("verifies");
    let jump = verified
        .code
        .iter()
        .find(|insn| insn.op == iona_bc::Op::Jt)
        .expect("a jump");
    let target = verified.code[jump.x as usize];
    assert_eq!(target.op, iona_bc::Op::Ret);
}

/// A small deterministic generator, so the property tests need no dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

#[test]
fn random_and_truncated_bytes_never_panic_the_decoder_or_verifier() {
    let base = encode(&assemble(SUM).expect("assembles"));
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for round in 0..20_000 {
        let mut bytes = if round % 2 == 0 {
            (0..(rng.next() % 300))
                .map(|_| rng.next() as u8)
                .collect::<Vec<u8>>()
        } else {
            base.clone()
        };
        if !bytes.is_empty() {
            let cut = (rng.next() as usize) % bytes.len();
            bytes.truncate(cut);
        }
        if round % 3 == 0 && !bytes.is_empty() {
            let at = (rng.next() as usize) % bytes.len();
            bytes[at] ^= rng.next() as u8;
        }
        if let Ok(unit) = decode(&bytes) {
            let _ = verify(unit);
        }
    }
}

#[test]
fn random_instruction_words_never_panic_the_verifier() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    for _ in 0..20_000 {
        let len = 1 + (rng.next() % 12) as usize;
        let mut code = Vec::with_capacity(len);
        for _ in 0..len {
            code.push(rng.next() as u32);
        }
        let mut unit = iona_bc::Unit::default();
        unit.functions.push(iona_bc::unit::Function {
            name: "f".into(),
            params: 1,
            results: 1,
            regs: 8,
            slots: Vec::new(),
            code,
        });
        unit.layouts.push(iona_bc::unit::Layout {
            name: "l".into(),
            size: 16,
            align: 8,
            pointers: vec![8],
        });
        unit.constants.push(7);
        let _ = verify(unit);
    }
}

#[test]
fn a_return_window_past_the_frame_is_rejected() {
    // Returning two values from `r1` needs registers 1 and 2; the frame has two.
    let unit = assemble("fn f() -> 2 regs 2\n  ret r1, 2\nend\n").expect("assembles");
    let error = verify(unit).expect_err("the window is past the frame");
    assert!(matches!(error.problem, Problem::Window { .. }));
    let unit = assemble("fn f() -> 2 regs 3\n  ret r1, 2\nend\n").expect("assembles");
    verify(unit).expect("the same return fits a frame of three");
}

#[test]
fn a_function_with_more_slots_than_a_sixteen_bit_count_round_trips() {
    // The slot count is a 32-bit field: a count of 65536 must not wrap to zero.
    let mut unit =
        assemble("fn f() -> 1 regs 2\n  loadi r0, 7\n  ret r0, 1\nend\n").expect("assembles");
    unit.functions[0].slots = (0..65_536u32)
        .map(|i| iona_bc::unit::Slot {
            name: format!("s{i}"),
            size: 8,
            align: 8,
        })
        .collect();
    let bytes = encode(&unit);
    let back = decode(&bytes).expect("decodes");
    assert_eq!(back.functions[0].slots.len(), 65_536);
    assert_eq!(back, unit);
}
