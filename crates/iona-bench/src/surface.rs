//! Surface-program generator for the compiler benchmarks. The program is a module of `n`
//! functions over one sum type and one record type, with matches, view parameters, calls and
//! `if`. Each function calls the one before it, so `main` reaches all of them.

use std::fmt::Write;

/// A surface program of `n` functions, which checks cleanly and runs to a value.
pub fn mixed(n: usize) -> String {
    let mut text = String::from(
        "type Shape { | Circle Int | Rect Int Int | Dot }\n\
         type Point { x : Int, y : Int }\n\
         fn area (s : view Shape) -> Int = match s {\n  \
         | Circle r -> 3 * r * r\n  \
         | Rect w h -> w * h\n  \
         | Dot -> 0\n}\n",
    );
    for k in 0..n {
        if k == 0 {
            write!(
                text,
                "fn f{k} (s : Shape) (p : view Point) -> Int = match s {{\n  \
                 | Circle r -> area (Rect r {k}) + p.x\n  \
                 | Rect w h -> if w > h {{ h + {k} }} else {{ area (Circle h) + {k} }}\n  \
                 | Dot -> p.y + {k}\n}}\n"
            )
            .unwrap();
        } else {
            let prev = k - 1;
            write!(
                text,
                "fn f{k} (s : Shape) (p : view Point) -> Int = match s {{\n  \
                 | Circle r -> f{prev} (Rect r {k}) p + p.x\n  \
                 | Rect w h -> if w > h {{ f{prev} (Circle (w + {k})) (Point {{ x = h, y = {k} }}) + h }} else {{ area (Circle h) + {k} }}\n  \
                 | Dot -> p.y + {k}\n}}\n"
            )
            .unwrap();
        }
    }
    let last = n.max(1) - 1;
    writeln!(
        text,
        "fn main () -> Int = f{last} (Rect 4 3) (Point {{ x = 1, y = 2 }})"
    )
    .unwrap();
    text
}

/// A surface program of `n` lets, each binding a reference returned by a call on a fresh record.
/// The body of the block is a chain of lets whose tails are references, so each let's value is
/// bound around the rest of the block, and the ownership check's temporaries follow the chain.
pub fn reference_lets(n: usize) -> String {
    let mut text = String::from(
        "type P { x : Int, y : Int }\n\
         fn fst (p : view P) -> view Int = p.x\n\
         fn main () -> Int = {\n  \
         let p = P { x = 1, y = 0 }\n",
    );
    for i in 0..n {
        writeln!(text, "  let r{i} = fst p").unwrap();
    }
    text.push_str("  r0\n}\n");
    text
}

/// A surface program with one trait of `n` implementations, one record type each, and `n` generic
/// functions, each calling the trait method twice on a view of its parameter. Every call of the
/// method is a call of a trait method with `n` implementations, so the ownership check's work at
/// the calls grows with the product of the two counts.
pub fn many_impls(n: usize) -> String {
    let mut text = String::from("trait Shape {\n  fn area (self : view Self) -> Int\n}\n");
    for k in 0..n {
        writeln!(text, "type S{k} {{ x : Int }}").unwrap();
        writeln!(
            text,
            "impl Shape for S{k} {{\n  fn area (self : view S{k}) -> Int = self.x\n}}"
        )
        .unwrap();
        writeln!(
            text,
            "fn c{k}[A] (v : view A) -> Int where A : Shape = v.area + v.area"
        )
        .unwrap();
    }
    text.push_str("fn main () -> Int = {\n  let s0 = 0\n");
    for k in 0..n {
        writeln!(
            text,
            "  let s{next} = s{k} + c{k} (S{k} {{ x = {k} }})",
            next = k + 1
        )
        .unwrap();
    }
    writeln!(text, "  s{n}\n}}").unwrap();
    text
}

/// A surface program with a path `n + 1` fields deep: `n + 1` record types, each holding the one before
/// it, and a function that reads the path from the last type down to an `Int`. The path's root is `n`
/// nodes from its top, so reading it must not walk the path once per node.
pub fn field_path(n: usize) -> String {
    let mut text = String::from("type T0 { f : Int }\n");
    for k in 1..=n {
        writeln!(text, "type T{k} {{ f : T{} }}", k - 1).unwrap();
    }
    write!(text, "fn deep (q : view T{n}) -> Int = q").unwrap();
    for _ in 0..=n {
        text.push_str(".f");
    }
    text.push_str("\nfn main () -> Int = 0\n");
    text
}

/// One stage of the compiler, run on the output of the stage before it. Each function takes the
/// stage's input and returns its output, so the benches and the scaling check can time one stage
/// at a time from the same inputs.
pub mod stage {
    use iona_base::{Diagnostic, FileId, SourceMap};
    use iona_core::Program;
    use iona_desugar::Desugared;
    use iona_resolve::Resolution;
    use iona_sir::Module as SirModule;
    use iona_syntax::Parsed;

    /// The number of tokens the lexer makes of a file. The count is what the lexer returns, so
    /// the work is not optimized away.
    pub fn lex(file: FileId, text: &str) -> usize {
        iona_syntax::lex(file, text).tokens.len()
    }

    pub fn parse(file: FileId, text: &str) -> Parsed {
        iona_syntax::parse(file, text)
    }

    /// Resolves a program whose only file is `path`, which is supplied as `text` in memory.
    pub fn resolve(map: &mut SourceMap, path: &std::path::Path, text: &str) -> Resolution {
        let mut read = |p: &std::path::Path| {
            if p == path {
                Ok(text.to_owned())
            } else {
                Err(std::io::Error::from(std::io::ErrorKind::NotFound))
            }
        };
        iona_resolve::resolve_entry(map, path, &mut read)
    }

    pub fn desugar(map: &SourceMap, resolution: &Resolution) -> Desugared {
        iona_desugar::desugar(map, resolution)
    }

    pub fn infer(program: &mut Program) -> Vec<Diagnostic> {
        iona_infer::infer(program)
    }

    pub fn check(program: &mut Program) -> Vec<Diagnostic> {
        iona_check::check(program)
    }

    /// Lowers a checked program to SIR, monomorphizes it as the driver does (trait methods are
    /// calls of implementations only after this), and verifies the result.
    pub fn lower(map: &SourceMap, program: &Program) -> SirModule {
        let (module, origins) =
            iona_sir::lower_with_defs(program, map).expect("a checked surface program lowers");
        let mut program = program.clone();
        let (module, _) = iona_sir::monomorphize(&mut program, &module, &origins)
            .expect("the lowered module monomorphizes");
        iona_sir::verify(&module).expect("the lowered module verifies");
        module
    }

    /// Builds MIR from a SIR module, verifies and emits it, then encodes, decodes and verifies
    /// the bytecode: the work from SIR to a loadable unit. Returns the encoded length.
    pub fn backend(module: &SirModule) -> usize {
        let mir = iona_mir::build::build(module).expect("the SIR module builds");
        let verified = iona_mir::verify(mir).expect("the MIR verifies");
        let unit = iona_mir::emit(verified).expect("the MIR emits");
        let bytes = iona_bc::codec::encode(&unit);
        let unit = iona_bc::codec::decode(&bytes).expect("the bytecode decodes");
        iona_bc::verify::verify(unit).expect("the bytecode verifies");
        bytes.len()
    }
}

/// A surface module of `n` tests in one `tests` block, each over a helper of its own. Every test
/// passes, so the run of the tests is the whole cost: each comparison is one entry of the unit.
pub fn many_tests(n: usize) -> String {
    let mut text = String::from("fn main () -> Int = 0\ntests {\n");
    for k in 0..n {
        writeln!(text, "  fn f{k} (x : Int) -> Int = x + {k}").unwrap();
        writeln!(text, "  test \"t{k}\" {{ f{k} 1 == 1 + {k} }}").unwrap();
    }
    text.push_str("}\n");
    text
}
