//! Desugaring of resolved programs. Each test gives one program in memory, desugars it, and checks
//! the observable result: the printed body of a function (the rules and their evaluation order),
//! or the diagnostics with their code and position.

use std::io;
use std::path::Path;

use iona_base::SourceMap;
use iona_desugar::{Desugared, desugar, render_body};
use iona_resolve::resolve_entry;

/// A desugared program with the map that gives its positions.
struct Run {
    map: SourceMap,
    out: Desugared,
    resolve_errors: usize,
}

fn run(text: &str) -> Run {
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        if path.ends_with("main.iona") {
            Ok(text.to_string())
        } else {
            Err(io::Error::new(io::ErrorKind::NotFound, "no such file"))
        }
    };
    let res = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    let resolve_errors = res.diagnostics.len();
    for d in &res.diagnostics {
        eprintln!("RESOLVE {} {}", d.code.name(), d.message);
    }
    let out = desugar(&map, &res);
    Run {
        map,
        out,
        resolve_errors,
    }
}

impl Run {
    /// The body of a function, printed. The program must desugar without diagnostics.
    fn body(&self, name: &str) -> String {
        assert_eq!(self.resolve_errors, 0, "the program must resolve");
        assert!(self.out.bugs.is_empty(), "bugs: {:?}", self.out.bugs);
        assert!(
            self.out.diagnostics.is_empty(),
            "diagnostics: {:?}",
            self.out.diagnostics.iter().map(|d| d.code.name()).collect::<Vec<_>>()
        );
        let body = self.out.body(name).expect("the function has a body");
        render_body(&self.out.program, body)
    }

    /// Each diagnostic as `code line:column`, in the order reported.
    fn codes(&self) -> Vec<String> {
        self.out
            .diagnostics
            .iter()
            .map(|d| {
                let at = match &d.primary {
                    Some(label) => {
                        let lc = self.map.line_col(label.span.file, label.span.start);
                        format!("{}:{}", lc.line, lc.column)
                    }
                    None => "-".to_string(),
                };
                format!("{} {at}", d.code.name())
            })
            .collect()
    }
}

#[test]
fn smoke_print_binary_and_pipe() {
    let r = run("fn add (a : Int) (b : Int) -> Int = a + b\n\
                 fn twice (a : Int) -> Int = a |> add(a)\n\
                 fn main () -> Int = 1 + 2\n");
    eprintln!("errors: {:?} bugs: {:?}", r.codes(), r.out.bugs.iter().map(|b| (b.check, b.detail.clone())).collect::<Vec<_>>());
    eprintln!("ADD: {}", render_body_or_fail(&r, "add"));
    eprintln!("TWICE: {}", render_body_or_fail(&r, "twice"));
    eprintln!("MAIN: {}", render_body_or_fail(&r, "main"));
}

fn render_body_or_fail(r: &Run, name: &str) -> String {
    match r.out.body(name) {
        Some(body) => render_body(&r.out.program, body),
        None => format!("<no body for {name}>"),
    }
}

#[test]
fn smoke_wide() {
    let r = run("type Shape { | Circle Int | Rect { w : Int, h : Int } }\n\
                 type Meters = Int\n\
                 fn pick (b : Bool) -> Int = if b { 1 } else { 2 }\n\
                 fn cmp (a : Int) (b : Int) -> Bool = a > b\n\
                 fn both (a : Bool) (b : Bool) -> Bool = a and not b or b\n\
                 fn decl (s : Shape) -> Int = match s { | Circle r -> r | Rect { w = ww, h = hh } -> ww }\n\
                 fn blk (a : Int) -> Int = {\n\
                   let x = a\n\
                   x + 1\n\
                 }\n\
                 fn mk (a : Int) -> Shape = Rect { h = a, w = -3 }\n\
                 fn m (a : Int) -> Int = a.foo(1)\n");
    eprintln!("RESOLVE-ERRS {:?}", r.codes());
    eprintln!("BUGS {:?}", r.out.bugs.iter().map(|b| (b.check, b.detail.clone())).collect::<Vec<_>>());
    for name in ["pick", "cmp", "both", "decl", "blk", "mk", "m"] {
        eprintln!("{name}: {}", render_body_or_fail(&r, name));
    }
}
