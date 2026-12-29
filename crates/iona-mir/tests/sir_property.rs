//! A property test of SIR. A generator builds random well-formed programs: nested matches, arms
//! with random bodies, locals moved in some arms and released after the join, records with
//! references into their fields, edits through references, returned references, calls and tail
//! recursion. Each program is verified, then run twice: by a test-only evaluator over the SIR
//! model, and through the whole pipeline to the VM. The results must agree, and both must leave
//! no objects behind.
//!
//! The evaluator is independent of the compiler: it reads the SIR model and runs it with values
//! and a heap, no MIR or bytecode. The generator counts the constructs it emits, and the test
//! checks that each one occurs in some program.

mod sir_support;

use std::collections::BTreeMap;

use iona_sir::{
    ArmKey, CtorId, GlobalDef, LocalId, MatchMode, Module, Operand, Place, Range, RegionId, Rvalue,
    Stmt,
};
use iona_vm::Outcome;
use sir_support::run_sir;

/// The random generator: the same seed gives the same program on every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// ----- The evaluator -----------------------------------------------------------------------

/// A place in the evaluator's memory: a local of a frame, or a field of a heap object.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Cell {
    Local(usize, LocalId),
    Field(usize, usize),
}

/// A value: empty, an integer (or a tag of a data type with no fields), a heap object, or a
/// reference to a cell.
#[derive(Clone, Debug, PartialEq)]
enum Val {
    Empty,
    Int(i64),
    Obj(usize),
    Ref(Cell),
}

struct Eval<'m> {
    m: &'m Module,
    /// The function of each frame, by frame index.
    fids: Vec<usize>,
    frames: Vec<Vec<Val>>,
    heap: Vec<Option<(CtorId, Vec<Val>)>>,
    live: usize,
    fuel: u64,
}

fn intrinsic(name: &str, args: &[Val]) -> Result<Val, String> {
    let int = |v: &Val| match v {
        Val::Int(k) => Ok(*k),
        other => Err(format!("{other:?} is not an integer")),
    };
    let a = int(args.first().ok_or("no argument")?)?;
    let b = args.get(1).map(int).transpose()?.unwrap_or(0);
    // Deliberately independent of iona-bc's operator definitions: this oracle computes them itself.
    Ok(Val::Int(match name {
        "add" => a.wrapping_add(b),
        "sub" => a.wrapping_sub(b),
        "mul" => a.wrapping_mul(b),
        "eq" => i64::from(a == b),
        "lt" => i64::from(a < b),
        "le" => i64::from(a <= b),
        other => return Err(format!("the evaluator has no intrinsic `{other}`")),
    }))
}

impl<'m> Eval<'m> {
    fn new(m: &'m Module, fuel: u64) -> Eval<'m> {
        Eval {
            m,
            fids: Vec::new(),
            frames: Vec::new(),
            heap: Vec::new(),
            live: 0,
            fuel,
        }
    }

    fn spend(&mut self) -> Result<(), String> {
        if self.fuel == 0 {
            return Err("out of fuel".to_owned());
        }
        self.fuel -= 1;
        Ok(())
    }

    fn slot(&mut self, c: Cell) -> &mut Val {
        match c {
            Cell::Local(f, l) => &mut self.frames[f][l.ix()],
            Cell::Field(o, i) => &mut self.heap[o].as_mut().expect("a live object").1[i],
        }
    }

    /// A write fills an empty cell: a cell that is full would lose a value.
    fn write(&mut self, c: Cell, v: Val) {
        let slot = self.slot(c);
        assert_eq!(*slot, Val::Empty, "a write to a full cell");
        *slot = v;
    }

    fn take(&mut self, c: Cell) -> Val {
        std::mem::replace(self.slot(c), Val::Empty)
    }

    fn read(&mut self, c: Cell) -> Val {
        self.slot(c).clone()
    }

    fn alloc(&mut self, ctor: CtorId, fields: Vec<Val>) -> usize {
        self.heap.push(Some((ctor, fields)));
        self.live += 1;
        self.heap.len() - 1
    }

    /// A deep copy of an object. A reference copies as itself: it still points at the place.
    fn copy_val(&mut self, v: &Val) -> Val {
        match v {
            Val::Obj(o) => {
                let (ctor, fields) = self.heap[*o].clone().expect("a live object");
                let fields = fields.iter().map(|f| self.copy_val(f)).collect();
                Val::Obj(self.alloc(ctor, fields))
            }
            other => other.clone(),
        }
    }

    fn drop_val(&mut self, v: Val) {
        if let Val::Obj(o) = v {
            let (_, fields) = self.heap[o].take().expect("a live object");
            self.live -= 1;
            for f in fields {
                self.drop_val(f);
            }
        }
    }

    /// The cell a place names: its local, dereferenced if it says so, then its fields.
    fn cell(&mut self, f: usize, p: Place) -> Cell {
        let m = self.m;
        let func = &m.fns[self.fids[f]];
        let mut c = if p.deref {
            match self.read(Cell::Local(f, p.local)) {
                Val::Ref(c) => c,
                other => panic!("a dereference of {other:?}"),
            }
        } else {
            Cell::Local(f, p.local)
        };
        for &step in func.steps_of(&p) {
            match self.read(c) {
                Val::Obj(o) => c = Cell::Field(o, step as usize),
                other => panic!("a field of {other:?}"),
            }
        }
        c
    }

    fn operand(&mut self, f: usize, op: Operand) -> Val {
        match op {
            Operand::Move(p) => {
                let c = self.cell(f, p);
                self.take(c)
            }
            Operand::Copy(p) => {
                let c = self.cell(f, p);
                let v = self.read(c);
                self.copy_val(&v)
            }
            Operand::Const(k) => Val::Int(k),
        }
    }

    fn operands(&mut self, f: usize, range: Range) -> Vec<Val> {
        let m = self.m;
        let ops = m.fns[self.fids[f]].operands_of(range).to_vec();
        ops.into_iter().map(|op| self.operand(f, op)).collect()
    }

    fn rvalue(&mut self, f: usize, rv: &Rvalue) -> Result<Val, String> {
        let m = self.m;
        Ok(match rv {
            Rvalue::Use(op) => self.operand(f, *op),
            Rvalue::Borrow(_, p) => Val::Ref(self.cell(f, *p)),
            Rvalue::Construct(ctor, _, args) => {
                let vals = self.operands(f, *args);
                let c = m.ctors[ctor.ix()];
                if m.is_tag_type(c.data) {
                    Val::Int(i64::from(c.tag))
                } else {
                    Val::Obj(self.alloc(*ctor, vals))
                }
            }
            Rvalue::Widen(w) => {
                // A member's value takes its constructor among the union's, at the member's base.
                let start = m.datas[w.to.ix()].ctors.start;
                match self.operand(f, w.src) {
                    Val::Int(t) => {
                        let tag = t + i64::from(w.base);
                        if m.is_tag_type(w.to) {
                            Val::Int(tag)
                        } else {
                            let ctor = CtorId(start + w.base + t as u32);
                            Val::Obj(self.alloc(ctor, Vec::new()))
                        }
                    }
                    Val::Obj(o) => {
                        let (ctor, _) = self.heap[o].clone().expect("a live object");
                        let ctor = CtorId(start + w.base + m.ctors[ctor.ix()].tag);
                        if let Some((c, _)) = self.heap[o].as_mut() {
                            *c = ctor;
                        }
                        Val::Obj(o)
                    }
                    _ => return Err("a widening of an empty value".to_owned()),
                }
            }
            Rvalue::Call(global, _, args, _) => {
                let vals = self.operands(f, *args);
                match m.globals[global.ix()].def {
                    GlobalDef::Fn(fid) => self.call(fid.ix(), vals)?,
                    GlobalDef::Intrinsic(i) => {
                        intrinsic(m.intrinsics[i as usize].prim.name(), &vals)?
                    }
                    GlobalDef::Undefined => return Err("a call of an undefined global".to_owned()),
                    GlobalDef::Method(_) => {
                        return Err("a call of an unresolved trait method".to_owned());
                    }
                }
            }
            Rvalue::HostCall(_, _, _) => {
                return Err("host calls are not modeled by the property interpreter".to_owned());
            }
            Rvalue::MakeClosure(_, _) | Rvalue::CallValue(_, _) => {
                return Err("closures are not modeled by the property interpreter".to_owned());
            }
        })
    }

    fn call(&mut self, fid: usize, args: Vec<Val>) -> Result<Val, String> {
        self.spend()?;
        let m = self.m;
        let func = &m.fns[fid];
        let frame = self.frames.len();
        self.fids.push(fid);
        self.frames.push(vec![Val::Empty; func.locals.len()]);
        for (&p, v) in func.params.iter().zip(args) {
            self.write(Cell::Local(frame, p), v);
        }
        self.region(frame, m, fid, RegionId(0))?;
        let mut locals = self.frames.pop().expect("the frame is pushed");
        self.fids.pop();
        let result = std::mem::replace(&mut locals[0], Val::Empty);
        for v in locals {
            assert_eq!(v, Val::Empty, "a local is full at the end of its function");
        }
        Ok(result)
    }

    /// Runs a region. An exit leaves the regions up to the labelled block it names, which then
    /// ends normally; any other exit goes on to its own block.
    fn region(&mut self, f: usize, m: &'m Module, fid: usize, r: RegionId) -> Result<Flow, String> {
        let func = &m.fns[fid];
        for stmt in func.region_stmts(r).to_vec() {
            if let Flow::Exit(target) = self.stmt(f, m, fid, &stmt)? {
                return Ok(Flow::Exit(target));
            }
        }
        Ok(Flow::Normal)
    }

    fn stmt(&mut self, f: usize, m: &'m Module, fid: usize, s: &Stmt) -> Result<Flow, String> {
        self.spend()?;
        match s {
            Stmt::Assign { dst, rv } => {
                let v = self.rvalue(f, rv)?;
                let c = self.cell(f, *dst);
                self.write(c, v);
            }
            Stmt::Replace { dst, src, old } => {
                let v = self.operand(f, *src);
                let c = self.cell(f, *dst);
                let prev = self.take(c);
                self.write(c, v);
                self.write(Cell::Local(f, *old), prev);
            }
            Stmt::Drop(p) => {
                let c = self.cell(f, *p);
                let v = self.take(c);
                self.drop_val(v);
            }
            Stmt::Release(l) => {
                let v = self.take(Cell::Local(f, *l));
                self.drop_val(v);
            }
            Stmt::Block(r) => {
                return Ok(match self.region(f, m, fid, *r)? {
                    Flow::Exit(target) if target == *r => Flow::Normal,
                    flow => flow,
                });
            }
            Stmt::For {
                var,
                start,
                end,
                body,
            } => {
                let Val::Int(lo) = self.operand(f, *start) else {
                    return Err("for start is not an int".to_owned());
                };
                let Val::Int(hi) = self.operand(f, *end) else {
                    return Err("for end is not an int".to_owned());
                };
                let mut i = lo;
                while i < hi {
                    self.write(Cell::Local(f, *var), Val::Int(i));
                    match self.region(f, m, fid, *body)? {
                        Flow::Normal => {}
                        Flow::Exit(target) if target == *body => {}
                        flow => return Ok(flow),
                    }
                    i = i.wrapping_add(1);
                }
            }
            Stmt::Exit(target) => return Ok(Flow::Exit(*target)),
            Stmt::Match { scrut, mode, arms } => {
                return self.matched(f, m, fid, *scrut, *mode, *arms);
            }
            Stmt::Unreachable => return Err("an unreachable statement was reached".to_owned()),
            Stmt::WithProvider { .. } => {
                return Err("with providers are not modeled by the property interpreter".to_owned());
            }
        }
        Ok(Flow::Normal)
    }

    fn selects(&self, key: ArmKey, v: &Val) -> bool {
        match (key, v) {
            (ArmKey::Ctor(c), Val::Obj(o)) => {
                self.heap[*o].as_ref().is_some_and(|(ctor, _)| *ctor == c)
            }
            (ArmKey::Ctor(c), Val::Int(t)) => *t == i64::from(self.m.ctors[c.ix()].tag),
            (ArmKey::Int(k), Val::Int(v)) => k == *v,
            (ArmKey::Default, _) => true,
            _ => false,
        }
    }

    fn matched(
        &mut self,
        f: usize,
        m: &'m Module,
        fid: usize,
        scrut: Place,
        mode: MatchMode,
        arms: Range,
    ) -> Result<Flow, String> {
        let c = self.cell(f, scrut);
        let sv = match mode {
            MatchMode::Move => self.take(c),
            MatchMode::Ref(_) => self.read(c),
        };
        let func = &m.fns[fid];
        let arm = *func
            .arms_of(arms)
            .iter()
            .find(|arm| self.selects(arm.key, &sv))
            .ok_or("no arm matches")?;
        let binders = func.binders_of(&arm).to_vec();
        match (mode, &sv) {
            (MatchMode::Move, Val::Obj(o)) => {
                let (_, fields) = self.heap[*o].take().expect("a live object");
                self.live -= 1;
                for (b, v) in binders.into_iter().zip(fields) {
                    self.write(Cell::Local(f, b), v);
                }
            }
            (MatchMode::Ref(_), Val::Obj(o)) => {
                for (k, b) in binders.into_iter().enumerate() {
                    self.write(Cell::Local(f, b), Val::Ref(Cell::Field(*o, k)));
                }
            }
            _ => {}
        }
        self.region(f, m, fid, arm.body)
    }
}

/// How a statement ends: on to the next statement, or leaving to a labelled block.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Flow {
    Normal,
    Exit(RegionId),
}

/// Runs `entry` on the evaluator. Returns its value and the objects still live at its end.
fn evaluate(m: &Module, entry: &str, fuel: u64) -> Result<(Val, usize), String> {
    let fid = m
        .fns
        .iter()
        .position(|f| m.name(f.name) == entry)
        .ok_or("no entry")?;
    let mut e = Eval::new(m, fuel);
    let v = e.call(fid, Vec::new())?;
    Ok((v, e.live))
}

// ----- The generator -----------------------------------------------------------------------

/// The fixed declarations and helper functions: the types, the intrinsics, and the functions the
/// program calls. Each helper is well formed on its own; the test checks the whole program.
const HELPERS: &str = "data List = Nil | Cons(head: Int, tail: List)
data Pt = Pt(x: Int, y: Int)
data Bool lang bool = False | True
intrinsic add(a: Int, b: Int) -> Int
intrinsic sub(a: Int, b: Int) -> Int
intrinsic eq(a: Int, b: Int) -> Bool
fn sum(l: List) -> Int !{} {
  match l by move {
    Nil => {
      _0 = 0;
    }
    Cons(h, t) => {
      let r: Int;
      r = call sum(move t);
      _0 = call add(move h, move r);
    }
  }
}
fn maybe_rest(l: List) -> Int !{} {
  let t: List;
  match l by move {
    Nil => {
      _0 = 0;
    }
    Cons(h, rest) => {
      t = move rest;
      _0 = move h;
    }
  }
  release t;
}
fn count(n: Int, acc: Int) -> Int !{} {
  let z: Bool;
  let m: Int;
  let a: Int;
  z = call eq(copy n, 0);
  match z by move {
    True => {
      drop n;
      _0 = move acc;
    }
    False => {
      m = call sub(move n, 1);
      a = call add(move acc, 1);
      _0 = call count(move m, move a);
    }
  }
}
fn bump(p: ref[mut] Pt, k: Int) -> Int !{} {
  let old: Int;
  replace *p.x, move k -> old;
  _0 = move old;
  drop p;
}
fn pick(a: ref[view] Pt) -> ref[view] Int !{} {
  _0 = borrow view *a.x;
  drop a;
}
fn first_or(l: ref[view] List, d: ref[view] Int) -> ref[view] Int !{} {
  match *l by view {
    Nil => {
      _0 = move d;
    }
    Cons(h, t) => {
      _0 = move h;
      drop t;
    }
  }
  drop l;
  release d;
}
";

/// The counts of the constructs the generated programs use, by name.
type Coverage = BTreeMap<&'static str, usize>;

/// A generated program: its source, and the constructs it uses.
struct Program {
    source: String,
    coverage: Coverage,
}

fn count(cov: &mut Coverage, name: &'static str) {
    *cov.entry(name).or_insert(0) += 1;
}

/// A function that matches an integer on literal arms and a default, and returns a value from
/// each arm, with random literals.
fn pick_arm_fn(rng: &mut Rng) -> String {
    let mut lits: Vec<u64> = (0..6).collect();
    let k = 1 + rng.below(3) as usize;
    let mut chosen = Vec::new();
    for _ in 0..k {
        let i = rng.below(lits.len() as u64) as usize;
        chosen.push(lits.remove(i));
    }
    let mut s = String::from("fn pick_arm(n: Int) -> Int !{} {\n  match n by move {\n");
    for lit in chosen {
        s.push_str(&format!(
            "    {lit} => {{\n      _0 = {};\n    }}\n",
            rng.below(100)
        ));
    }
    s.push_str(&format!(
        "    _ => {{\n      _0 = {};\n    }}\n  }}\n}}\n",
        rng.below(100)
    ));
    s
}

/// A function that nests two list matches, then an integer match on the head, with random
/// literals and operations in its arms. Its arms move or drop every binder and parameter.
fn nest_fn(rng: &mut Rng) -> String {
    let lit = rng.below(5);
    let op = |rng: &mut Rng| if rng.below(2) == 0 { "add" } else { "sub" };
    let (op_a, op_b) = (op(rng), op(rng));
    format!(
        "fn nest(l: List, k: Int) -> Int !{{}} {{
  match l by move {{
    Nil => {{
      _0 = move k;
    }}
    Cons(h, t) => {{
      match t by move {{
        Nil => {{
          _0 = call add(move h, move k);
        }}
        Cons(h2, t2) => {{
          let r: Int;
          r = call sum(move t2);
          drop h2;
          match h by move {{
            {lit} => {{
              _0 = call {op_a}(move r, move k);
            }}
            _ => {{
              _0 = call {op_b}(move r, move k);
            }}
          }}
        }}
      }}
    }}
  }}
}}
"
    )
}

/// Generates one program: a list and a record and an integer, then a random sequence of steps
/// that use them, each step with its own locals, all released at the end.
fn generate(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut cov = Coverage::new();
    count(&mut cov, "program");

    let values: Vec<u64> = (0..rng.below(6)).map(|_| rng.below(10)).collect();
    let (pa, pb, dv) = (rng.below(10), rng.below(10), rng.below(10));

    let mut decls = String::new();
    let mut body = String::new();
    let mut temps: Vec<String> = Vec::new();
    let decl = |decls: &mut String, temps: &mut Vec<String>, name: String, ty: &str| {
        decls.push_str(&format!("  let {name}: {ty};\n"));
        temps.push(name);
    };

    let steps = 1 + rng.below(7);
    for i in 0..steps {
        match rng.below(9) {
            0 | 8 => {
                // A copy of the list, summed by recursion.
                count(&mut cov, "copy");
                count(&mut cov, "sum");
                decl(&mut decls, &mut temps, format!("c{i}"), "List");
                decl(&mut decls, &mut temps, format!("s{i}"), "Int");
                body.push_str(&format!(
                    "  c{i} = copy lst;\n  s{i} = call sum(move c{i});\n  total = call add(move total, move s{i});\n"
                ));
            }
            1 => {
                // A copy dropped or released without being read.
                count(&mut cov, "copy");
                decl(&mut decls, &mut temps, format!("c{i}"), "List");
                if rng.below(2) == 0 {
                    count(&mut cov, "release");
                    body.push_str(&format!("  c{i} = copy lst;\n  release c{i};\n"));
                } else {
                    count(&mut cov, "drop heap");
                    body.push_str(&format!("  c{i} = copy lst;\n  drop c{i};\n"));
                }
            }
            2 => {
                // A nested match over a copy, with an integer match in the innermost arm.
                count(&mut cov, "nested match");
                count(&mut cov, "copy");
                decl(&mut decls, &mut temps, format!("c{i}"), "List");
                decl(&mut decls, &mut temps, format!("s{i}"), "Int");
                body.push_str(&format!(
                    "  c{i} = copy lst;\n  s{i} = call nest(move c{i}, {});\n  total = call add(move total, move s{i});\n",
                    rng.below(20)
                ));
            }
            3 => {
                // A local filled in one arm only, released after the join.
                count(&mut cov, "join release");
                decl(&mut decls, &mut temps, format!("c{i}"), "List");
                decl(&mut decls, &mut temps, format!("m{i}"), "Int");
                body.push_str(&format!(
                    "  c{i} = copy lst;\n  m{i} = call maybe_rest(move c{i});\n  total = call add(move total, move m{i});\n"
                ));
            }
            4 => {
                // An edit through a reference, a returned reference into a field, and a copy of
                // a field.
                count(&mut cov, "edit through reference");
                count(&mut cov, "returned reference");
                count(&mut cov, "field reference");
                count(&mut cov, "field read");
                for (name, ty) in [
                    (format!("q{i}"), "ref[mut] Pt of p"),
                    (format!("o{i}"), "Int"),
                    (format!("r{i}"), "ref[view] Pt of p"),
                    (format!("rr{i}"), "ref[view] Int of p"),
                    (format!("x{i}"), "Int"),
                    (format!("y{i}"), "Int"),
                ] {
                    decls.push_str(&format!("  let {name}: {ty};\n"));
                    temps.push(name);
                }
                body.push_str(&format!(
                    "  q{i} = borrow mut p;\n  o{i} = call bump(move q{i}, {});\n  total = call add(move total, move o{i});\n  r{i} = borrow view p;\n  rr{i} = call pick(move r{i});\n  x{i} = copy *rr{i};\n  total = call add(move total, move x{i});\n  y{i} = copy p.y;\n  total = call add(move total, move y{i});\n",
                    rng.below(10)
                ));
            }
            5 => {
                // A reference returned from a function of two reference parameters, one a
                // reference into the list and one into the integer.
                count(&mut cov, "returned reference");
                count(&mut cov, "by-reference match");
                for (name, ty) in [
                    (format!("lr{i}"), "ref[view] List of lst"),
                    (format!("dr{i}"), "ref[view] Int of d"),
                    (format!("a{i}"), "ref[view] Int of lst, d"),
                    (format!("y{i}"), "Int"),
                ] {
                    decls.push_str(&format!("  let {name}: {ty};\n"));
                    temps.push(name);
                }
                body.push_str(&format!(
                    "  lr{i} = borrow view lst;\n  dr{i} = borrow view d;\n  a{i} = call first_or(move lr{i}, move dr{i});\n  y{i} = copy *a{i};\n  total = call add(move total, move y{i});\n"
                ));
            }
            6 => {
                count(&mut cov, "integer match");
                decl(&mut decls, &mut temps, format!("k{i}"), "Int");
                body.push_str(&format!(
                    "  k{i} = call pick_arm({});\n  total = call add(move total, move k{i});\n",
                    rng.below(8)
                ));
            }
            _ => {
                // A tail-recursive loop: each step of the recursion is a tail call.
                count(&mut cov, "tail call");
                decl(&mut decls, &mut temps, format!("k{i}"), "Int");
                let n = rng.below(40);
                body.push_str(&format!(
                    "  k{i} = call count({n}, 0);\n  total = call add(move total, move k{i});\n"
                ));
            }
        }
    }

    let mut values_src = String::new();
    values_src.push_str("  lst = construct Nil();\n");
    for v in &values {
        values_src.push_str(&format!("  lst = construct Cons({v}, move lst);\n"));
    }
    let mut releases = String::new();
    for t in temps.iter().rev() {
        releases.push_str(&format!("  release {t};\n"));
    }
    let main = format!(
        "fn main() -> Int !{{}} {{
  let lst: List;
  let p: Pt;
  let d: Int;
  let total: Int;
{decls}{values_src}  p = construct Pt({pa}, {pb});
  d = {dv};
  total = 0;
{body}  _0 = move total;
{releases}  release p;
  release d;
  release lst;
}}
"
    );
    let helpers = format!("{HELPERS}{}{}", pick_arm_fn(&mut rng), nest_fn(&mut rng));
    Program {
        source: format!("{helpers}{main}"),
        coverage: cov,
    }
}

// ----- The tests ---------------------------------------------------------------------------

const PROGRAMS: u64 = 300;
const FUEL: u64 = 100_000_000;

#[test]
fn generated_programs_agree_with_the_evaluator() {
    let mut coverage = Coverage::new();
    for seed in 0..PROGRAMS {
        let program = generate(seed);
        for (name, n) in &program.coverage {
            *coverage.entry(name).or_insert(0) += n;
        }
        let module = iona_sir::parse(&program.source)
            .unwrap_or_else(|e| panic!("seed {seed}: parse: {e}\n{}", program.source));
        iona_sir::verify(&module)
            .unwrap_or_else(|e| panic!("seed {seed}: verify: {e}\n{}", program.source));
        let (value, live) = evaluate(&module, "main", FUEL)
            .unwrap_or_else(|e| panic!("seed {seed}: evaluator: {e}\n{}", program.source));
        assert_eq!(
            live, 0,
            "seed {seed}: the evaluator leaves objects\n{}",
            program.source
        );
        let Val::Int(expected) = value else {
            panic!("seed {seed}: the evaluator returned {value:?}");
        };
        let run = run_sir(&program.source, "main", &[])
            .unwrap_or_else(|e| panic!("seed {seed}: pipeline: {e}\n{}", program.source));
        assert_eq!(
            run.outcome,
            Outcome::Returned(vec![
                iona_bc::eval::tag_i63(expected).expect("evaluator result fits in i63")
            ]),
            "seed {seed}: the pipeline disagrees with the evaluator\n{}",
            program.source
        );
        assert!(
            run.leaks.is_empty(),
            "seed {seed} leaks {:?}\n{}",
            run.leaks,
            program.source
        );
    }
    println!("coverage over {PROGRAMS} programs:");
    for (name, n) in &coverage {
        println!("  {name:<26} {n}");
    }
    for name in [
        "copy",
        "sum",
        "release",
        "nested match",
        "join release",
        "edit through reference",
        "returned reference",
        "field reference",
        "field read",
        "by-reference match",
        "integer match",
        "tail call",
        "drop heap",
    ] {
        assert!(
            coverage.get(name).copied().unwrap_or(0) > 0,
            "no program uses {name}"
        );
    }
}
