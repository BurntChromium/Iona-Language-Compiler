//! The evaluator. It follows the Lean store model: a stack of frames, each with a slot per
//! local, and a slot holds a value tree or a hole. A reference is a place: a frame, a local,
//! and a path. A reference whose frame has returned, or whose path no longer resolves, faults.
//!
//! Evaluation is driven by an explicit task stack. A task either evaluates a node, which
//! schedules its children and a continuation, or runs a continuation on the value stack. No
//! step recurses on the input, so neither a deep expression nor deep recursion of the program
//! reaches the Rust stack.

use iona_base::{Bug, Phase, Span};
use iona_core::{DefId, Kind, Program, UseMode};

use crate::load::{Info, Key, Loaded, Op};
use crate::path::{Paths, ROOT, Step};
use crate::value::{Ctor, Place, Value};

/// A stop: a limit of the run was reached, and the run ends with its code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// More frames were live at once than the stack limit allows.
    StackDepthExceeded { limit: usize },
}

impl Stop {
    /// The name of the stop, as reported to the user.
    pub fn name(self) -> &'static str {
        match self {
            Stop::StackDepthExceeded { .. } => "stack-depth-exceeded",
        }
    }
}

/// How a run ends.
#[derive(Debug)]
pub enum Outcome {
    /// `main` returned. Carries the value as text, in the form described in [`crate::print`].
    Value(String),
    Stop(Stop),
    /// A compiler fault: a path that does not resolve, a read of a moved value, or a match
    /// with no arm that matches.
    Bug(Bug),
}

/// Run parameters.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The most frames that may be live at once.
    pub stack_limit: usize,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            stack_limit: 1_000_000,
        }
    }
}

/// Runs `main` of a read program.
pub fn run(program: &Program, options: Options) -> Outcome {
    let Some(main) = program.main else {
        return Outcome::Bug(Bug::new(
            Phase::Run,
            "no-main",
            "the program was run without a `main` function",
        ));
    };
    let loaded = Loaded::new(program);
    let mut machine = Machine {
        loaded: &loaded,
        frames: Vec::new(),
        serial: 0,
        paths: Paths::default(),
        values: Vec::new(),
        tasks: Vec::new(),
        limit: options.stack_limit,
    };
    let result = machine
        .enter(main, Vec::new())
        .and_then(|()| machine.execute())
        .and_then(|()| machine.render_result());
    match result {
        Ok(text) => Outcome::Value(text),
        Err(Halt::Stop(stop)) => Outcome::Stop(stop),
        Err(Halt::Bug(bug)) => Outcome::Bug(bug),
    }
}

/// Why execution cannot go on: a stop, or a fault.
#[derive(Debug)]
pub(crate) enum Halt {
    Stop(Stop),
    Bug(Bug),
}

impl From<Bug> for Halt {
    fn from(bug: Bug) -> Halt {
        Halt::Bug(bug)
    }
}

/// A scrutinee being matched: an owned value, or a reference to one.
enum Scrut {
    Owned(Value),
    Ref(Place),
}

/// A pending continuation. Each one names the node it belongs to, by its definition and index.
enum Task {
    Eval {
        def: DefId,
        node: u32,
    },
    /// Pops the arguments of a call and performs it.
    Call {
        def: DefId,
        node: u32,
        count: usize,
    },
    /// Pops the fields of a constructor application and builds it.
    Construct {
        def: DefId,
        node: u32,
        count: usize,
    },
    /// Leaves a function: drops its frame. Its result stays on the value stack.
    PopFrame,
    /// Drops the value on top of the stack: the first of a `seq`.
    Discard,
    /// Pops the value of a `let` and binds its pattern.
    LetBind {
        def: DefId,
        node: u32,
    },
    /// Empties the locals a `let` bound.
    LetEnd {
        def: DefId,
        node: u32,
    },
    /// Pops the scrutinee of a match and chooses its arm.
    Dispatch {
        def: DefId,
        node: u32,
    },
    /// Binds the pattern of a chosen arm.
    ArmBind {
        def: DefId,
        arm: u32,
        scrut: Scrut,
    },
    /// Empties the locals an arm bound, and the locals its match releases.
    ArmEnd {
        def: DefId,
        arm: u32,
        matched: u32,
    },
    /// Pops a value and writes it to the place the assignment names.
    Assign {
        def: DefId,
        node: u32,
    },
}

struct Frame {
    serial: u64,
    slots: Vec<Value>,
}

struct Machine<'l, 'p> {
    loaded: &'l Loaded<'p>,
    frames: Vec<Frame>,
    serial: u64,
    paths: Paths,
    values: Vec<Value>,
    tasks: Vec<Task>,
    limit: usize,
}

impl<'l, 'p> Machine<'l, 'p> {
    fn info(&self, def: DefId) -> Result<&'l Info<'p>, Halt> {
        let loaded: &'l Loaded<'p> = self.loaded;
        match loaded.bodies.get(def.index()).and_then(Option::as_ref) {
            Some(info) => Ok(info),
            None => Err(Halt::Bug(Bug::new(
                Phase::Run,
                "no-body",
                format!("definition {} has no body to run", def.raw()),
            ))),
        }
    }

    fn bug(&self, def: DefId, node: u32, check: &'static str, detail: impl Into<String>) -> Halt {
        bug_at(self.loaded, def, node, check, detail)
    }

    /// Starts a call of `def` with its arguments, in a new frame.
    fn enter(&mut self, def: DefId, args: Vec<Value>) -> Result<(), Halt> {
        if self.frames.len() >= self.limit {
            return Err(Halt::Stop(Stop::StackDepthExceeded { limit: self.limit }));
        }
        let info = self.info(def)?;
        let mut slots = vec![Value::Hole; info.body.local_count as usize];
        for (slot, arg) in slots.iter_mut().zip(args) {
            *slot = arg;
        }
        self.serial += 1;
        self.frames.push(Frame {
            serial: self.serial,
            slots,
        });
        self.tasks.push(Task::PopFrame);
        self.tasks.push(Task::Eval {
            def,
            node: info.body.root().unwrap_or(0) as u32,
        });
        Ok(())
    }

    fn execute(&mut self) -> Result<(), Halt> {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Eval { def, node } => self.eval(def, node)?,
                Task::Call { def, node, count } => self.call(def, node, count)?,
                Task::Construct { def, node, count } => {
                    let fields = self.pop_many(def, node, count)?;
                    self.values
                        .push(Value::ctor(self.ctor_of(def, node)?, fields));
                }
                Task::PopFrame => {
                    self.frames.pop();
                }
                Task::Discard => {
                    // The value is dropped here. A `seq`'s first value is always present.
                    self.values.pop();
                }
                Task::LetBind { def, node } => {
                    let value = self.pop(def, node)?;
                    let info = self.info(def)?;
                    let pattern = info.kids(node)[2];
                    let scrut = match value {
                        Value::Ref(place) => Scrut::Ref(place),
                        value => Scrut::Owned(value),
                    };
                    self.bind(def, pattern, scrut)?;
                }
                Task::LetEnd { def, node } => self.clear_scope(def, node)?,
                Task::Dispatch { def, node } => self.dispatch(def, node)?,
                Task::ArmBind { def, arm, scrut } => {
                    let info = self.info(def)?;
                    let pattern = info.kids(arm)[1];
                    self.bind(def, pattern, scrut)?;
                }
                Task::ArmEnd { def, arm, matched } => {
                    self.clear_scope(def, arm)?;
                    self.release(def, matched)?;
                }
                Task::Assign { def, node } => self.assign(def, node)?,
            }
        }
        Ok(())
    }

    /// Evaluates one node of a body: schedules its children and continuation, or does its work.
    fn eval(&mut self, def: DefId, node: u32) -> Result<(), Halt> {
        let info = self.info(def)?;
        let body = info.body;
        let n = node as usize;
        match body.kind[n] {
            Kind::Lit => {
                let value = body.literals[body.payload[n] as usize];
                self.values.push(Value::Int(value));
            }
            Kind::Local | Kind::Field => {
                let Some(mode) = body.mode[n] else {
                    return Err(self.bug(
                        def,
                        node,
                        "path-without-mode",
                        "a path was run without its use mode",
                    ));
                };
                self.occurrence(def, node, mode)?;
            }
            Kind::LetIntro | Kind::ArmIntro => {}
            Kind::Construct => {
                self.tasks.push(Task::Construct {
                    def,
                    node,
                    count: info.kids(node).len(),
                });
                self.push_children(def, node);
            }
            Kind::Call => {
                self.tasks.push(Task::Call {
                    def,
                    node,
                    count: info.kids(node).len(),
                });
                self.push_children(def, node);
            }
            Kind::Let => {
                let kids = info.kids(node);
                let (value, body_node) = (kids[1], kids[3]);
                self.tasks.push(Task::LetEnd { def, node });
                self.tasks.push(Task::Eval {
                    def,
                    node: body_node,
                });
                self.tasks.push(Task::LetBind { def, node });
                self.tasks.push(Task::Eval { def, node: value });
            }
            Kind::Assign => {
                let value = info.kids(node)[1];
                self.tasks.push(Task::Assign { def, node });
                self.tasks.push(Task::Eval { def, node: value });
            }
            Kind::Seq => {
                let kids = info.kids(node);
                let (first, second) = (kids[0], kids[1]);
                self.tasks.push(Task::Eval { def, node: second });
                self.tasks.push(Task::Discard);
                self.tasks.push(Task::Eval { def, node: first });
            }
            Kind::Match => {
                let scrutinee = info.kids(node)[0];
                self.tasks.push(Task::Dispatch { def, node });
                self.tasks.push(Task::Eval {
                    def,
                    node: scrutinee,
                });
            }
            Kind::Arm | Kind::PVar | Kind::PWild | Kind::PLit | Kind::PCtor => {
                return Err(self.bug(
                    def,
                    node,
                    "pattern-as-expression",
                    "a pattern or arm was evaluated as an expression",
                ));
            }
        }
        Ok(())
    }

    /// Schedules the children of a node so that they run in order, the first on top.
    fn push_children(&mut self, def: DefId, node: u32) {
        let info = self.loaded.bodies[def.index()]
            .as_ref()
            .expect("a body with children");
        for &child in info.kids(node).iter().rev() {
            self.tasks.push(Task::Eval { def, node: child });
        }
    }

    fn pop(&mut self, def: DefId, node: u32) -> Result<Value, Halt> {
        match self.values.pop() {
            Some(value) => Ok(value),
            None => Err(self.bug(
                def,
                node,
                "empty-value-stack",
                "a value was expected but none is on the stack",
            )),
        }
    }

    /// Pops `count` values, in the order they were pushed.
    fn pop_many(&mut self, def: DefId, node: u32, count: usize) -> Result<Vec<Value>, Halt> {
        if self.values.len() < count {
            return Err(self.bug(
                def,
                node,
                "empty-value-stack",
                "fewer values than the node takes",
            ));
        }
        Ok(self.values.split_off(self.values.len() - count))
    }

    fn ctor_of(&self, def: DefId, node: u32) -> Result<DefId, Halt> {
        let info = self.info(def)?;
        Ok(DefId::new(info.body.payload[node as usize] as usize))
    }

    /// Decodes a path occurrence: its root local and the steps from it, which are the fields
    /// of the chain above the root.
    fn decode_path(&self, def: DefId, node: u32) -> Result<(u32, Vec<Step>), Halt> {
        let body = self.info(def)?.body;
        let mut steps = Vec::new();
        let mut at = node as usize;
        while body.kind[at] == Kind::Field {
            steps.push(Step::Field(body.payload[at]));
            at -= 1;
        }
        if body.kind[at] != Kind::Local {
            return Err(self.bug(
                def,
                node,
                "malformed-path",
                "a path does not start at a local",
            ));
        }
        steps.reverse();
        Ok((body.payload[at], steps))
    }

    /// The place a path names: through the root's reference if it holds one, otherwise in the
    /// current frame. `steps` are the steps below the root.
    fn place_of(&mut self, local: u32, steps: &[Step]) -> Place {
        let frame = self.frames.len() - 1;
        let mut place = match self.frames[frame].slots[local as usize] {
            Value::Ref(root) => root,
            _ => Place {
                frame,
                serial: self.frames[frame].serial,
                local,
                path: ROOT,
            },
        };
        for &step in steps {
            place.path = self.paths.extend(place.path, step);
        }
        place
    }

    fn occurrence(&mut self, def: DefId, node: u32, mode: UseMode) -> Result<(), Halt> {
        let (local, steps) = self.decode_path(def, node)?;
        let frame = self.frames.len() - 1;
        let is_ref_root = matches!(self.frames[frame].slots[local as usize], Value::Ref(_));
        match mode {
            UseMode::Move => {
                if is_ref_root && steps.is_empty() {
                    // Moving a reference moves the reference itself.
                    let value = std::mem::take(&mut self.frames[frame].slots[local as usize]);
                    self.values.push(value);
                } else if is_ref_root {
                    return Err(self.bug(
                        def,
                        node,
                        "move-through-reference",
                        "a field was moved out of a reference",
                    ));
                } else {
                    let place = self.place_of(local, &steps);
                    let value = self.take(def, node, &place)?;
                    self.values.push(value);
                }
            }
            UseMode::Copy => {
                let place = self.place_of(local, &steps);
                let value = self.resolve(def, node, &place)?.clone();
                self.values.push(value);
            }
            UseMode::View | UseMode::Edit => {
                let place = self.place_of(local, &steps);
                self.values.push(Value::Ref(place));
            }
        }
        Ok(())
    }

    /// Follows a place to the value it names. Fails if the frame has returned, the path does not
    /// resolve, or a hole is on the way.
    fn resolve(&self, def: DefId, node: u32, place: &Place) -> Result<&Value, Halt> {
        let frame = match self.frames.get(place.frame) {
            Some(frame) if frame.serial == place.serial => frame,
            _ => {
                return Err(self.bug(
                    def,
                    node,
                    "dangling-reference",
                    "a reference to a local whose function has returned was used",
                ));
            }
        };
        let local = place.local as usize;
        let value = self
            .paths
            .walk(place.path, move |steps| follow(&frame.slots[local], steps))
            .ok_or_else(|| {
                self.bug(
                    def,
                    node,
                    "path-does-not-resolve",
                    "a reference no longer names a value: its variant changed or its place was moved out",
                )
            })?;
        match value {
            Value::Hole => Err(self.bug(
                def,
                node,
                "read-of-moved-value",
                "a moved-out value was read",
            )),
            value => Ok(value),
        }
    }

    fn resolve_mut(&mut self, def: DefId, node: u32, place: &Place) -> Result<&mut Value, Halt> {
        let loaded = self.loaded;
        let frame = match self.frames.get_mut(place.frame) {
            Some(frame) if frame.serial == place.serial => frame,
            _ => {
                return Err(bug_at(
                    loaded,
                    def,
                    node,
                    "dangling-reference",
                    "a reference to a local whose function has returned was used",
                ));
            }
        };
        let local = place.local as usize;
        let value = self
            .paths
            .walk(place.path, move |steps| {
                follow_mut(&mut frame.slots[local], steps)
            })
            .ok_or_else(|| {
                bug_at(
                    loaded,
                    def,
                    node,
                    "path-does-not-resolve",
                    "a reference no longer names a value: its variant changed or its place was moved out",
                )
            })?;
        if matches!(value, Value::Hole) {
            return Err(bug_at(
                loaded,
                def,
                node,
                "write-to-hole",
                "a location that was moved out was used",
            ));
        }
        Ok(value)
    }

    /// Moves the value out of a place, leaving a hole.
    fn take(&mut self, def: DefId, node: u32, place: &Place) -> Result<Value, Halt> {
        let slot = self.resolve_mut(def, node, place)?;
        Ok(std::mem::take(slot))
    }

    fn assign(&mut self, def: DefId, node: u32) -> Result<(), Halt> {
        let info = self.info(def)?;
        let target = info.kids(node)[0];
        let value = self.pop(def, node)?;
        let (local, steps) = self.decode_path(def, target)?;
        let place = self.place_of(local, &steps);
        *self.resolve_mut(def, node, &place)? = value;
        // An assignment's result is `Unit`, so that a `seq` discards a value it owns.
        let unit = match self.loaded.unit_def {
            Some(id) => Value::ctor(id, Vec::new()),
            None => {
                return Err(self.bug(
                    def,
                    node,
                    "missing-unit",
                    "the prelude does not declare Unit",
                ));
            }
        };
        self.values.push(unit);
        Ok(())
    }

    fn call(&mut self, def: DefId, node: u32, count: usize) -> Result<(), Halt> {
        let args = self.pop_many(def, node, count)?;
        let callee = self.callee(def, node)?;
        let loaded = self.loaded;
        if let Some(Some(op)) = loaded.ops.get(callee.index()) {
            let value = self.intrinsic(def, node, *op, &args)?;
            self.values.push(value);
            return Ok(());
        }
        self.enter(callee, args)
    }

    /// The definition a call names, from the node's payload.
    fn callee(&self, def: DefId, node: u32) -> Result<DefId, Halt> {
        let info = self.info(def)?;
        let callee = DefId::new(info.body.payload[node as usize] as usize);
        if self
            .loaded
            .bodies
            .get(callee.index())
            .is_some_and(Option::is_some)
            || self
                .loaded
                .ops
                .get(callee.index())
                .is_some_and(Option::is_some)
        {
            Ok(callee)
        } else {
            Err(self.bug(
                def,
                node,
                "unimplemented-intrinsic",
                "a declared intrinsic has no implementation in the interpreter",
            ))
        }
    }

    fn intrinsic(&self, def: DefId, node: u32, op: Op, args: &[Value]) -> Result<Value, Halt> {
        let mut ints = Vec::with_capacity(args.len());
        for arg in args {
            match arg {
                Value::Int(n) => ints.push(*n),
                _ => {
                    return Err(self.bug(
                        def,
                        node,
                        "intrinsic-argument",
                        "an integer intrinsic was given a non-integer",
                    ));
                }
            }
        }
        let a = ints.first().copied().unwrap_or(0);
        let b = ints.get(1).copied().unwrap_or(0);
        let boolean = |truth: bool| -> Result<Value, Halt> {
            let id = if truth {
                self.loaded.true_def
            } else {
                self.loaded.false_def
            };
            match id {
                Some(id) => Ok(Value::ctor(id, Vec::new())),
                None => Err(self.bug(
                    def,
                    node,
                    "missing-bool",
                    "the prelude does not declare Bool",
                )),
            }
        };
        let int = |n: i64| Ok(Value::Int(n));
        match op {
            Op::Add => int(a.wrapping_add(b)),
            Op::Sub => int(a.wrapping_sub(b)),
            Op::Mul => int(a.wrapping_mul(b)),
            // Division by zero is zero, and remainder by zero is the dividend, as the
            // specification's totality rules give. The minimum over -1 wraps.
            Op::Div => int(if b == 0 { 0 } else { a.wrapping_div(b) }),
            Op::Rem => int(if b == 0 { a } else { a.wrapping_rem(b) }),
            Op::Neg => int(a.wrapping_neg()),
            Op::And => int(a & b),
            Op::Or => int(a | b),
            Op::Xor => int(a ^ b),
            Op::Not => int(!a),
            // A shift takes its count modulo 64.
            Op::Shl => int(a.wrapping_shl((b & 63) as u32)),
            Op::Shr => int(((a as u64) >> (b & 63)) as i64),
            Op::Sar => int(a >> (b & 63)),
            Op::Eq => boolean(a == b),
            Op::Lt => boolean(a < b),
            Op::Le => boolean(a <= b),
            Op::Ltu => boolean((a as u64) < (b as u64)),
        }
    }

    /// Pops the scrutinee of a match, chooses its arm, and schedules the arm's body.
    fn dispatch(&mut self, def: DefId, node: u32) -> Result<(), Halt> {
        let info = self.info(def)?;
        let scrut = match self.pop(def, node)? {
            Value::Ref(place) => Scrut::Ref(place),
            value => Scrut::Owned(value),
        };
        let key = match &scrut {
            Scrut::Owned(value) => self.key_of(def, node, value)?,
            Scrut::Ref(place) => {
                let mut target = self.resolve(def, node, place)?;
                while let Value::Ref(next) = target {
                    target = self.resolve(def, node, next)?;
                }
                self.key_of(def, node, target)?
            }
        };
        let dispatch = info
            .matches
            .get(&node)
            .ok_or_else(|| self.bug(def, node, "no-dispatch", "a match has no dispatch table"))?;
        let by_key: &[u32] = dispatch.by_key.get(&key).map_or(&[], Vec::as_slice);
        let any: &[u32] = &dispatch.any;
        // Both lists are in source order: try them merged, so the first arm in source order
        // that matches wins.
        let (mut i, mut j) = (0, 0);
        let mut chosen = None;
        while i < by_key.len() || j < any.len() {
            let arm = if j >= any.len() || (i < by_key.len() && by_key[i] < any[j]) {
                i += 1;
                by_key[i - 1]
            } else {
                j += 1;
                any[j - 1]
            };
            let pattern = info.kids(arm)[1];
            let matched = match &scrut {
                Scrut::Owned(value) => self.test(def, pattern, value)?,
                Scrut::Ref(place) => {
                    let target = self.resolve(def, node, place)?;
                    self.test(def, pattern, target)?
                }
            };
            if matched {
                chosen = Some(arm);
                break;
            }
        }
        let Some(arm) = chosen else {
            return Err(self.bug(
                def,
                node,
                "non-exhaustive-match",
                "no arm of this match matches the value",
            ));
        };
        self.tasks.push(Task::ArmEnd {
            def,
            arm,
            matched: node,
        });
        self.tasks.push(Task::Eval {
            def,
            node: info.kids(arm)[2],
        });
        self.tasks.push(Task::ArmBind { def, arm, scrut });
        Ok(())
    }

    fn key_of(&self, def: DefId, node: u32, value: &Value) -> Result<Key, Halt> {
        match value {
            Value::Ctor(ctor) => Ok(Key::Ctor(ctor.def)),
            Value::Int(n) => Ok(Key::Int(*n)),
            Value::Ref(_) => Err(self.bug(
                def,
                node,
                "reference-of-reference",
                "a match key was a reference",
            )),
            Value::Hole => Err(self.bug(
                def,
                node,
                "match-on-moved-value",
                "a match was run on a moved-out value",
            )),
        }
    }

    /// Whether a pattern matches a value, without binding anything. A constructor or literal
    /// pattern that meets a reference tests the value the reference names.
    fn test<'v>(&'v self, def: DefId, pattern: u32, value: &'v Value) -> Result<bool, Halt> {
        let info = self.info(def)?;
        let body = info.body;
        let mut work: Vec<(u32, &'v Value)> = vec![(pattern, value)];
        while let Some((pat, value)) = work.pop() {
            let p = pat as usize;
            if matches!(body.kind[p], Kind::PVar | Kind::PWild) {
                continue;
            }
            let mut value = value;
            while let Value::Ref(place) = value {
                value = self.resolve(def, pat, place)?;
            }
            match body.kind[p] {
                Kind::PLit => {
                    let want = body.literals[body.payload[p] as usize];
                    match value {
                        Value::Int(n) if *n == want => {}
                        Value::Hole => {
                            return Err(self.bug(
                                def,
                                pat,
                                "match-on-moved-value",
                                "a match was run on a moved-out value",
                            ));
                        }
                        _ => return Ok(false),
                    }
                }
                Kind::PCtor => {
                    let want = DefId::new(body.payload[p] as usize);
                    let subs = info.kids(pat);
                    match value {
                        Value::Ctor(ctor)
                            if ctor.def == want && ctor.fields.len() == subs.len() =>
                        {
                            for (sub, field) in subs.iter().zip(&ctor.fields).rev() {
                                work.push((*sub, field));
                            }
                        }
                        Value::Hole => {
                            return Err(self.bug(
                                def,
                                pat,
                                "match-on-moved-value",
                                "a match was run on a moved-out value",
                            ));
                        }
                        _ => return Ok(false),
                    }
                }
                _ => {
                    return Err(self.bug(
                        def,
                        pat,
                        "not-a-pattern",
                        "a node that is not a pattern was matched",
                    ));
                }
            }
        }
        Ok(true)
    }

    /// Binds a pattern that is known to match. An owned value gives its parts up to the binders.
    /// Once a constructor pattern meets a reference, the rest of that pattern is matched by
    /// reference: each binder gets a reference to its part, through the place the reference
    /// names.
    fn bind(&mut self, def: DefId, pattern: u32, scrut: Scrut) -> Result<(), Halt> {
        let info = self.info(def)?;
        let body = info.body;
        let mut bound: Vec<(u32, Value)> = Vec::new();
        // Owned parts still to bind, and places still to bind by reference.
        let mut owned: Vec<(u32, Value)> = Vec::new();
        let mut by_ref: Vec<(u32, Place)> = Vec::new();
        match scrut {
            Scrut::Owned(value) => owned.push((pattern, value)),
            Scrut::Ref(place) => by_ref.push((pattern, place)),
        }
        loop {
            if let Some((pat, value)) = owned.pop() {
                let p = pat as usize;
                match (body.kind[p], value) {
                    (Kind::PVar, value) => bound.push((body.payload[p], value)),
                    (Kind::PCtor, Value::Ctor(mut ctor)) => {
                        let fields = std::mem::take(&mut ctor.fields);
                        for (sub, field) in info.kids(pat).iter().zip(fields).rev() {
                            owned.push((*sub, field));
                        }
                    }
                    (Kind::PCtor, Value::Ref(place)) => by_ref.push((pat, place)),
                    _ => {}
                }
            } else if let Some((pat, place)) = by_ref.pop() {
                let p = pat as usize;
                match body.kind[p] {
                    Kind::PVar => bound.push((body.payload[p], Value::Ref(place))),
                    Kind::PCtor => {
                        // The value at the place may itself be a reference: follow it.
                        let mut target = place;
                        while let Value::Ref(next) = self.resolve(def, pat, &target)? {
                            target = *next;
                        }
                        let ctor = DefId::new(body.payload[p] as usize);
                        for (index, sub) in info.kids(pat).iter().enumerate().rev() {
                            let step = Step::Payload {
                                ctor,
                                index: index as u32,
                            };
                            let path = self.paths.extend(target.path, step);
                            by_ref.push((*sub, Place { path, ..target }));
                        }
                    }
                    _ => {}
                }
            } else {
                break;
            }
        }
        let frame = self.frames.len() - 1;
        for (local, value) in bound {
            self.frames[frame].slots[local as usize] = value;
        }
        Ok(())
    }

    /// Empties the locals a `let` or an arm bound, so that references into them fault later.
    fn clear_scope(&mut self, def: DefId, node: u32) -> Result<(), Halt> {
        let info = self.info(def)?;
        let offset = info.body.payload[node as usize];
        let frame = self.frames.len() - 1;
        for &local in info.body.list(offset) {
            self.frames[frame].slots[local as usize] = Value::Hole;
        }
        Ok(())
    }

    /// Empties the locals Own releases after a match: those an arm moved or dropped and another
    /// arm left owned. The match has ended by the time its chosen arm does.
    fn release(&mut self, def: DefId, matched: u32) -> Result<(), Halt> {
        let info = self.info(def)?;
        let frame = self.frames.len() - 1;
        let drops = &info.body.drops;
        let first = drops.partition_point(|d| d.matched < matched);
        for drop in drops[first..].iter().take_while(|d| d.matched == matched) {
            self.frames[frame].slots[drop.local as usize] = Value::Hole;
        }
        Ok(())
    }

    /// Renders the value on top of the stack, the result of `main`.
    fn render_result(&mut self) -> Result<String, Halt> {
        let value = self
            .values
            .pop()
            .expect("main leaves its result on the stack");
        crate::print::render(self.loaded.program, &value, &|place| {
            self.resolve_place(place)
        })
        .map_err(Halt::Bug)
    }

    /// Resolves a place for printing: a reference to a returned frame does not resolve.
    fn resolve_place<'m>(&'m self, place: &Place) -> Result<&'m Value, Bug> {
        let frame = match self.frames.get(place.frame) {
            Some(frame) if frame.serial == place.serial => frame,
            _ => {
                return Err(Bug::new(
                    Phase::Run,
                    "dangling-reference",
                    "a reference to a returned local was printed",
                ));
            }
        };
        let local = place.local as usize;
        self.paths
            .walk(place.path, move |steps| follow(&frame.slots[local], steps))
            .ok_or_else(|| {
                Bug::new(
                    Phase::Run,
                    "path-does-not-resolve",
                    "a reference no longer names a value",
                )
            })
    }
}

/// Follows steps from a value to the part they name. `None` when a step does not fit.
fn follow<'v>(mut value: &'v Value, steps: &[Step]) -> Option<&'v Value> {
    for step in steps {
        value = match (value, step) {
            (Value::Ctor(ctor), Step::Field(index)) => field(ctor, *index)?,
            (Value::Ctor(ctor), Step::Payload { ctor: want, index }) if ctor.def == *want => {
                field(ctor, *index)?
            }
            _ => return None,
        };
    }
    Some(value)
}

/// Follows steps from a value to the part they name, for writing.
fn follow_mut<'v>(mut value: &'v mut Value, steps: &[Step]) -> Option<&'v mut Value> {
    for step in steps {
        value = match (value, step) {
            (Value::Ctor(ctor), Step::Field(index)) => field_mut(ctor, *index)?,
            (Value::Ctor(ctor), Step::Payload { ctor: want, index }) if ctor.def == *want => {
                field_mut(ctor, *index)?
            }
            _ => return None,
        };
    }
    Some(value)
}

/// A fault at a node of a body, with the node's span.
fn bug_at(
    loaded: &Loaded<'_>,
    def: DefId,
    node: u32,
    check: &'static str,
    detail: impl Into<String>,
) -> Halt {
    let span: Option<Span> = loaded
        .bodies
        .get(def.index())
        .and_then(Option::as_ref)
        .map(|info| info.body.origin[node as usize]);
    let mut bug = Bug::new(Phase::Run, check, detail);
    if let Some(span) = span {
        bug = bug.with_span(span);
    }
    Halt::Bug(bug)
}

fn field(ctor: &Ctor, index: u32) -> Option<&Value> {
    ctor.fields.get(index as usize)
}

fn field_mut(ctor: &mut Ctor, index: u32) -> Option<&mut Value> {
    ctor.fields.get_mut(index as usize)
}
