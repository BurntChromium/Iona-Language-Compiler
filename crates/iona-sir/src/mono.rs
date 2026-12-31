//! Monomorphization: a module with generic declarations becomes one with none. Each generic function
//! is copied once per instance, with its type parameters replaced by the type arguments it is
//! called at, and each generic data type once per instance too, with its own constructors and its
//! own recursive group. The output has no type parameter, no application and no type argument.
//!
//! The work is a worklist. A function instance is keyed by its function and its type arguments, a
//! data instance by its data type and its type arguments, and each is made once, on its first use.
//! The arguments are types of the output, which are interned, so a key is two integers and a vector
//! of them. A function's body is copied with its types and its matches' constructors rewritten, so
//! the work per instance is linear in its size.
//!
//! The capability of an instance is the core's: a data instance's type is interned in the core
//! program, and [`iona_core::capability::extend`] decides its capability with the rules that decide
//! every other type. Nothing here decides an ownership fact.
//!
//! The recursive groups of the output are recomputed from its fields, since an instance can be
//! recursive with a type that its declaration is not in a cycle with.

use std::collections::HashMap;

use iona_core::{DefId, Program, Ty as CoreTy, TypeId as CoreTypeId, capability};

use crate::lower::{DataOrigin, Origins};
use crate::model::{
    ArmKey, Data, DataId, Field, FnId, Function, Global, GlobalDef, GlobalId, Module, Range,
    Rvalue, Stmt, Ty, TyId, Widening, Witness,
};

/// The most instances of one program that are made. Each instance is a function or a data type, so
/// this bounds the size of the output. A program's instances are finite (a recursive call may not
/// instantiate a type parameter with a type that mentions a new one), so the limit is reached only by
/// a program that instantiates without bound through calls outside its recursive groups.
pub const INSTANCE_LIMIT: usize = 20_000;

/// Why monomorphization stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MonoError {
    /// The program makes more instances than the limit. `function` is a generic function whose
    /// instances were being made, when there is one.
    TooMany {
        function: Option<FnId>,
        limit: usize,
    },
    /// The module is not what lowering makes. A compiler bug.
    Bug(String),
}

/// Monomorphizes a lowered module with the default instance limit. The output comes with, for each of
/// its functions by id, the core definition it was copied from, so a caller finds a function of the
/// output from its definition and never by name.
pub fn monomorphize(
    program: &mut Program,
    module: &Module,
    origins: &Origins,
) -> Result<(Module, Vec<DefId>), MonoError> {
    monomorphize_with_limit(program, module, origins, INSTANCE_LIMIT)
}

/// Monomorphizes a lowered module, making at most `limit` instances. See [`monomorphize`] for the
/// definitions the output carries.
pub fn monomorphize_with_limit(
    program: &mut Program,
    module: &Module,
    origins: &Origins,
    limit: usize,
) -> Result<(Module, Vec<DefId>), MonoError> {
    let mut mono = Mono {
        src: module,
        wenv: Vec::new(),
        origins,
        core: program,
        out: Module::new(),
        limit,
        count: 0,
        nongeneric: vec![None; module.datas.len()],
        data_instances: HashMap::new(),
        data_queue: Vec::new(),
        core_of_data: Vec::new(),
        fn_instances: HashMap::new(),
        fn_queue: Vec::new(),
        fn_global: Vec::new(),
        fn_def: Vec::new(),
        global_map: vec![None; module.globals.len()],
        intrinsic_map: vec![None; module.intrinsics.len()],
        intrinsic_instances: HashMap::new(),
        memo: HashMap::new(),
        env: Vec::new(),
        current: None,
    };
    mono.out.resources = module.resources.clone();
    mono.out.tag_remaps = module.tag_remaps.clone();
    mono.run()
}

struct Mono<'a> {
    src: &'a Module,
    origins: &'a Origins,
    core: &'a mut Program,
    out: Module,
    limit: usize,
    count: usize,
    /// The output data type of each non-generic data type of the source.
    nongeneric: Vec<Option<DataId>>,
    /// The output data type of each instance of a generic data type, by its source type and its
    /// arguments.
    data_instances: HashMap<(DataId, Vec<TyId>), DataId>,
    /// The data types allocated and not yet filled in, with their source type and arguments.
    data_queue: Vec<(DataId, Vec<TyId>, DataId)>,
    /// The core type of each output data type, by its id.
    core_of_data: Vec<CoreTypeId>,
    /// The output function of each source function instance, by its arguments.
    fn_instances: HashMap<(FnId, Vec<TyId>, Vec<Witness>), FnId>,
    /// The functions allocated and not yet copied, with their source function, arguments and witnesses.
    fn_queue: Vec<(FnId, Vec<TyId>, Vec<Witness>, FnId)>,
    /// The witnesses of the instance in hand, as the output implementations: the caller's own bounds.
    wenv: Vec<Witness>,
    /// The global of each output function, by its id.
    fn_global: Vec<GlobalId>,
    /// The core definition each output function was copied from, by its id.
    fn_def: Vec<DefId>,
    /// The output global of each source global, when it is not a function.
    global_map: Vec<Option<GlobalId>>,
    /// The output intrinsic of each source intrinsic that is not generic, by its source index.
    intrinsic_map: Vec<Option<u32>>,
    /// The output global of each instance of a generic intrinsic, by its source index and arguments.
    intrinsic_instances: HashMap<(u32, Vec<TyId>), GlobalId>,
    /// The output type of each source type, for the instance in hand.
    memo: HashMap<TyId, TyId>,
    /// The type arguments of the instance in hand, as output types.
    env: Vec<TyId>,
    /// The source function whose instance is being made, for a message.
    current: Option<FnId>,
}

fn bug(what: &str) -> MonoError {
    MonoError::Bug(what.to_owned())
}

impl Mono<'_> {
    fn run(&mut self) -> Result<(Module, Vec<DefId>), MonoError> {
        let src = self.src;
        // The names are the source's, so a symbol of a copied span or name means the same in the output.
        self.out.names = src.names.clone();
        self.out.name_ids = src.name_ids.clone();
        // The data types that are not generic: each one, with no arguments.
        for (d, data) in src.datas.iter().enumerate() {
            if data.param_names.is_empty() {
                let id = self.alloc_data(DataId(d as u32), Vec::new())?;
                self.nongeneric[d] = Some(id);
            }
        }
        // The intrinsics, copied: their types are concrete.
        // A generic intrinsic has no output intrinsic of its own: each instance is made where it is called.
        for (i, intrinsic) in src.intrinsics.iter().enumerate() {
            if src.is_generic_intrinsic(intrinsic) {
                continue;
            }
            self.env.clear();
            self.memo.clear();
            let params = intrinsic
                .params
                .iter()
                .map(|&t| self.conc(t))
                .collect::<Result<Vec<_>, _>>()?;
            let ret = self.conc(intrinsic.ret)?;
            let index = self.out.push_intrinsic(intrinsic.prim, params, ret);
            self.intrinsic_map[i] = Some(index);
        }
        // The globals: each non-generic function is instantiated with no arguments, each intrinsic
        // is copied, and a generic function is instantiated where it is called.
        for (g, global) in src.globals.iter().enumerate() {
            match global.def {
                GlobalDef::Fn(f) => {
                    if src.fns[f.ix()].type_names.is_empty() {
                        let id = self.fn_instance(f, Vec::new(), Vec::new())?;
                        self.global_map[g] = Some(self.fn_global[id.ix()]);
                    }
                }
                // A required method has no function of its own: its calls are made at the implementations.
                GlobalDef::Method(_) => {}
                GlobalDef::Intrinsic(i) => {
                    // A generic intrinsic's instances are made where it is called.
                    let Some(out_i) = self.intrinsic_map[i as usize] else {
                        continue;
                    };
                    let name = self.out.sym(src.name(global.name));
                    let id = GlobalId(self.out.globals.len() as u32);
                    self.out.globals.push(Global {
                        name,
                        def: GlobalDef::Intrinsic(out_i),
                    });
                    self.global_map[g] = Some(id);
                }
                GlobalDef::Undefined => {
                    return Err(bug("a global names nothing"));
                }
            }
        }
        // Every instance made so far is filled in, and each one made while filling adds to the queues.
        loop {
            if let Some((d, args, id)) = self.data_queue.pop() {
                self.fill_data(d, args, id)?;
            } else if let Some((f, env, wit, id)) = self.fn_queue.pop() {
                self.fill_fn(f, env, wit, id)?;
            } else {
                break;
            }
        }
        self.groups();
        // The capabilities of the data types made here, decided by the core in one pass over the types
        // interned since its last decision.
        capability::extend(self.core);
        for (d, data) in self.out.datas.iter_mut().enumerate() {
            let core = self.core_of_data[d];
            data.owned = self.core.cap_ty[core.index()].is_owned();
            data.strict = self.core.cap_ty[core.index()].is_strict();
        }
        Ok((
            std::mem::take(&mut self.out),
            std::mem::take(&mut self.fn_def),
        ))
    }

    /// The output type of a source type, under the arguments of the instance in hand.
    fn conc(&mut self, t: TyId) -> Result<TyId, MonoError> {
        if let Some(&done) = self.memo.get(&t) {
            return Ok(done);
        }
        let src = self.src;
        let out = match src.ty(t) {
            Ty::Int => self.out.intern(Ty::Int),
            Ty::Param { index } => *self
                .env
                .get(index as usize)
                .ok_or_else(|| bug("a type parameter has no argument"))?,
            Ty::Proj {
                trait_def,
                slot,
                of,
            } => self.conc_proj(trait_def, slot, of)?,
            Ty::Ref(mode, inner) => {
                // A chain of references is walked in turn, so a deep one does not deepen the stack.
                let mut modes = vec![mode];
                let mut base = inner;
                while let Ty::Ref(m, x) = src.ty(base) {
                    modes.push(m);
                    base = x;
                }
                let mut out = self.conc(base)?;
                for m in modes.into_iter().rev() {
                    out = self.out.intern(Ty::Ref(m, out));
                }
                out
            }
            Ty::Data(d) => {
                let id = self.nongeneric[d.ix()]
                    .ok_or_else(|| bug("a generic data type is used without arguments"))?;
                self.out.intern(Ty::Data(id))
            }
            Ty::Apply(..) => {
                let (head, args) = src.spine(t);
                let Ty::Data(d) = src.ty(head) else {
                    return Err(bug("an application has no data type at its head"));
                };
                let args = args
                    .into_iter()
                    .map(|a| self.conc(a))
                    .collect::<Result<Vec<_>, _>>()?;
                let id = self.data_instance(d, args)?;
                self.out.intern(Ty::Data(id))
            }
            Ty::Fn => self.out.intern(Ty::Fn),
        };
        self.memo.insert(t, out);
        Ok(out)
    }

    /// The output type of an associated type at a concrete type: the type the implementation for the
    /// head of `of` gives it, under the head's arguments. The implementation's type is read from the
    /// table lowering built with the core's `assoc_value`, and is converted in an environment of its
    /// own, so the memo of the instance in hand is set aside meanwhile.
    fn conc_proj(&mut self, trait_def: u32, slot: u32, of: TyId) -> Result<TyId, MonoError> {
        let src = self.src;
        let of = self.conc(of)?;
        // An instance of a generic data type is a data type of its own, whose arguments the output
        // records, so its head's implementation is read with them.
        let (head_core, args) = match self.out.ty(of) {
            Ty::Int => (self.core.int_head, Vec::new()),
            Ty::Data(d) => (
                self.core
                    .applied_head(self.core_of_data[d.ix()])
                    .map(|(def, _)| def),
                self.out.datas[d.ix()].args.clone(),
            ),
            _ => (None, Vec::new()),
        };
        let head_core =
            head_core.ok_or_else(|| bug("an associated type of a type with no data head"))?;
        let entry = src
            .assoc_values
            .get(&(trait_def, slot, head_core.index() as u32))
            .ok_or_else(|| bug("an associated type with no implementation"))?
            .clone();
        let env = iona_core::assoc_subst_env(entry.params, &entry.head_params, &args, || of);
        let saved_env = std::mem::replace(&mut self.env, env);
        let saved_memo = std::mem::take(&mut self.memo);
        let out = self.conc(entry.value);
        self.memo = saved_memo;
        self.env = saved_env;
        out
    }

    /// Counts one instance, and stops when the limit is passed.
    fn count_instance(&mut self) -> Result<(), MonoError> {
        self.count += 1;
        if self.count > self.limit {
            return Err(MonoError::TooMany {
                function: self.current,
                limit: self.limit,
            });
        }
        Ok(())
    }

    /// The output data type of an instance of a generic data type, made on its first use.
    fn data_instance(&mut self, d: DataId, args: Vec<TyId>) -> Result<DataId, MonoError> {
        if let Some(&id) = self.data_instances.get(&(d, args.clone())) {
            return Ok(id);
        }
        self.count_instance()?;
        let id = self.alloc_data(d, args.clone())?;
        self.data_instances.insert((d, args), id);
        Ok(id)
    }

    /// Allocates an output data type with its constructors, which are filled in later, and records
    /// its core type: the applied type of the core, which decides its capability.
    fn alloc_data(&mut self, d: DataId, args: Vec<TyId>) -> Result<DataId, MonoError> {
        let src = self.src;
        let source = &src.datas[d.ix()];
        let text = if args.is_empty() {
            src.name(source.name).to_owned()
        } else {
            let shown: Vec<String> = args.iter().map(|&a| self.out.show(a)).collect();
            format!("{}[{}]", src.name(source.name), shown.join(", "))
        };
        let name = self.out.sym(&text);
        let mut core = match self.origins.data[d.ix()] {
            DataOrigin::Def(def) => self.core.types.intern(CoreTy::Data(def)),
            DataOrigin::Union(index) => self.core.types.intern(CoreTy::Union(index)),
        };
        for &a in &args {
            let arg = self.core_of_out(a)?;
            core = self.core.types.intern(CoreTy::Apply(core, arg));
        }
        let id = DataId(self.out.datas.len() as u32);
        let start = self.out.ctors.len() as u32;
        for (tag, c) in source.ctors.ix().enumerate() {
            let ctor_name = self.out.sym(src.name(src.ctors[c].name));
            self.out.ctors.push(crate::model::Ctor {
                name: ctor_name,
                data: id,
                tag: tag as u32,
                fields: Range::default(),
            });
        }
        self.out.datas.push(Data {
            name,
            owned: false,
            strict: false,
            group: id,
            tag: false,
            ctors: Range {
                start,
                len: source.ctors.len,
            },
            lang: source.lang,
            args: args.clone(),
            param_names: Vec::new(),
        });
        self.core_of_data.push(core);
        self.data_queue.push((d, args, id));
        Ok(id)
    }

    /// The core type of an output type that is a type argument: `Int`, or a data type.
    fn core_of_out(&mut self, t: TyId) -> Result<CoreTypeId, MonoError> {
        match self.out.ty(t) {
            Ty::Int => Ok(self.core.types.intern(CoreTy::Int)),
            Ty::Data(d) => Ok(self.core_of_data[d.ix()]),
            Ty::Ref(mode, inner) => {
                let inner = self.core_of_out(inner)?;
                let mode = match mode {
                    crate::model::RefMode::View => iona_core::RefMode::View,
                    crate::model::RefMode::Mut => iona_core::RefMode::Mut,
                };
                Ok(self.core.types.intern(CoreTy::Ref(mode, inner)))
            }
            _ => Err(bug("a type argument is not a data type or Int")),
        }
    }

    /// Fills in the fields of an output data type: each constructor's fields, with the arguments
    /// substituted, in one run per constructor.
    fn fill_data(&mut self, d: DataId, args: Vec<TyId>, id: DataId) -> Result<(), MonoError> {
        let src = self.src;
        self.env = args;
        self.memo.clear();
        let source = &src.datas[d.ix()];
        for (k, c) in source.ctors.ix().enumerate() {
            let mut fields = Vec::new();
            for f in src.ctors[c].fields.ix() {
                let field = src.fields[f];
                let ty = self.conc(field.ty)?;
                let name = self.out.sym(src.name(field.name));
                fields.push(Field { name, ty });
            }
            let start = self.out.fields.len() as u32;
            let len = fields.len() as u32;
            self.out.fields.extend(fields);
            let ctor = self.out.datas[id.ix()].ctors.start as usize + k;
            self.out.ctors[ctor].fields = Range { start, len };
        }
        self.out.seal_data(id);
        Ok(())
    }

    /// The output function of an instance of a source function, made on its first use.
    fn fn_instance(
        &mut self,
        f: FnId,
        env: Vec<TyId>,
        wit: Vec<Witness>,
    ) -> Result<FnId, MonoError> {
        if let Some(&id) = self.fn_instances.get(&(f, env.clone(), wit.clone())) {
            return Ok(id);
        }
        // A function with no type parameters and no bounds is one instance, which is not a copy of anything.
        if !env.is_empty() || !wit.is_empty() {
            self.count_instance()?;
        }
        let src = self.src;
        let source = &src.fns[f.ix()];
        if env.len() != source.type_names.len() || wit.len() != source.witnesses as usize {
            return Err(bug(
                "a call gives a generic function the wrong number of type arguments or witnesses",
            ));
        }
        let text = if env.is_empty() {
            src.name(source.name).to_owned()
        } else {
            let shown: Vec<String> = env.iter().map(|&a| self.out.show(a)).collect();
            format!("{}[{}]", src.name(source.name), shown.join(", "))
        };
        let name = self.out.sym(&text);
        let ret = self.out.intern(Ty::Int);
        let ret_name = self.out.sym("_0");
        let id = FnId(self.out.fns.len() as u32);
        self.out.fns.push(Function::new(name, ret, ret_name));
        let global = GlobalId(self.out.globals.len() as u32);
        self.out.globals.push(Global {
            name,
            def: GlobalDef::Fn(id),
        });
        self.fn_global.push(global);
        self.fn_def.push(self.origins.func[f.ix()]);
        self.fn_instances.insert((f, env.clone(), wit.clone()), id);
        self.fn_queue.push((f, env, wit, id));
        Ok(id)
    }

    /// Copies a source function under its arguments: its locals' types, its calls and constructions,
    /// and the constructors its matches name, are rewritten; everything else is the source's.
    fn fill_fn(
        &mut self,
        f: FnId,
        env: Vec<TyId>,
        wit: Vec<Witness>,
        id: FnId,
    ) -> Result<(), MonoError> {
        let src = self.src;
        let source = &src.fns[f.ix()];
        self.current = Some(f);
        self.env = env.clone();
        self.wenv = wit;
        self.memo.clear();
        let mut func = source.clone();
        func.name = self.out.fns[id.ix()].name;
        func.type_names.clear();
        func.witnesses = 0;
        func.witness_pool.clear();
        func.type_args.clear();
        func.ret = self.conc(source.ret)?;
        for (l, local) in source.locals.iter().enumerate() {
            func.locals[l].ty = self.conc(local.ty)?;
        }
        for spec in &mut func.providers {
            let mut remapped = Vec::with_capacity(spec.methods.len());
            for &g in &spec.methods {
                remapped.push(self.call_global(g, Range::default(), Vec::new(), source)?);
            }
            spec.methods = remapped;
        }
        for i in 0..func.stmts.len() {
            match func.stmts[i] {
                Stmt::Assign {
                    dst,
                    rv: Rvalue::Call(g, targs, ops, wr),
                } => {
                    let wit = self.witnesses_of(wr, source)?;
                    let callee = self.call_global(g, targs, wit, source)?;
                    // A trait method whose implementation is an intrinsic is that intrinsic, which is not a
                    // function a tail call may name: the call is then an ordinary one.
                    if matches!(self.out.globals[callee.ix()].def, GlobalDef::Intrinsic(_))
                        && let Some(tail) = func.tail.get_mut(i)
                    {
                        *tail = false;
                    }
                    func.stmts[i] = Stmt::Assign {
                        dst,
                        rv: Rvalue::Call(callee, Range::default(), ops, Range::default()),
                    };
                }
                Stmt::Assign {
                    dst,
                    rv: Rvalue::MakeClosure(g, caps),
                } => {
                    let callee = self.call_global(g, Range::default(), Vec::new(), source)?;
                    func.stmts[i] = Stmt::Assign {
                        dst,
                        rv: Rvalue::MakeClosure(callee, caps),
                    };
                }
                // A widening's data types are non-generic, so they are the output's data types.
                Stmt::Assign {
                    dst,
                    rv: Rvalue::Widen(w),
                } => {
                    let from = self.nongeneric[w.from.ix()]
                        .ok_or_else(|| bug("a widening names a generic data type"))?;
                    let to = self.nongeneric[w.to.ix()]
                        .ok_or_else(|| bug("a widening names a generic data type"))?;
                    func.stmts[i] = Stmt::Assign {
                        dst,
                        rv: Rvalue::Widen(Widening { from, to, ..w }),
                    };
                }
                Stmt::Assign {
                    dst,
                    rv: Rvalue::Construct(c, targs, ops),
                } => {
                    let data = src.ctors[c.ix()].data;
                    let out_data = if src.datas[data.ix()].param_names.is_empty() {
                        self.nongeneric[data.ix()]
                            .ok_or_else(|| bug("a constructor names no data type"))?
                    } else {
                        let args = self.type_args(targs, source)?;
                        self.data_instance(data, args)?
                    };
                    let ctor = self.ctor_of(out_data, c);
                    func.stmts[i] = Stmt::Assign {
                        dst,
                        rv: Rvalue::Construct(ctor, Range::default(), ops),
                    };
                }
                _ => {}
            }
        }
        // The constructors of a match are those of its scrutinee's data type, which the output types
        // of the locals and fields give.
        for i in 0..func.stmts.len() {
            if let Stmt::Match { scrut, arms, .. } = func.stmts[i] {
                let range = arms.ix();
                if !func.arms[range.clone()]
                    .iter()
                    .any(|a| matches!(a.key, ArmKey::Ctor(_)))
                {
                    continue;
                }
                let data = self.scrutinee_data(&func, scrut)?;
                for k in range {
                    if let ArmKey::Ctor(c) = func.arms[k].key {
                        func.arms[k].key = ArmKey::Ctor(self.ctor_of(data, c));
                    }
                }
            }
        }
        func.spans = source.spans.clone();
        self.out.fns[id.ix()] = func;
        Ok(())
    }

    /// The output global of a call's callee: an intrinsic's copy, or the instance of the function.
    fn call_global(
        &mut self,
        g: GlobalId,
        targs: Range,
        wit: Vec<Witness>,
        caller: &Function,
    ) -> Result<GlobalId, MonoError> {
        let src = self.src;
        match src.globals[g.ix()].def {
            GlobalDef::Fn(f) => {
                let args = self.type_args(targs, caller)?;
                let id = self.fn_instance(f, args, wit)?;
                Ok(self.fn_global[id.ix()])
            }
            // The implementation the first witness names is chosen by the core, so this is a lookup of its
            // method at the trait method's slot, not a selection. The method is an instance of the
            // implementation's parameters, at the types the witness gives, with the witnesses of its bounds.
            GlobalDef::Method(slot) => {
                let Some(Witness::Impl { index, args, subs }) = wit.into_iter().next() else {
                    return Err(bug("a trait method is called with no implementation"));
                };
                let method = *src.impls[index as usize]
                    .methods
                    .get(slot as usize)
                    .ok_or_else(|| bug("an implementation lacks a method of its trait"))?;
                // A method without a body is the intrinsic of its name: the call is the intrinsic itself.
                if let GlobalDef::Intrinsic(_) = src.globals[method.ix()].def {
                    return self.global_map[method.ix()]
                        .ok_or_else(|| bug("an intrinsic has no global"));
                }
                let GlobalDef::Fn(f) = src.globals[method.ix()].def else {
                    return Err(bug("an implementation's method is not a function"));
                };
                if !src.impls[index as usize].defaulted[slot as usize] {
                    let id = self.fn_instance(f, args, subs)?;
                    return Ok(self.fn_global[id.ix()]);
                }
                // A default method is a function of `Self`, at the implementation's type. Its evidence is
                // the implementation itself, then the implementation's evidence for each supertrait.
                let self_ty = self.impl_self(index as usize, &args)?;
                let mut evidence = self.supers_of(index as usize, &args, &subs)?;
                evidence.insert(0, Witness::Impl { index, args, subs });
                let id = self.fn_instance(f, vec![self_ty], evidence)?;
                Ok(self.fn_global[id.ix()])
            }
            GlobalDef::Intrinsic(i) => {
                if src.is_generic_intrinsic(&src.intrinsics[i as usize]) {
                    let args = self.type_args(targs, caller)?;
                    return self.intrinsic_instance(g, i, args);
                }
                self.global_map[g.ix()].ok_or_else(|| bug("an intrinsic has no global"))
            }
            GlobalDef::Undefined => Err(bug("a call names a global that is not defined")),
        }
    }

    /// The output global of an instance of a generic intrinsic, at the output types `args`. The
    /// instance is made once per arguments: its parameter and result types are the intrinsic's, with
    /// the type parameters replaced by the arguments.
    fn intrinsic_instance(
        &mut self,
        g: GlobalId,
        i: u32,
        args: Vec<TyId>,
    ) -> Result<GlobalId, MonoError> {
        if let Some(&id) = self.intrinsic_instances.get(&(i, args.clone())) {
            return Ok(id);
        }
        let src = self.src;
        let source = &src.intrinsics[i as usize];
        // The instance's types are converted under its own arguments, and the caller's are restored.
        let saved_env = std::mem::replace(&mut self.env, args.clone());
        let saved_memo = std::mem::take(&mut self.memo);
        let converted = (|| -> Result<(Vec<TyId>, TyId), MonoError> {
            let params = source
                .params
                .iter()
                .map(|&t| self.conc(t))
                .collect::<Result<Vec<_>, _>>()?;
            let ret = self.conc(source.ret)?;
            Ok((params, ret))
        })();
        self.env = saved_env;
        self.memo = saved_memo;
        let (params, ret) = converted?;
        let out_i = self.out.push_intrinsic(source.prim, params, ret);
        let name = self.out.sym(src.name(src.globals[g.ix()].name));
        let id = GlobalId(self.out.globals.len() as u32);
        self.out.globals.push(Global {
            name,
            def: GlobalDef::Intrinsic(out_i),
        });
        self.intrinsic_instances.insert((i, args), id);
        Ok(id)
    }

    /// The output types of a node's type arguments, under the instance in hand. The arguments are
    /// read from the caller's own array, and converted with the caller's own types.
    fn type_args(&mut self, targs: Range, caller: &Function) -> Result<Vec<TyId>, MonoError> {
        let mut out = Vec::with_capacity(targs.count());
        for &t in &caller.type_args[targs.ix()] {
            out.push(self.conc(t)?);
        }
        Ok(out)
    }

    /// The output constructor for a source constructor of an output data type: the constructors of
    /// an output data type are a run in tag order.
    fn ctor_of(&self, data: DataId, c: crate::model::CtorId) -> crate::model::CtorId {
        let tag = self.src.ctors[c.ix()].tag;
        crate::model::CtorId(self.out.datas[data.ix()].ctors.start + tag)
    }

    /// The output data type a match's scrutinee has: the type of its place, through a reference, with
    /// the field steps followed.
    fn scrutinee_data(
        &self,
        func: &Function,
        scrut: crate::model::Place,
    ) -> Result<DataId, MonoError> {
        let mut t = func.locals[scrut.local.ix()].ty;
        if scrut.deref {
            let Ty::Ref(_, inner) = self.out.ty(t) else {
                return Err(bug("a reference place is not a reference"));
            };
            t = inner;
        }
        for &step in func.steps_of(&scrut) {
            let Ty::Data(d) = self.out.ty(t) else {
                return Err(bug("a field step leaves a non-data type"));
            };
            let ctor = self.out.datas[d.ix()].ctors.start as usize;
            let field = self.out.ctors[ctor].fields;
            t = self.out.fields[field.start as usize + step as usize].ty;
        }
        if let Ty::Ref(_, inner) = self.out.ty(t) {
            t = inner;
        }
        match self.out.ty(t) {
            Ty::Data(d) => Ok(d),
            _ => Err(bug("a match scrutinee is not a data type")),
        }
    }

    /// The recursive groups of the output: the strongly connected components of its field graph,
    /// with each data type's group its representative.
    fn groups(&mut self) {
        let n = self.out.datas.len();
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (d, edge) in edges.iter_mut().enumerate() {
            let ctors = self.out.datas[d].ctors;
            for c in ctors.ix() {
                let fields = self.out.ctors[c].fields;
                for f in fields.ix() {
                    let mut ty = self.out.fields[f].ty;
                    loop {
                        match self.out.ty(ty) {
                            Ty::Data(e) => {
                                edge.push(e.ix());
                                break;
                            }
                            Ty::Ref(_, inner) => ty = inner,
                            _ => break,
                        }
                    }
                }
            }
        }
        let group = capability::components(&edges);
        for (d, &rep) in group.iter().enumerate() {
            self.out.datas[d].group = DataId(rep as u32);
        }
    }
}

impl Mono<'_> {
    /// The witnesses of a call in the instance in hand: the caller's own witnesses for a witness it
    /// takes from its bounds, and the implementations the core chose for the others.
    fn witnesses_of(&mut self, range: Range, caller: &Function) -> Result<Vec<Witness>, MonoError> {
        let mut out = Vec::with_capacity(range.count());
        for witness in &caller.witness_pool[range.ix()] {
            out.push(self.witness_in(witness)?);
        }
        Ok(out)
    }

    /// The output type of an implementation's head at the implementation's arguments.
    fn impl_self(&mut self, index: usize, args: &[TyId]) -> Result<TyId, MonoError> {
        let head = self.src.impls[index].head;
        let id = if args.is_empty() {
            self.nongeneric[head.ix()].ok_or_else(|| bug("an implementation's type is generic"))?
        } else {
            self.data_instance(head, args.to_vec())?
        };
        Ok(self.out.intern(Ty::Data(id)))
    }

    /// The witnesses of an implementation's supertraits, under its arguments and its bounds' witnesses.
    /// The arguments and witnesses are the output's, so they are the instance's own: the implementation's
    /// source witnesses are converted with them in place of the caller's.
    fn supers_of(
        &mut self,
        index: usize,
        args: &[TyId],
        subs: &[Witness],
    ) -> Result<Vec<Witness>, MonoError> {
        let src = self.src;
        let saved_env = std::mem::replace(&mut self.env, args.to_vec());
        let saved_wenv = std::mem::replace(&mut self.wenv, subs.to_vec());
        let saved_memo = std::mem::take(&mut self.memo);
        let mut out = Vec::with_capacity(src.impls[index].supers.len());
        let mut result = Ok(());
        for witness in &src.impls[index].supers {
            match self.witness_in(witness) {
                Ok(w) => out.push(w),
                Err(e) => {
                    result = Err(e);
                    break;
                }
            }
        }
        self.env = saved_env;
        self.wenv = saved_wenv;
        self.memo = saved_memo;
        result.map(|()| out)
    }

    /// One witness of the caller's source, in the instance in hand: a bound is the caller's own
    /// witness, and an implementation's types and bounds are converted under the instance.
    fn witness_in(&mut self, witness: &Witness) -> Result<Witness, MonoError> {
        Ok(match witness {
            Witness::Param(k) => self
                .wenv
                .get(*k as usize)
                .cloned()
                .ok_or_else(|| bug("a witness names no bound of its instance"))?,
            Witness::Impl { index, args, subs } => {
                let mut tys = Vec::with_capacity(args.len());
                for &arg in args {
                    tys.push(self.conc(arg)?);
                }
                let mut inner = Vec::with_capacity(subs.len());
                for sub in subs {
                    inner.push(self.witness_in(sub)?);
                }
                Witness::Impl {
                    index: *index,
                    args: tys,
                    subs: inner,
                }
            }
        })
    }
}
