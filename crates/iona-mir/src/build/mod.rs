//! Building MIR from SIR: the representation of each type, the layouts of heap objects, the
//! generated glue (copy and drop per heap type), and the lowering of each function.
//!
//! The representation is decided here, once per type. An integer, a reference and a data type
//! whose constructors all have no fields are words (`i64`, with a reference a `ptr`). Every other
//! data value is a heap object of one word per field, with the constructor's tag in word 0, and it
//! is moved as a pointer. Flattening small values is a later optimization.
//!
//! Copy and drop are generated per heap type. A drop frees the object after dropping its fields,
//! and a copy builds the object and fills its fields. The heap fields of the type's recursive
//! group are walked by a loop, and the others are called, so the frames of the glue are bounded by
//! the nesting of groups, which form a DAG, and not by the depth of a value. See the glue module.
//!
//! The builder takes SIR that has been verified. It assumes the verifier's rules and reports only
//! what it cannot lower, such as an intrinsic that is not in the prelude.

mod emit;
mod func;
mod glue;

use std::collections::HashMap;

use crate::model::{
    CtorDesc, DescTy, Entry, FieldDesc, FuncId, Function, Layout, LayoutId, Module as Mir, Span,
    SpanId, Sym, Ty, TypeDesc, Width,
};
use iona_sir as sir;

/// An error in building: the SIR uses something the builder does not lower.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildError {
    pub message: String,
}

impl std::fmt::Display for BuildError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for BuildError {}

/// The representation of a type: a word, or a pointer.
/// The width in bytes of one element of a buffer of `elem`: a byte takes one byte, and every other
/// element a word.
pub fn elem_width(m: &sir::Module, elem: sir::TyId) -> u32 {
    if m.is_byte(elem) { 1 } else { 8 }
}

/// The width a load or store of a value of type `ty` takes in memory: a byte is one byte wide, and
/// every other value a word.
pub fn access_width(m: &sir::Module, ty: sir::TyId) -> Width {
    if m.is_byte(ty) { Width::U8 } else { Width::W64 }
}

pub fn repr(m: &sir::Module, ty: sir::TyId) -> Ty {
    match m.ty(ty) {
        sir::Ty::Int => Ty::I64,
        sir::Ty::Ref(..) => Ty::Ptr,
        sir::Ty::Data(d) => {
            // A buffer is a heap object, whatever its elements: it never reads as a tag.
            if m.is_buffer(d) {
                Ty::Ptr
            } else if m.is_tag_type(d) {
                Ty::I64
            } else {
                Ty::Ptr
            }
        }
        sir::Ty::Param { .. } | sir::Ty::Proj { .. } | sir::Ty::Apply(..) => {
            unreachable!("the back end sees no type parameter: build checks the module first")
        }
    }
}

/// Whether a type is a view of an `Int`. A view is a pointer to its place like any other, except
/// where an intrinsic takes the `Int` it views: the intrinsic reads the place's value.
pub fn is_int_view(m: &sir::Module, ty: sir::TyId) -> bool {
    match m.ty(ty) {
        sir::Ty::Ref(mode, target) => {
            mode == sir::RefMode::View && matches!(m.ty(target), sir::Ty::Int)
        }
        _ => false,
    }
}

/// Whether argument `arg` of intrinsic `id` is a view of an `Int` that is read at the call.
/// Shared by `plan` and call lowering so the rule is decided in one place.
pub(crate) fn is_intrinsic_int_view_param(m: &sir::Module, id: u32, arg: usize) -> bool {
    m.intrinsics[id as usize]
        .params
        .get(arg)
        .is_some_and(|&ty| is_int_view(m, ty))
}

/// Whether a type is a heap object: a data type with a field in some constructor.
pub fn is_heap(m: &sir::Module, ty: sir::TyId) -> bool {
    m.is_heap(ty)
}

pub use crate::layout::field_offset;

/// The layout of a heap-allocated slice header: the buffer's object, the first slot it views, and
/// the number of slots. A reference to a slice is a pointer to its header.
pub const SLICE_BUFFER: u32 = 0;
pub const SLICE_START: u32 = 8;
pub const SLICE_LEN: u32 = 16;

/// The glue of one heap type: its functions.
#[derive(Clone, Copy, Debug)]
pub struct GlueOf {
    pub drop: FuncId,
    pub copy: FuncId,
    pub copy_into: FuncId,
    /// The drop of a frozen buffer's, buffer's, or slice header's object, run by the count when
    /// its last copy goes.
    pub object_drop: Option<FuncId>,
    /// For a slice header, the drop of the backing buffer's elements when its count hits zero.
    pub buf_object_drop: Option<FuncId>,
}

/// The loops of a recursive group of more than one type, shared by its members.
#[derive(Clone, Copy, Debug)]
pub struct SharedOf {
    pub drop: FuncId,
    pub copy_into: FuncId,
}

/// What every function's lowering reads: the SIR module, the symbols, the layouts and the glue.
pub struct Ctx<'a> {
    pub sir: &'a sir::Module,
    pub symbols: Vec<String>,
    symbol_ids: HashMap<String, Sym>,
    pub layouts: Vec<Layout>,
    /// The layout of each constructor of a heap type, by constructor id.
    pub ctor_layout: Vec<Option<LayoutId>>,
    /// The glue of each heap type, by data type id.
    pub glue: Vec<Option<GlueOf>>,
    /// The runtime intrinsics the functions call, each once per name and signature.
    pub intrinsics: Vec<crate::model::IntrinsicDecl>,
    /// The members of each recursive group, by the representative's id, in SIR order.
    pub members: Vec<Vec<sir::DataId>>,
    /// The position of each data type among the members of its group, by data type id.
    pub position: Vec<usize>,
    /// The shared loops of each group of more than one type, by the representative's id.
    pub shared: Vec<Option<SharedOf>>,
    /// The layout of a worklist cell of a drop: its kind, the object and the rest of the stack.
    pub drop_cell: LayoutId,
    /// The layout of a worklist cell of a copy: its kind, the source, the hole and the rest.
    pub copy_cell: LayoutId,
    /// The layout of a heap-allocated slice header: backing buffer pointer, start, and length.
    pub slice_header: LayoutId,
    /// The module's source spans, and the id of each distinct span taken from SIR.
    pub spans: Vec<Span>,
    span_ids: HashMap<(Sym, u32, u32), SpanId>,
}

impl<'a> Ctx<'a> {
    /// The MIR span of a SIR span, interned: equal spans share one entry.
    pub fn span_of(&mut self, span: iona_sir::Span) -> SpanId {
        let sir = self.sir;
        let file = self.sym(sir.name(span.file));
        let key = (file, span.start, span.end);
        if let Some(&id) = self.span_ids.get(&key) {
            return id;
        }
        self.spans.push(Span {
            file,
            start: span.start,
            end: span.end,
        });
        let id = SpanId(self.spans.len() as u32 - 1);
        self.span_ids.insert(key, id);
        id
    }

    /// A symbol for a name that is unique by construction, such as a block's: no table lookup.
    pub fn fresh(&mut self, text: String) -> Sym {
        let s = Sym(self.symbols.len() as u32);
        self.symbols.push(text);
        s
    }

    /// The runtime intrinsic with this name and signature, declared on first use.
    pub fn intrinsic(
        &mut self,
        name: &str,
        params: &[Ty],
        results: &[Ty],
    ) -> crate::model::IntrinsicId {
        let name = self.sym(name);
        let found = self
            .intrinsics
            .iter()
            .position(|d| d.name == name && d.params == params && d.results == results);
        let index = found.unwrap_or_else(|| {
            self.intrinsics.push(crate::model::IntrinsicDecl {
                name,
                params: params.to_vec(),
                results: results.to_vec(),
            });
            self.intrinsics.len() - 1
        });
        crate::model::IntrinsicId(index as u32)
    }

    pub fn sym(&mut self, text: &str) -> Sym {
        if let Some(&s) = self.symbol_ids.get(text) {
            return s;
        }
        let s = Sym(self.symbols.len() as u32);
        self.symbols.push(text.to_owned());
        self.symbol_ids.insert(text.to_owned(), s);
        s
    }
}

/// The type of a SIR type, as the printer needs it.
fn desc_ty(m: &sir::Module, ty: sir::TyId) -> DescTy {
    match m.ty(ty) {
        sir::Ty::Int => DescTy::Int,
        sir::Ty::Ref(..) => DescTy::Ref,
        // A byte is a word of 8 bits: it is printed as the integer it holds.
        sir::Ty::Data(d) if m.is_byte_data(d) => DescTy::Int,
        // A string is printed as its text, not as the record that holds its bytes.
        sir::Ty::Data(d) if m.is_string_data(d) => DescTy::Str,
        // A frozen buffer is a counted object, released by the printer, not a constructor's record.
        sir::Ty::Data(d) if m.is_frozen(d) => DescTy::Frozen,
        sir::Ty::Data(d) => DescTy::Data(d.0),
        sir::Ty::Param { .. } | sir::Ty::Proj { .. } | sir::Ty::Apply(..) => {
            unreachable!("the back end sees no type parameter: build checks the module first")
        }
    }
}

/// Builds a verified SIR module into MIR.
pub fn build(src: &sir::Module) -> Result<Mir, BuildError> {
    if let Some(what) = generic_form(src) {
        return Err(BuildError {
            message: format!("generic code reached the back end: {what}"),
        });
    }
    let mut cx = Ctx {
        sir: src,
        symbols: vec![String::new()],
        symbol_ids: HashMap::new(),
        layouts: Vec::new(),
        ctor_layout: vec![None; src.ctors.len()],
        glue: vec![None; src.datas.len()],
        intrinsics: Vec::new(),
        members: vec![Vec::new(); src.datas.len()],
        position: vec![0; src.datas.len()],
        shared: vec![None; src.datas.len()],
        drop_cell: LayoutId(0),
        copy_cell: LayoutId(0),
        slice_header: LayoutId(0),
        spans: Vec::new(),
        span_ids: HashMap::new(),
    };
    cx.symbol_ids.insert(String::new(), Sym(0));

    // Layouts: one per constructor of a heap type. The pointer words are the heap fields.
    for (d, data) in src.datas.iter().enumerate() {
        if src.is_tag_type(sir::DataId(d as u32)) {
            continue;
        }
        for ci in data.ctors.ix() {
            let ctor = src.ctors[ci];
            let mut pointers = Vec::new();
            for (k, field) in src.fields_of(sir::CtorId(ci as u32)).iter().enumerate() {
                if is_heap(src, field.ty) {
                    pointers.push(field_offset(k));
                }
            }
            let name = format!("{}.{}", src.name(data.name), src.name(ctor.name));
            let name = cx.sym(&name);
            let size = 8 * (ctor.fields.len + 1);
            cx.layouts.push(Layout {
                name,
                size,
                align: 8,
                pointers,
            });
            cx.ctor_layout[ci] = Some(LayoutId(cx.layouts.len() as u32 - 1));
        }
    }
    // The worklist cells of the glue: the kind is the tag word, then the pointers.
    let cell = |cx: &mut Ctx<'_>, name: &str, words: u32, pointers: Vec<u32>| {
        let name = cx.sym(name);
        cx.layouts.push(Layout {
            name,
            size: 8 * words,
            align: 8,
            pointers,
        });
        LayoutId(cx.layouts.len() as u32 - 1)
    };
    cx.drop_cell = cell(
        &mut cx,
        "glue.drop_cell",
        3,
        vec![field_offset(0), field_offset(1)],
    );
    cx.copy_cell = cell(
        &mut cx,
        "glue.copy_cell",
        4,
        vec![field_offset(0), field_offset(1), field_offset(2)],
    );
    cx.slice_header = cell(&mut cx, "slice.header", 3, vec![SLICE_BUFFER]);

    // The type table: each data type in SIR order, with its constructors in tag order. A
    // constructor's layout is the one decided above, so a tag type has none.
    let mut types = Vec::with_capacity(src.datas.len());
    for data in &src.datas {
        let mut constructors = Vec::with_capacity(data.ctors.count());
        for ci in data.ctors.ix() {
            let ctor = src.ctors[ci];
            let fields = src
                .fields_of(sir::CtorId(ci as u32))
                .iter()
                .map(|field| FieldDesc {
                    name: cx.sym(src.name(field.name)),
                    ty: desc_ty(src, field.ty),
                })
                .collect();
            constructors.push(CtorDesc {
                name: cx.sym(src.name(ctor.name)),
                layout: cx.ctor_layout[ci],
                fields,
            });
        }
        let name = cx.sym(src.name(data.name));
        types.push(TypeDesc { name, constructors });
    }

    // The groups: each heap type's position among the members of its group.
    for (d, _) in src.datas.iter().enumerate() {
        if src.is_tag_type(sir::DataId(d as u32)) {
            continue;
        }
        let group = src.datas[d].group.ix();
        cx.position[d] = cx.members[group].len();
        cx.members[group].push(sir::DataId(d as u32));
    }

    // Function ids: the SIR functions first, then the glue of each heap type (three functions),
    // then the shared loops of each group of more than one type (two functions).
    let n = src.fns.len() as u32;
    let mut next = n;
    let mut elem_drop_fn: HashMap<sir::TyId, FuncId> = HashMap::new();
    for (d, _) in src.datas.iter().enumerate() {
        if src.is_tag_type(sir::DataId(d as u32)) {
            continue;
        }
        let data_id = sir::DataId(d as u32);
        cx.glue[d] = Some(GlueOf {
            drop: FuncId(next),
            copy: FuncId(next + 1),
            copy_into: FuncId(next + 2),
            object_drop: None,
            buf_object_drop: None,
        });
        next += 3;
        if src.is_buffer(data_id) || src.is_frozen(data_id) {
            let id = FuncId(next);
            next += 1;
            cx.glue[d].as_mut().expect("just set").object_drop = Some(id);
            if let Some(elem) = src.data_element(data_id) {
                elem_drop_fn.entry(elem).or_insert(id);
            }
        }
    }
    for (d, _) in src.datas.iter().enumerate() {
        let data_id = sir::DataId(d as u32);
        if !src.is_slice(data_id) || src.is_tag_type(data_id) {
            continue;
        }
        let object_drop = FuncId(next);
        next += 1;
        let elem = src.data_element(data_id);
        let buf_object_drop = match elem.and_then(|e| elem_drop_fn.get(&e).copied()) {
            Some(existing) => existing,
            None => {
                let id = FuncId(next);
                next += 1;
                if let Some(e) = elem {
                    elem_drop_fn.insert(e, id);
                }
                id
            }
        };
        let g = cx.glue[d].as_mut().expect("slice glue initialized");
        g.object_drop = Some(object_drop);
        g.buf_object_drop = Some(buf_object_drop);
    }
    for g in 0..src.datas.len() {
        if cx.members[g].len() > 1 {
            cx.shared[g] = Some(SharedOf {
                drop: FuncId(next),
                copy_into: FuncId(next + 1),
            });
            next += 2;
        }
    }

    let mut bodies: Vec<Option<Function>> = (0..next).map(|_| None).collect();
    for (i, func) in src.fns.iter().enumerate() {
        bodies[i] = Some(func::lower(&mut cx, func)?);
    }
    for (d, glue_ids) in cx.glue.clone().iter().enumerate() {
        let Some(g) = glue_ids else { continue };
        let data = sir::DataId(d as u32);
        let rep = src.datas[d].group.ix();
        let tname = glue::glue_name(&cx, data, "drop");
        let cname = glue::glue_name(&cx, data, "copy_into");
        if src.is_buffer(data) {
            // A buffer is reference-counted so first-class slices can retain it; its copy is
            // still unreachable since owned buffers are moved or cloned by CoW.
            let object_drop = g.object_drop.expect("buffer has object_drop");
            let oname = glue::glue_name(&cx, data, "object_drop");
            bodies[object_drop.0 as usize] = Some(glue::frozen_object_drop(&mut cx, data, &oname));
            bodies[g.drop.0 as usize] = Some(glue::frozen_drop(&mut cx, object_drop, &tname));
            bodies[g.copy_into.0 as usize] = Some(glue::unreachable_copy(&mut cx, &cname));
        } else if src.is_slice(data) {
            // A slice header is heap-allocated and reference-counted: dropping it releases its
            // backing buffer (reusing Buf[T]/Frozen[T]'s element drop when present), and copying
            // it retains the header.
            let object_drop = g.object_drop.expect("slice has object_drop");
            let buf_object_drop = g.buf_object_drop.expect("slice has buf_object_drop");
            let oname = glue::glue_name(&cx, data, "object_drop");
            if bodies[buf_object_drop.0 as usize].is_none() {
                let bname = glue::glue_name(&cx, data, "buf_object_drop");
                bodies[buf_object_drop.0 as usize] =
                    Some(glue::frozen_object_drop(&mut cx, data, &bname));
            }
            bodies[object_drop.0 as usize] =
                Some(glue::slice_object_drop(&mut cx, buf_object_drop, &oname));
            bodies[g.drop.0 as usize] = Some(glue::frozen_drop(&mut cx, object_drop, &tname));
            bodies[g.copy_into.0 as usize] = Some(glue::frozen_copy_into(&mut cx, &cname));
        } else if let Some(object_drop) = g.object_drop {
            // A frozen buffer is counted: a copy retains the object, and a drop releases it, so the
            // object's own drop runs once, when the last copy goes.
            let oname = glue::glue_name(&cx, data, "object_drop");
            bodies[object_drop.0 as usize] = Some(glue::frozen_object_drop(&mut cx, data, &oname));
            bodies[g.drop.0 as usize] = Some(glue::frozen_drop(&mut cx, object_drop, &tname));
            bodies[g.copy_into.0 as usize] = Some(glue::frozen_copy_into(&mut cx, &cname));
        } else if cx.members[rep].len() > 1 {
            let shared = cx.shared[rep].expect("a group of several types has shared loops");
            bodies[g.drop.0 as usize] = Some(glue::drop_wrap(&mut cx, data, shared.drop, &tname));
            bodies[g.copy_into.0 as usize] = Some(glue::copy_into_wrap(
                &mut cx,
                data,
                shared.copy_into,
                &cname,
            ));
        } else {
            bodies[g.drop.0 as usize] = Some(glue::drop_loop(&mut cx, &[data], &tname));
            bodies[g.copy_into.0 as usize] = Some(glue::copy_loop(&mut cx, &[data], &cname));
        }
        let copy_name = glue::glue_name(&cx, data, "copy");
        bodies[g.copy.0 as usize] = Some(glue::copy_fn(&mut cx, g.copy_into, &copy_name));
    }
    for (rep, shared) in cx.shared.clone().iter().enumerate() {
        let Some(shared) = shared else { continue };
        let members = cx.members[rep].clone();
        let rname = src.name(src.datas[rep].name).to_owned();
        let dname = format!("{rname}.drop_group");
        let cname = format!("{rname}.copy_into_group");
        bodies[shared.drop.0 as usize] = Some(glue::drop_loop(&mut cx, &members, &dname));
        bodies[shared.copy_into.0 as usize] = Some(glue::copy_loop(&mut cx, &members, &cname));
    }
    let functions: Vec<Function> = bodies
        .into_iter()
        .map(|f| f.expect("every function id has a body"))
        .collect();

    let mut entries = Vec::new();
    for (i, func) in src.fns.iter().enumerate() {
        let name = cx.sym(src.name(func.name));
        entries.push(Entry {
            name,
            function: FuncId(i as u32),
            result: Some(desc_ty(src, func.ret)),
        });
    }
    Ok(Mir {
        name: "sir".to_owned(),
        symbols: cx.symbols,
        spans: cx.spans,
        layouts: cx.layouts,
        types,
        intrinsics: cx.intrinsics,
        functions,
        entries,
    })
}

/// The first generic form in a module, if there is one: monomorphization removes them all before
/// the back end, and a module that still has one is a compiler bug.
fn generic_form(m: &sir::Module) -> Option<&'static str> {
    if m.datas.iter().any(|d| !d.param_names.is_empty()) {
        return Some("a generic data type");
    }
    if m.fns
        .iter()
        .any(|f| !f.type_names.is_empty() || !f.type_args.is_empty())
    {
        return Some("a generic function or call");
    }
    if m.types
        .iter()
        .any(|t| matches!(t, sir::Ty::Param { .. } | sir::Ty::Apply(..)))
    {
        return Some("a type parameter or an application");
    }
    None
}
