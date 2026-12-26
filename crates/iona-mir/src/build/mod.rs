//! Building MIR from SIR: the representation of each type, the layouts of heap objects, the
//! generated glue (copy and drop per heap type), and the lowering of each function.
//!
//! The representation is decided here, once per type. An integer, a reference and a data type
//! whose constructors all have no fields are words (`i64`, with a reference a `ptr`). Every other
//! data value is a heap object of one word per field, with the constructor's tag in word 0, and it
//! is moved as a pointer. Flattening small values is a later optimization.
//!
//! Copy and drop are generated per heap type. A drop frees the object after dropping its fields,
//! and a copy builds the object and fills its fields. The last field of a constructor that has the
//! type itself (the spine of a list) is iterated in a loop, not recursed into, so a long list
//! takes constant frame space. The frames of the glue are therefore bounded by the nesting of
//! fields that are not spine, not by the length of a list.
//!
//! The builder takes SIR that has been verified. It assumes the verifier's rules and reports only
//! what it cannot lower, such as an intrinsic that is not in the prelude.

mod emit;
mod func;
mod glue;

use std::collections::HashMap;

use crate::model::{
    CtorDesc, DescTy, Entry, FieldDesc, FuncId, Function, Layout, LayoutId, Module as Mir, Span,
    SpanId, Sym, Ty, TypeDesc, TypeDescId,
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
pub fn repr(m: &sir::Module, ty: sir::TyId) -> Ty {
    match m.ty(ty) {
        sir::Ty::Int => Ty::I64,
        sir::Ty::Ref(..) => Ty::Ptr,
        sir::Ty::Data(d) => {
            if m.is_tag_type(d) {
                Ty::I64
            } else {
                Ty::Ptr
            }
        }
    }
}

/// Whether a type is a heap object: a data type with a field in some constructor.
pub fn is_heap(m: &sir::Module, ty: sir::TyId) -> bool {
    m.is_heap(ty)
}

pub use crate::layout::field_offset;

/// The index of a constructor's spine field: its last field of the data type itself, if any.
pub fn spine(m: &sir::Module, ctor: sir::CtorId) -> Option<usize> {
    let data = m.ctors[ctor.ix()].data;
    m.fields_of(ctor)
        .iter()
        .rposition(|f| m.ty(f.ty) == sir::Ty::Data(data))
}

/// The glue of one heap type: its functions and the layouts of its constructors.
#[derive(Clone, Copy, Debug)]
pub struct GlueOf {
    pub drop: FuncId,
    pub copy: FuncId,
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
        sir::Ty::Data(d) => DescTy::Data(TypeDescId(d.0)),
    }
}

/// Builds a verified SIR module into MIR.
pub fn build(src: &sir::Module) -> Result<Mir, BuildError> {
    let mut cx = Ctx {
        sir: src,
        symbols: vec![String::new()],
        symbol_ids: HashMap::new(),
        layouts: Vec::new(),
        ctor_layout: vec![None; src.ctors.len()],
        glue: vec![None; src.datas.len()],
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

    // Function ids: the SIR functions first, then three glue functions per heap type.
    let n = src.fns.len() as u32;
    let mut next = n;
    for (d, data) in src.datas.iter().enumerate() {
        let _ = data;
        if src.is_tag_type(sir::DataId(d as u32)) {
            continue;
        }
        cx.glue[d] = Some(GlueOf {
            drop: FuncId(next),
            copy: FuncId(next + 1),
            copy_into: FuncId(next + 2),
        });
        next += 3;
    }

    let mut functions: Vec<Function> = Vec::with_capacity(next as usize);
    for func in &src.fns {
        functions.push(func::lower(&mut cx, func)?);
    }
    for (d, glue_ids) in cx.glue.clone().iter().enumerate() {
        if let Some(g) = glue_ids {
            let data = sir::DataId(d as u32);
            functions.push(glue::drop_fn(&mut cx, data));
            functions.push(glue::copy_fn(&mut cx, data, g.copy_into));
            functions.push(glue::copy_into_fn(&mut cx, data));
        }
    }
    debug_assert_eq!(functions.len() as u32, next);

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
        intrinsics: Vec::new(),
        functions,
        entries,
    })
}
