//! Top-level declarations: names, signatures and the three passes over them.

use std::collections::HashMap;

use iona_base::{Code, Diagnostic, Span};

use super::expr::{self, Stop};

use super::{Names, Read};

use crate::ids::{DefId, TypeId};

use crate::intrinsic::Primitive;

use crate::lang::Lang;

use crate::program::{Body, Def, DefKind, Named, Program};

use crate::sexp::Tree;

use crate::types::{RefMode, Ty};

mod signature;

use signature::*;

/// The context of a declaration: its file, the names, the program being built and the sink for
/// diagnostics.
pub(super) struct Ctx<'t, 'a> {
    pub tree: &'t Tree<'a>,
    pub program: &'t mut Program,
    pub diags: &'t mut Vec<Diagnostic>,
}

/// The index of the prelude among the files read: its tree comes first.
const PRELUDE_FILE: usize = 0;

/// A top-level declaration that was declared, with the definition it created.
struct Item {
    tree: usize,
    node: u32,
    def: DefId,
}

/// Reads every declaration. `all_parsed` is false when a file had a syntax error and was not
/// read at all; a `main` it may have held is then not reported as missing.
pub(super) fn read_all(trees: &[Tree<'_>], all_parsed: bool, out: &mut Read) {
    let mut names = Names::default();
    let mut stopped = vec![false; trees.len()];
    let mut items = Vec::new();
    let program = &mut out.program;
    let diags = &mut out.diagnostics;

    // Pass 1: declare every top-level name, and the lang items.
    for (file, tree) in trees.iter().enumerate() {
        for &node in tree.children(0) {
            let mut ctx = Ctx {
                tree,
                program,
                diags,
            };
            match declare(&mut ctx, &mut names, node, file, &mut items) {
                Ok(()) => {}
                Err(Stop) => {
                    stopped[file] = true;
                    break;
                }
            }
        }
    }
    // Every role must be marked by the prelude. Without them the bodies cannot be checked.
    let mut lang_ok = match trees.first() {
        Some(prelude) => check_lang_roles_marked(program, diags, prelude.span(0)),
        None => false,
    };

    // Pass 2: resolve every signature and data field.
    for item in &items {
        if stopped[item.tree] {
            continue;
        }
        let mut ctx = Ctx {
            tree: &trees[item.tree],
            program,
            diags,
        };
        if signature(&mut ctx, &names, item).is_err() {
            stopped[item.tree] = true;
        }
    }
    // A lang item's shape depends on its fields, which pass 2 resolves.
    lang_ok &= check_lang_shapes(program, diags);
    if !lang_ok {
        return;
    }

    // Pass 3: check every body.
    for item in &items {
        if stopped[item.tree] {
            continue;
        }
        let mut ctx = Ctx {
            tree: &trees[item.tree],
            program,
            diags,
        };
        if body(&mut ctx, &names, item).is_err() {
            stopped[item.tree] = true;
        }
    }

    // The entry point. A file that was stopped may have held it, so it is not looked for then.
    if !all_parsed || stopped.iter().any(|&s| s) {
        return;
    }
    // The signature of `main` is inference's to check, as it is for a surface program.
    match names.values.get("main") {
        None => diags.push(crate::call::main_missing()),
        Some(&main) => {
            program.entry_main = Some(main);
            if let DefKind::Fn { params, .. } = &program.defs[main.index()].kind
                && params.is_empty()
            {
                program.main = Some(main);
            }
        }
    }
}

/// The text of a node that must be a simple name: an atom with no dots.
pub(super) fn simple_name<'a>(ctx: &mut Ctx<'_, 'a>, node: u32) -> Result<&'a str, Stop> {
    match ctx.tree.atom(node) {
        Some(text) if !text.is_empty() && !text.contains('.') && !text.starts_with('(') => Ok(text),
        _ => {
            let span = ctx.tree.span(node);
            ctx.diags.push(
                Diagnostic::new(Code::SyntaxError, "expected a name")
                    .with_primary(span, "a name goes here"),
            );
            Err(Stop)
        }
    }
}

/// Checks the shape of a `(name type)` pair and returns the parts.
fn named_pair<'a>(ctx: &mut Ctx<'_, 'a>, node: u32) -> Result<(&'a str, u32), Stop> {
    let kids = ctx.tree.children(node);
    if !ctx.tree.nodes[node as usize].is_list || kids.len() != 2 {
        let span = ctx.tree.span(node);
        ctx.diags.push(
            Diagnostic::new(Code::SyntaxError, "expected a `(name type)` pair")
                .with_primary(span, "this is not a `(name type)` pair"),
        );
        return Err(Stop);
    }
    let name = simple_name(ctx, kids[0])?;
    Ok((name, kids[1]))
}

/// Checks that the prelude marks every lang role, and reports each role it does not mark at the
/// prelude. Returns whether every role is marked.
fn check_lang_roles_marked(program: &Program, diags: &mut Vec<Diagnostic>, prelude: Span) -> bool {
    let mut marked_all = true;
    for lang in Lang::ALL
        .into_iter()
        .filter(|lang| !lang.optional_in_prelude())
    {
        if program.lang.get(lang).is_none() {
            marked_all = false;
            diags.push(
                Diagnostic::new(
                    Code::LangItem,
                    format!("the prelude does not mark the `{}` lang item", lang.word()),
                )
                .with_primary(prelude, "the prelude declares no such role")
                .with_help(format!(
                    "mark a data type with `(lang {} (data ...))`",
                    lang.word()
                )),
            );
        }
    }
    marked_all
}

/// Checks that each marked data type has the shape its role needs: `unit` has one constructor
/// with no fields, and `bool` has two, with none, false first. Returns whether every shape fits.
fn check_lang_shapes(program: &Program, diags: &mut Vec<Diagnostic>) -> bool {
    let mut fits_all = true;
    for lang in Lang::ALL {
        let Some(def) = program.lang.get(lang) else {
            continue;
        };
        let item = &program.defs[def.index()];
        let DefKind::Data { ctors } = &item.kind else {
            continue;
        };
        let (count, shape) = match lang {
            Lang::Unit => (1, "exactly one constructor, with no fields"),
            Lang::Bool => (2, "exactly two constructors, with no fields, false first"),
            Lang::Never | Lang::Buf | Lang::Slice | Lang::Byte | Lang::U64 | Lang::Chan => {
                (0, "no constructors")
            }
            Lang::String | Lang::NonZeroInt | Lang::Split => (
                1,
                "exactly one record constructor, with the bytes it is made of",
            ),
            Lang::Option => (
                2,
                "exactly two constructors, `Some` with one field, then `None`",
            ),
            Lang::Result => (
                2,
                "exactly two constructors, `Ok` then `Err`, with one field each",
            ),
        };
        // A result's constructors carry the value and the error; the other roles have no fields.
        let fieldless = matches!(lang, Lang::Result | Lang::Option | Lang::String)
            || ctors.iter().all(|ctor| {
                matches!(
                    &program.defs[ctor.index()].kind,
                    DefKind::Ctor { fields, .. } if fields.is_empty()
                )
            });
        if ctors.len() != count || !fieldless {
            fits_all = false;
            diags.push(
                Diagnostic::new(
                    Code::LangItem,
                    format!("the `{}` lang item must have {shape}", lang.word()),
                )
                .with_primary(item.span, format!("`{}` is declared here", item.name))
                .with_help(format!("the `{}` role needs {shape}", lang.word())),
            );
        }
    }
    fits_all
}

/// Declares a name in the value or type namespace, reporting a duplicate.
fn declare_name<'a>(
    ctx: &mut Ctx<'_, 'a>,
    map: &mut HashMap<&'a str, DefId>,
    name: &'a str,
    def: DefId,
) {
    let span = ctx.program.defs[def.index()].span;
    if name == "Int" {
        ctx.diags.push(
            Diagnostic::new(Code::DuplicateName, "`Int` is a built-in type")
                .with_primary(span, "`Int` cannot be declared")
                .with_help("choose another name"),
        );
        return;
    }
    if let Some(&first) = map.get(name) {
        let first_span = ctx.program.defs[first.index()].span;
        ctx.diags.push(
            Diagnostic::new(Code::DuplicateName, format!("`{name}` is declared twice"))
                .with_primary(span, "declared again here")
                .with_secondary(first_span, "first declared here")
                .with_help("rename one of the two declarations"),
        );
        return;
    }
    map.insert(name, def);
}

fn new_def(ctx: &mut Ctx<'_, '_>, name: String, span: Span, kind: DefKind) -> DefId {
    let id = DefId::new(ctx.program.defs.len());
    ctx.program.defs.push(Def {
        name,
        span,
        kind,
        params: Vec::new(),
        test_only: false,
        owner: None,
        bounds: Vec::new(),
        cap_bounds: Vec::new(),
        effects: Default::default(),
        partial: false,
    });
    id
}

/// Pass 1: checks the shape of one declaration and declares its names.
fn declare<'a>(
    ctx: &mut Ctx<'_, 'a>,
    names: &mut Names<'a>,
    node: u32,
    file: usize,
    items: &mut Vec<Item>,
) -> Result<(), Stop> {
    let kids = ctx.tree.children(node);
    let head = match kids.first().and_then(|&k| ctx.tree.atom(k)) {
        Some(head) if ctx.tree.nodes[node as usize].is_list => head,
        _ => return Err(not_a_declaration(ctx, node)),
    };
    match head {
        "data" => {
            if kids.len() < 2 {
                return Err(not_a_declaration(ctx, node));
            }
            let name = simple_name(ctx, kids[1])?;
            let span = ctx.tree.span(kids[1]);
            let data = new_def(
                ctx,
                name.to_string(),
                span,
                DefKind::Data { ctors: Vec::new() },
            );
            // Validate the constructors before declaring anything else from them.
            let mut ctors = Vec::new();
            for &ctor in &kids[2..] {
                let parts = ctx.tree.children(ctor);
                if !ctx.tree.nodes[ctor as usize].is_list || parts.is_empty() {
                    return Err(not_a_declaration(ctx, ctor));
                }
                let ctor_name = simple_name(ctx, parts[0])?;
                for &field in &parts[1..] {
                    named_pair(ctx, field)?;
                }
                let index = ctors.len() as u32;
                let span = ctx.tree.span(parts[0]);
                let def = new_def(
                    ctx,
                    ctor_name.to_string(),
                    span,
                    DefKind::Ctor {
                        data,
                        index,
                        fields: Vec::new().into(),
                        field_index: HashMap::new(),
                    },
                );
                declare_name(ctx, &mut names.values, ctor_name, def);
                ctors.push(def);
            }
            ctx.program.defs[data.index()].kind = DefKind::Data { ctors };
            declare_name(ctx, &mut names.types, name, data);
            items.push(Item {
                tree: file,
                node,
                def: data,
            });
        }
        "lang" => return declare_lang(ctx, names, node, file, items),
        "partial" => {
            if kids.len() != 2 {
                return Err(not_a_declaration(ctx, node));
            }
            let before = items.len();
            declare(ctx, names, kids[1], file, items)?;
            if let Some(item) = items.get(before) {
                ctx.program.defs[item.def.index()].partial = true;
            }
            return Ok(());
        }
        "intrinsic" | "fn" => {
            let is_fn = head == "fn";
            // A function is `(fn name (params) type body)`; an intrinsic has no body.
            let shaped = if is_fn {
                kids.len() == 5
            } else {
                kids.len() == 4
            };
            if !shaped {
                return Err(not_a_declaration(ctx, node));
            }
            let name = simple_name(ctx, kids[1])?;
            for &param in ctx.tree.children(kids[2]) {
                named_pair(ctx, param)?;
            }
            let span = ctx.tree.span(kids[1]);
            let kind = if is_fn {
                DefKind::Fn {
                    params: Vec::new().into(),
                    ret: None,
                    ret_span: span,
                    body: None,
                }
            } else {
                DefKind::Intrinsic {
                    prim: None,
                    params: Vec::new().into(),
                    ret: None,
                    ret_span: span,
                }
            };
            let def = new_def(ctx, name.to_string(), span, kind);
            declare_name(ctx, &mut names.values, name, def);
            items.push(Item {
                tree: file,
                node,
                def,
            });
        }
        _ => return Err(not_a_declaration(ctx, node)),
    }
    Ok(())
}

/// Declares a lang item, `(lang ROLE (data ...))`. Only the prelude may write one. The marked
/// data type is declared as any data type is, and the role is recorded once, for that type.
fn declare_lang<'a>(
    ctx: &mut Ctx<'_, 'a>,
    names: &mut Names<'a>,
    node: u32,
    file: usize,
    items: &mut Vec<Item>,
) -> Result<(), Stop> {
    if file != PRELUDE_FILE {
        ctx.diags.push(
            Diagnostic::new(
                Code::LangItem,
                "a `lang` marker is written only in the prelude",
            )
            .with_primary(
                ctx.tree.span(node),
                "this declaration is not in the prelude",
            )
            .with_help(
                "declare the type with `data`: the compiler finds only the prelude's lang items",
            ),
        );
        return Err(Stop);
    }
    let kids = ctx.tree.children(node);
    let marked = kids.get(2).copied();
    let is_data = marked.is_some_and(|m| {
        ctx.tree.nodes[m as usize].is_list
            && ctx.tree.children(m).first().and_then(|&h| ctx.tree.atom(h)) == Some("data")
    });
    if kids.len() != 3 || ctx.tree.atom(kids[1]).is_none() || !is_data {
        ctx.diags.push(
            Diagnostic::new(Code::LangItem, "expected `(lang ROLE (data ...))`")
                .with_primary(ctx.tree.span(node), "a lang item is a role and a data type"),
        );
        return Err(Stop);
    }
    let word = ctx.tree.atom(kids[1]).unwrap_or_default();
    let Some(lang) = Lang::from_word(word) else {
        let roles: Vec<&str> = Lang::ALL.iter().map(|lang| lang.word()).collect();
        ctx.diags.push(
            Diagnostic::new(Code::LangItem, format!("no lang role named `{word}`"))
                .with_primary(ctx.tree.span(kids[1]), "this role is not known")
                .with_note(format!("the roles are: {}", roles.join(", "))),
        );
        return Err(Stop);
    };
    let before = items.len();
    declare(ctx, names, kids[2], file, items)?;
    let def = items[before].def;
    let span = ctx.program.defs[def.index()].span;
    if let Some(first) = ctx.program.lang.get(lang) {
        let first_span = ctx.program.defs[first.index()].span;
        ctx.diags.push(
            Diagnostic::new(
                Code::LangItem,
                format!("the `{word}` lang item is marked twice"),
            )
            .with_primary(span, "marked again here")
            .with_secondary(first_span, "first marked here")
            .with_help("a role is marked by one data type"),
        );
        return Ok(());
    }
    ctx.program.lang.set(lang, def);
    Ok(())
}

fn not_a_declaration(ctx: &mut Ctx<'_, '_>, node: u32) -> Stop {
    ctx.diags.push(
        Diagnostic::new(Code::SyntaxError, "expected a declaration").with_primary(
            ctx.tree.span(node),
            "this is not `data`, `intrinsic` or `fn`, or it has the wrong number of parts",
        ),
    );
    Stop
}

/// Pass 3: checks the body of one function.
fn body<'a>(ctx: &mut Ctx<'_, 'a>, names: &Names<'a>, item: &Item) -> Result<(), Stop> {
    if !matches!(ctx.program.defs[item.def.index()].kind, DefKind::Fn { .. }) {
        return Ok(());
    }
    let kids = ctx.tree.children(item.node);
    let body_node = kids[kids.len() - 1];
    let body: Option<Box<Body>> = expr::check_fn(ctx, names, item.def, body_node)?.map(Box::new);
    if let DefKind::Fn { body: slot, .. } = &mut ctx.program.defs[item.def.index()].kind {
        *slot = body;
    }
    Ok(())
}

/// Resolves a type written in source: `Int`, a declared data type, or `(ref view T)` and
/// `(ref edit T)`. A name that does not resolve is reported and gives no type. Nesting is
/// unwound with a loop, so a deeply nested type cannot overflow the stack.
pub(super) fn resolve_type(
    ctx: &mut Ctx<'_, '_>,
    names: &Names<'_>,
    node: u32,
) -> Result<Option<TypeId>, Stop> {
    let mut modes = Vec::new();
    let mut current = node;
    loop {
        if let Some(name) = ctx.tree.atom(current) {
            let base = match name {
                "Int" => Some(ctx.program.types.intern(Ty::Int)),
                _ => match names.types.get(name) {
                    Some(&def) => Some(ctx.program.types.intern(Ty::Data(def))),
                    None => {
                        ctx.diags.push(
                            Diagnostic::new(Code::UnknownName, format!("no type named `{name}`"))
                                .with_primary(ctx.tree.span(current), "this type is not declared"),
                        );
                        None
                    }
                },
            };
            let mut ty = base;
            while let Some(mode) = modes.pop() {
                ty = ty.map(|inner| ctx.program.types.intern(Ty::Ref(mode, inner)));
            }
            return Ok(ty);
        }
        let kids = ctx.tree.children(current);
        let shaped = kids.len() == 3 && ctx.tree.atom(kids[0]) == Some("ref");
        let mode = match kids.get(1).and_then(|&k| ctx.tree.atom(k)) {
            Some("view") if shaped => RefMode::View,
            Some("mut") if shaped => RefMode::Mut,
            _ => {
                ctx.diags.push(
                    Diagnostic::new(Code::SyntaxError, "expected a type").with_primary(
                        ctx.tree.span(current),
                        "a type is `Int`, a declared type, or `(ref view T)` or `(ref mut T)`",
                    ),
                );
                return Err(Stop);
            }
        };
        modes.push(mode);
        current = kids[2];
    }
}
