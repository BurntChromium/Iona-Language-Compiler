//! Loading the modules of a program and their import graph. The entry file is loaded first. Then
//! each module, in the order they were found, has its imports loaded: a module `a.b` is the file
//! `a/b.iona` under the entry's directory, or a standard library module. Each module is parsed
//! once. The graph is then searched depth first, without recursion, which finds every import cycle
//! and gives the dependency order (a module after the modules it imports).

use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};

use iona_base::{Code, Diagnostic, FileId, SourceMap, Span};
use iona_syntax::{NodeKind, Parsed, parse};

use crate::ids::{Interner, ModId, Sym};
use crate::stdlib;

/// A module as read from its file.
pub(crate) struct LoadedModule {
    pub name: Sym,
    pub file: FileId,
    pub std: bool,
    pub parsed: Parsed,
    /// Each `Import` node of the module, with the module it names (`None` if there is none).
    pub imports: Vec<(u32, Option<ModId>)>,
    /// The standard library's prelude, which a user module sees without importing it.
    pub implicit: Option<ModId>,
}

/// The result of loading a program.
pub(crate) struct Program {
    pub modules: Vec<LoadedModule>,
    pub entry: Option<ModId>,
    pub prelude: Option<ModId>,
    /// The modules, dependencies first. Empty when the graph has a cycle.
    pub order: Vec<ModId>,
    pub cyclic: bool,
    pub diagnostics: Vec<Diagnostic>,
}

/// Loads the entry file and every module it reaches.
pub(crate) fn load(
    map: &mut SourceMap,
    entry: &Path,
    read: &mut dyn FnMut(&Path) -> io::Result<String>,
    names: &mut Interner,
) -> Program {
    let root = entry.parent().map(Path::to_path_buf).unwrap_or_default();
    let mut loader = Loader {
        map,
        read,
        root,
        names,
        by_name: HashMap::new(),
        modules: Vec::new(),
        diagnostics: Vec::new(),
    };
    let entry_id = loader.load_entry(entry);
    let prelude = loader.find("std.prelude", true);
    loader.find("std.unit", true);
    let mut next = 0;
    while next < loader.modules.len() {
        loader.scan(next);
        next += 1;
    }
    let (order, cyclic) = loader.order();
    Program {
        modules: loader.modules,
        entry: entry_id,
        prelude,
        order,
        cyclic,
        diagnostics: loader.diagnostics,
    }
}

struct Loader<'a> {
    map: &'a mut SourceMap,
    read: &'a mut dyn FnMut(&Path) -> io::Result<String>,
    root: PathBuf,
    names: &'a mut Interner,
    by_name: HashMap<Sym, ModId>,
    modules: Vec<LoadedModule>,
    diagnostics: Vec<Diagnostic>,
}

impl Loader<'_> {
    fn load_entry(&mut self, entry: &Path) -> Option<ModId> {
        let text = match (self.read)(entry) {
            Ok(text) => text,
            Err(error) => {
                self.diagnostics.push(Diagnostic::new(
                    Code::MissingModule,
                    format!("cannot read `{}`: {error}", entry.display()),
                ));
                return None;
            }
        };
        let stem = entry.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
        let name = self.names.intern(stem);
        let file = self.map.add(entry.display().to_string(), text).ok()?;
        Some(self.push(name, file, false))
    }

    /// Records a module that has been read and parsed.
    fn push(&mut self, name: Sym, file: FileId, std: bool) -> ModId {
        let parsed = parse(file, self.map.text(file));
        let id = ModId(self.modules.len() as u32);
        self.by_name.insert(name, id);
        self.modules.push(LoadedModule {
            name,
            file,
            std,
            parsed,
            imports: Vec::new(),
            implicit: None,
        });
        id
    }

    /// The module with this dotted name, loading it if it is not loaded yet. A module of the
    /// standard library may only name standard library modules.
    fn find(&mut self, name: &str, from_std: bool) -> Option<ModId> {
        let sym = self.names.intern(name);
        if let Some(&id) = self.by_name.get(&sym) {
            return Some(id);
        }
        let is_std = name == "std" || name.starts_with("std.");
        let (path, text, std) = if is_std {
            let (path, text) = stdlib::source(name)?;
            (path.to_string(), text.to_string(), true)
        } else {
            if from_std {
                return None;
            }
            let path = self.root.join(format!("{}.iona", name.replace('.', "/")));
            let text = (self.read)(&path).ok()?;
            (path.display().to_string(), text, false)
        };
        let file = self.map.add(path, text).ok()?;
        Some(self.push(sym, file, std))
    }

    /// Loads the modules a module imports, and records each import with its target.
    fn scan(&mut self, index: usize) {
        let (std, imports) = {
            let module = &self.modules[index];
            let tree = &module.parsed.tree;
            let Some(root) = tree.root() else { return };
            let imports: Vec<(usize, String, Span)> = tree
                .children(root)
                .into_iter()
                .filter(|&node| tree.kinds[node] == NodeKind::Import)
                .filter_map(|node| {
                    let (name, span) = module_path(module, self.map, node)?;
                    Some((node, name, span))
                })
                .collect();
            (module.std, imports)
        };
        let mut edges = Vec::with_capacity(imports.len());
        for (node, name, span) in imports {
            let target = self.find(&name, std);
            if target.is_none() {
                self.diagnostics.push(
                    Diagnostic::new(Code::MissingModule, format!("no module named `{name}`"))
                        .with_primary(span, "this module does not exist")
                        .with_help(
                            "a module `a.b` is the file `a/b.iona` under the package's source \
                             root, and a module that starts with `std` is in the standard library",
                        ),
                );
            }
            edges.push((node as u32, target));
        }
        let implicit = if std {
            None
        } else {
            self.find("std.prelude", true)
        };
        // A string literal is built from the standard library's string module, which only a module
        // with a string in it loads: that module imports the buffers, which a program without
        // strings does not need.
        if !std
            && self.modules[index]
                .parsed
                .tree
                .kinds
                .contains(&NodeKind::Str)
        {
            self.find("std.string", true);
        }
        let module = &mut self.modules[index];
        module.imports = edges;
        module.implicit = implicit;
    }

    /// The modules in dependency order, and whether the graph has a cycle. A cycle is reported
    /// with the imports that close it.
    fn order(&mut self) -> (Vec<ModId>, bool) {
        let n = self.modules.len();
        let mut adjacency: Vec<Vec<(usize, Option<Span>)>> = Vec::with_capacity(n);
        for module in &self.modules {
            let mut edges = Vec::new();
            for &(node, target) in &module.imports {
                if let Some(target) = target {
                    let span = module_import_span(module, node as usize);
                    edges.push((target.index(), Some(span)));
                }
            }
            if let Some(prelude) = module.implicit {
                edges.push((prelude.index(), None));
            }
            adjacency.push(edges);
        }
        let mut color = vec![0u8; n];
        let mut pos = vec![0usize; n];
        let mut order = Vec::with_capacity(n);
        let mut stack: Vec<(usize, usize)> = Vec::new();
        let mut cyclic = false;
        for start in 0..n {
            if color[start] != 0 {
                continue;
            }
            color[start] = 1;
            pos[start] = 0;
            stack.push((start, 0));
            while let Some(&(m, i)) = stack.last() {
                if i < adjacency[m].len() {
                    let top = stack.len() - 1;
                    stack[top].1 += 1;
                    let (target, span) = adjacency[m][i];
                    match color[target] {
                        0 => {
                            color[target] = 1;
                            pos[target] = stack.len();
                            stack.push((target, 0));
                        }
                        1 => {
                            cyclic = true;
                            self.report_cycle(&stack, &pos, target, span, &adjacency);
                        }
                        _ => {}
                    }
                } else {
                    color[m] = 2;
                    order.push(ModId(m as u32));
                    stack.pop();
                }
            }
        }
        (order, cyclic)
    }

    /// Reports the cycle that the stack closes at `target`: the modules from `target` to the top
    /// of the stack, each importing the next, and the top importing `target`.
    fn report_cycle(
        &mut self,
        stack: &[(usize, usize)],
        pos: &[usize],
        target: usize,
        closing: Option<Span>,
        adjacency: &[Vec<(usize, Option<Span>)>],
    ) {
        let from = pos[target];
        let mut chain: Vec<&str> = Vec::new();
        for &(m, _) in &stack[from..] {
            chain.push(self.names.get(self.modules[m].name));
        }
        chain.push(self.names.get(self.modules[target].name));
        let text = chain.join(" -> ");
        let mut diagnostic = Diagnostic::new(
            Code::ImportCycle,
            format!("modules import each other in a cycle: {text}"),
        );
        if let Some(span) = closing {
            diagnostic = diagnostic.with_primary(span, "this import closes the cycle");
        }
        // Each module on the cycle but the top imports the next one on the stack; the edge it
        // used is the one before its current position.
        // `from` is the position of `target`, which is on the stack, so the slice is not empty.
        let members = &stack[from..];
        for &(m, used) in &members[..members.len() - 1] {
            if let Some((_, Some(span))) = adjacency[m].get(used.wrapping_sub(1)) {
                diagnostic = diagnostic.with_secondary(*span, "imports the next module");
            }
        }
        self.diagnostics.push(diagnostic);
    }
}

/// The dotted name of an import's module path and the span it covers.
fn module_path(module: &LoadedModule, map: &SourceMap, import: usize) -> Option<(String, Span)> {
    let tree = &module.parsed.tree;
    let path = tree
        .children(import)
        .into_iter()
        .find(|&k| tree.kinds[k] == NodeKind::Path)?;
    let text = map.text(module.file);
    let mut name = String::new();
    let mut start = None;
    let mut end = 0;
    for k in tree.children(path) {
        if tree.kinds[k] != NodeKind::Name {
            continue;
        }
        let span = module.parsed.tokens[tree.tokens[k] as usize].span;
        if !name.is_empty() {
            name.push('.');
        }
        name.push_str(text.get(span.start as usize..span.end as usize)?);
        start.get_or_insert(span.start);
        end = span.end;
    }
    let start = start?;
    Some((
        name,
        Span {
            file: module.file,
            start,
            end,
        },
    ))
}

/// The span of an import, from its first token (`pub` or `import`) to its end.
fn module_import_span(module: &LoadedModule, import: usize) -> Span {
    let token = module.parsed.tokens[module.parsed.tree.tokens[import] as usize].span;
    Span {
        file: module.file,
        start: token.start,
        end: token.end,
    }
}
