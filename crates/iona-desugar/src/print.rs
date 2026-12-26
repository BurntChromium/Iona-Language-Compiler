//! An S-expression printer for desugared bodies, used by the tests and by `iona desugar`. Each
//! node prints as `(label child ...)`, with names where a node names something. Locals print as
//! `name#index` so that shadowed names stay apart. The printer walks with an explicit stack.

use iona_core::{Body, DefKind, Kind, NO_CANDIDATE, Program};

enum Item {
    Visit(usize),
    Text(String),
}

/// Prints the body of a function as one S-expression.
pub fn render_body(program: &Program, body: &Body) -> String {
    let mut out = String::new();
    let Some(root) = body.root() else {
        return out;
    };
    let mut stack = vec![Item::Visit(root)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Text(text) => out.push_str(&text),
            Item::Visit(node) => {
                let children = body.children(node);
                let label = label(program, body, node);
                if children.is_empty() {
                    stack.push(Item::Text(format!("({label})")));
                    continue;
                }
                stack.push(Item::Text(")".to_string()));
                for &child in children.iter().rev() {
                    stack.push(Item::Visit(child));
                    stack.push(Item::Text(" ".to_string()));
                }
                stack.push(Item::Text(format!("({label}")));
            }
        }
    }
    out
}

/// The text of a node: its kind and what its payload names.
fn label(program: &Program, body: &Body, node: usize) -> String {
    let payload = body.payload[node];
    let local = |i: u32| {
        let name = body.local_names.get(i as usize).map_or("?", String::as_str);
        format!("{name}#{i}")
    };
    let symbol = |s: u32| program.symbols.get(s as usize).map_or("?", String::as_str);
    let def = |d: u32| {
        program
            .defs
            .get(d as usize)
            .map_or("?", |def| def.name.as_str())
    };
    match body.kind[node] {
        Kind::Lit => format!("lit {}", body.literals[payload as usize]),
        Kind::Local => format!("local {}", local(payload)),
        Kind::Field => format!("field {payload}"),
        Kind::Call => format!("call {}", def(payload)),
        Kind::Construct => format!("construct {}", def(payload)),
        Kind::Member => format!("member {}", symbol(payload)),
        Kind::Method => format!("method {}", symbol(payload)),
        Kind::PipeName => {
            let offset = payload as usize;
            let sym = body.extra[offset];
            let candidate = body.extra[offset + 1];
            if candidate == NO_CANDIDATE {
                format!("pipe-name {}", symbol(sym))
            } else {
                format!("pipe-name {} or {}", symbol(sym), def(candidate))
            }
        }
        Kind::LetIntro => "let-intro".to_string(),
        Kind::Let => format!("let {}", binders(body, payload)),
        Kind::Assign => "assign".to_string(),
        Kind::Seq => "seq".to_string(),
        Kind::ArmIntro => "arm-intro".to_string(),
        Kind::Arm => format!("arm {}", binders(body, payload)),
        Kind::Match => format!("match {payload}"),
        Kind::PVar => format!("pvar {}", local(payload)),
        Kind::PLit => format!("plit {}", body.literals[payload as usize]),
        Kind::PCtor => format!("pctor {}", def(payload)),
        Kind::CtorChoice => format!("construct-choice {}", choices(program, body, payload)),
        Kind::PCtorChoice => format!("pctor-choice {}", choices(program, body, payload)),
    }
}

/// The candidate constructors listed at an offset of the extra entries, joined by `|`.
fn choices(program: &Program, body: &Body, offset: u32) -> String {
    let names: Vec<String> = body
        .list(offset)
        .iter()
        .map(|&d| match program.defs.get(d as usize) {
            Some(def) => match def.kind {
                DefKind::Ctor { data, .. } => {
                    format!("{}.{}", program.defs[data.index()].name, def.name)
                }
                _ => def.name.clone(),
            },
            None => "?".to_string(),
        })
        .collect();
    names.join("|")
}

/// The bound locals listed at an offset of the extra entries.
fn binders(body: &Body, offset: u32) -> String {
    let names: Vec<String> = body
        .list(offset)
        .iter()
        .map(|&i| {
            let name = body.local_names.get(i as usize).map_or("?", String::as_str);
            format!("{name}#{i}")
        })
        .collect();
    format!("[{}]", names.join(" "))
}
