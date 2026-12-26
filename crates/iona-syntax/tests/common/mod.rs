//! Helpers shared by the syntax tests: parsing a source text, checking the tree, and reading
//! diagnostics as code and position.

#![allow(dead_code)]

use iona_base::{SourceMap, Span};
use iona_syntax::{NodeKind, Parsed, Tree, parse};

/// A parsed source text with the map that gives its positions.
pub struct Checked {
    pub map: SourceMap,
    pub parsed: Parsed,
    pub text: String,
}

pub fn check(text: &str) -> Checked {
    let mut map = SourceMap::new();
    let file = map.add("test.iona", text).expect("the test source fits");
    let parsed = parse(file, text);
    Checked {
        map,
        parsed,
        text: text.to_string(),
    }
}

impl Checked {
    /// The diagnostics as `code line:column`, in the order the parser reported them.
    pub fn diagnostics(&self) -> Vec<String> {
        self.parsed
            .diagnostics
            .iter()
            .map(|d| {
                let at = d
                    .primary
                    .as_ref()
                    .map(|label| self.map.line_col(label.span.file, label.span.start))
                    .map(|lc| format!("{}:{}", lc.line, lc.column))
                    .unwrap_or_else(|| "-".to_string());
                format!("{} {}", d.code.name(), at)
            })
            .collect()
    }

    /// The text of a token's span.
    pub fn token_text(&self, span: Span) -> &str {
        &self.text[span.start as usize..span.end as usize]
    }

    /// The kinds of the root's children, in order.
    pub fn root_children(&self) -> Vec<NodeKind> {
        let tree = &self.parsed.tree;
        let root = tree.root().expect("a tree has a root");
        tree.children(root)
            .into_iter()
            .map(|i| tree.kinds[i])
            .collect()
    }
}

/// Whether the postorder columns form one tree: each node's subtree is the run of subtrees
/// that ends just before it, the subtrees tile the whole sequence, and the last node is the
/// only root.
pub fn well_formed(tree: &Tree) -> bool {
    let n = tree.len();
    if tree.tokens.len() != n || tree.sizes.len() != n || n == 0 {
        return false;
    }
    // Stack of subtree start indices that are not yet inside a parent.
    let mut starts: Vec<usize> = Vec::new();
    for (i, &size) in tree.sizes.iter().enumerate() {
        let size = size as usize;
        if size == 0 || size > i + 1 {
            return false;
        }
        let start = i + 1 - size;
        // Pop the subtrees that this node covers. They must begin at or after `start`, and the
        // first of them must begin exactly at `start`.
        let mut covered = start;
        while let Some(&top) = starts.last() {
            if top < start {
                break;
            }
            starts.pop();
            covered = top;
        }
        if covered != start && !(covered == i && start == i) {
            return false;
        }
        starts.push(start);
    }
    starts.len() == 1 && starts[0] == 0
}
