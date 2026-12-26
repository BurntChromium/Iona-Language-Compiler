//! The S-expression tree of a source file. The reader builds it in one forward pass with an
//! explicit stack, so the nesting depth of the input does not affect the Rust stack.

use iona_base::{Code, Diagnostic, FileId, Span};

/// One node: an atom, or a list whose children are a run of [`Tree::kids`].
#[derive(Clone, Copy, Debug)]
pub struct Sx {
    pub span: Span,
    pub is_list: bool,
    /// For a list: the start and length of its children in [`Tree::kids`].
    pub kids: u32,
    pub len: u32,
}

/// The parsed file. Node 0 is the file itself, a list of its top-level forms.
#[derive(Debug)]
pub struct Tree<'a> {
    pub text: &'a str,
    pub nodes: Vec<Sx>,
    pub kids: Vec<u32>,
}

impl<'a> Tree<'a> {
    /// The children of a list, in source order. Empty for an atom.
    pub fn children(&self, node: u32) -> &[u32] {
        let sx = self.nodes[node as usize];
        if !sx.is_list {
            return &[];
        }
        &self.kids[sx.kids as usize..(sx.kids + sx.len) as usize]
    }

    /// The text of an atom, or `None` for a list.
    pub fn atom(&self, node: u32) -> Option<&'a str> {
        let sx = self.nodes[node as usize];
        if sx.is_list {
            None
        } else {
            Some(&self.text[sx.span.start as usize..sx.span.end as usize])
        }
    }

    pub fn span(&self, node: u32) -> Span {
        self.nodes[node as usize].span
    }
}

fn is_delimiter(c: char) -> bool {
    c.is_whitespace() || c == '(' || c == ')' || c == ';'
}

/// Parses the text of one file. A syntax error is returned as a diagnostic, and the caller
/// stops reading the file.
pub fn parse(file: FileId, text: &str) -> Result<Tree<'_>, Box<Diagnostic>> {
    let whole = Span {
        file,
        start: 0,
        end: text.len() as u32,
    };
    let mut nodes = vec![Sx {
        span: whole,
        is_list: true,
        kids: 0,
        len: 0,
    }];
    let mut kids: Vec<u32> = Vec::new();
    // Children of every open list, stacked. A list's children are the tail of `pending` from
    // its base, so closing it moves them into `kids` in one copy.
    let mut pending: Vec<u32> = Vec::new();
    // Open lists: the node, its base in `pending`, and the span of its opening parenthesis.
    let mut open: Vec<(u32, usize, Span)> = vec![(0, 0, whole)];

    let mut chars = text.char_indices().peekable();
    while let Some(&(at, c)) = chars.peek() {
        let start = at as u32;
        if c.is_whitespace() {
            chars.next();
        } else if c == ';' {
            for (_, c) in chars.by_ref() {
                if c == '\n' {
                    break;
                }
            }
        } else if c == '(' {
            chars.next();
            let span = Span {
                file,
                start,
                end: start + 1,
            };
            let index = nodes.len() as u32;
            nodes.push(Sx {
                span,
                is_list: true,
                kids: 0,
                len: 0,
            });
            open.push((index, pending.len(), span));
        } else if c == ')' {
            chars.next();
            if open.len() == 1 {
                return Err(syntax(
                    Span {
                        file,
                        start,
                        end: start + 1,
                    },
                    "this `)` has no matching `(`",
                ));
            }
            let (index, base, opened) = open.pop().expect("open list");
            let kids_start = kids.len() as u32;
            kids.extend(pending.drain(base..));
            let node = &mut nodes[index as usize];
            node.kids = kids_start;
            node.len = kids.len() as u32 - kids_start;
            node.span = Span {
                file,
                start: opened.start,
                end: start + 1,
            };
            pending.push(index);
        } else {
            let mut end = at;
            while let Some(&(at, c)) = chars.peek() {
                if is_delimiter(c) {
                    break;
                }
                end = at + c.len_utf8();
                chars.next();
            }
            let index = nodes.len() as u32;
            nodes.push(Sx {
                span: Span {
                    file,
                    start,
                    end: end as u32,
                },
                is_list: false,
                kids: 0,
                len: 0,
            });
            pending.push(index);
        }
    }
    if open.len() > 1 {
        let (_, _, opened) = *open.last().expect("open list");
        return Err(syntax(opened, "this `(` is never closed"));
    }
    let kids_start = kids.len() as u32;
    kids.append(&mut pending);
    nodes[0].kids = kids_start;
    nodes[0].len = kids.len() as u32 - kids_start;
    Ok(Tree { text, nodes, kids })
}

fn syntax(span: Span, label: &str) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::new(Code::SyntaxError, "the source is not well formed")
            .with_primary(span, label),
    )
}
