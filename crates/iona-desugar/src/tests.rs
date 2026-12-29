//! Test declarations: each `test` is a function with no parameters, whose result is the outcome of
//! the test. A test whose block ends in a comparison returns the two operands with it, so that a
//! failure can show them; every other test returns `Bool`. The bodies are desugared with the
//! other bodies, once the constants exist.

use iona_base::Span;
use iona_core::{DefId, DefKind, Ty};
use iona_syntax::NodeKind;

use crate::body::{comparison_of, test_function};
use crate::{Ds, ModId, Outcome};

/// A `test` whose body is still to be desugared.
pub(crate) struct TestJob {
    pub module: ModId,
    /// The `Test` node.
    pub decl: usize,
    pub def: DefId,
    /// The comparison that ends the block, when there is one.
    pub comparison: Option<usize>,
}

/// Declares one `test`. Its function gets its core definition now, so that the names in its
/// block resolve to it, and its body is desugared in [`bodies`].
pub(crate) fn declare(ds: &mut Ds<'_>, node: usize) {
    let Some(name_node) = ds.child(node, NodeKind::Str) else {
        return;
    };
    let span = ds.span(name_node);
    let name = unescape(ds.text(name_node));
    let comparison = ds
        .kids(node)
        .last()
        .and_then(|&block| comparison_of(ds, block));
    let index = ds.program.tests.len();
    let def = ds.new_def(
        &format!("test {index}"),
        span,
        DefKind::Fn {
            params: Vec::new().into(),
            ret: None,
            ret_span: span,
            body: None,
        },
    );
    ds.program.defs[def.index()].test_only = true;
    ds.program.defs[def.index()].partial = true;
    ds.program.tests.push(iona_core::TestCase {
        def,
        name,
        span,
        entry: ds.res.entry == Some(ds.module),
        compare: comparison.is_some(),
    });
    ds.tests.push(TestJob {
        module: ds.module,
        decl: node,
        def,
        comparison,
    });
}

/// Desugars the body of each test, and gives it its result type: `Bool`, or the outcome type for a
/// comparison.
pub(crate) fn bodies(ds: &mut Ds<'_>) {
    let jobs = std::mem::take(&mut ds.tests);
    for job in &jobs {
        ds.module = job.module;
        let Some(&block) = ds.kids(job.decl).last() else {
            continue;
        };
        let span = ds.span(job.decl);
        // A comparison's result type is the outcome of its operands' type, which inference gives it.
        let ret = if job.comparison.is_some() {
            ds.outcome(span);
            None
        } else {
            Some(ds.k().boolean)
        };
        let body = test_function(ds, job.decl, block, job.comparison);
        if let DefKind::Fn {
            ret: slot,
            body: body_slot,
            ..
        } = &mut ds.program.defs[job.def.index()].kind
        {
            *slot = ret;
            *body_slot = body.map(Box::new);
        }
    }
    ds.tests = jobs;
}

impl Ds<'_> {
    /// The outcome type of comparison tests, created on the first use.
    pub(crate) fn outcome(&mut self, span: Span) -> Outcome {
        if let Some(outcome) = self.outcome {
            return outcome;
        }
        // The outcome of a comparison is generic in the type of its operands, so that a failure
        // can show them: `TestOutcome[T]`, with `Pass`, and `Fail` over two values of `T`.
        let data = self.new_def("TestOutcome", span, DefKind::Data { ctors: Vec::new() });
        let param = self.symbol("T");
        self.program.defs[data.index()].params = vec![param];
        let operand_ty = self.program.types.intern(Ty::Param {
            index: 0,
            name: param,
        });
        let pass = self.new_def(
            "Pass",
            span,
            DefKind::Ctor {
                data,
                index: 0,
                fields: Vec::new().into(),
                field_index: Default::default(),
            },
        );
        let operands = vec![
            Ds::named("", Some(operand_ty), span),
            Ds::named("", Some(operand_ty), span),
        ];
        let fail = self.new_def(
            "Fail",
            span,
            DefKind::Ctor {
                data,
                index: 1,
                fields: operands.into(),
                field_index: Default::default(),
            },
        );
        self.program.defs[data.index()].kind = DefKind::Data {
            ctors: vec![pass, fail],
        };
        // The constructors are generic in the data type's parameter, as a constructor of a generic type is.
        for def in [pass, fail] {
            self.program.defs[def.index()].params = vec![param];
        }
        let outcome = Outcome { pass, fail };
        self.outcome = Some(outcome);
        outcome
    }
}

/// The text of a string literal, with its quotes removed and its escapes read: `\\`, `\"`, `\n`,
/// `\r`, `\t` and `\u{…}`. The lexer has checked the escapes, so an unknown one is kept as written.
fn unescape(literal: &str) -> String {
    let inner = literal
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .unwrap_or(literal);
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('u') => {
                // `\u{hex}`: the digits between the braces name a scalar value.
                let digits: String = chars.by_ref().skip(1).take_while(|&d| d != '}').collect();
                match u32::from_str_radix(&digits, 16)
                    .ok()
                    .and_then(char::from_u32)
                {
                    Some(scalar) => out.push(scalar),
                    None => out.push(char::REPLACEMENT_CHARACTER),
                }
            }
            Some(other) => out.push(other),
            None => out.push('\\'),
        }
    }
    out
}
