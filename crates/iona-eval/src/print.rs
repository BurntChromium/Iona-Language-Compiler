//! The printed form of a value.
//!
//! An integer prints in decimal. A constructor with no fields prints its name, bare: `True`,
//! `Nil`. A constructor with fields prints in parentheses, its name then its fields in order:
//! `(Cons 1 Nil)`. A reference prints as `&` and the value it names. Printing is iterative, so a
//! list of any length prints without recursion.

use iona_base::{Bug, Phase};
use iona_core::{DefId, Program};

use crate::value::{Place, Value};

/// One piece of the output still to write.
enum Piece<'v> {
    Text(&'static str),
    Name(DefId),
    Value(&'v Value),
}

/// Renders a value. `resolve` follows a reference to the value it names, and fails if the
/// reference no longer resolves.
pub fn render<'v>(
    program: &Program,
    value: &'v Value,
    resolve: &dyn Fn(&Place) -> Result<&'v Value, Bug>,
) -> Result<String, Bug> {
    let mut out = String::new();
    let mut work = vec![Piece::Value(value)];
    while let Some(piece) = work.pop() {
        match piece {
            Piece::Text(text) => out.push_str(text),
            Piece::Name(def) => out.push_str(&program.defs[def.index()].name),
            Piece::Value(value) => match value {
                Value::Int(n) => out.push_str(&n.to_string()),
                Value::Ref(place) => {
                    out.push('&');
                    work.push(Piece::Value(resolve(place)?));
                }
                Value::Ctor(ctor) if ctor.fields.is_empty() => {
                    out.push_str(&program.defs[ctor.def.index()].name);
                }
                Value::Ctor(ctor) => {
                    work.push(Piece::Text(")"));
                    for field in ctor.fields.iter().rev() {
                        work.push(Piece::Value(field));
                        work.push(Piece::Text(" "));
                    }
                    work.push(Piece::Name(ctor.def));
                    work.push(Piece::Text("("));
                }
                Value::Hole => {
                    return Err(Bug::new(
                        Phase::Run,
                        "print-moved-value",
                        "a moved-out value was printed",
                    ));
                }
            },
        }
    }
    Ok(out)
}
