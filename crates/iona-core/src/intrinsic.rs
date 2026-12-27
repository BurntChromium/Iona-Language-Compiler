//! The closed set of intrinsics: the operations the runtime implements. Each one's name, parameter
//! types, result type and identity are written once, in [`TABLE`].
//!
//! The reader checks every `intrinsic` declaration against this table: an unknown name, a wrong
//! arity or a wrong parameter or result type is a user diagnostic at the declaration. A
//! declaration that passes carries its [`Primitive`], and every later layer selects the operation
//! by that id. What each primitive computes is decided by the layer that lowers it, with one
//! exhaustive match over the ids.

/// A surface type an intrinsic may take or return. The surface has only `Int` and data types, and
/// `Bool` is the prelude's data type with two constructors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    Int,
    Bool,
}

/// The identity of an intrinsic in the closed set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    Sar,
    Eq,
    Lt,
    Le,
    Ltu,
}

/// One row of the table: an intrinsic's identity, name and signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub prim: Primitive,
    pub name: &'static str,
    pub params: &'static [Scalar],
    pub ret: Scalar,
}

use Scalar::{Bool, Int};

use iona_base::{Code, Diagnostic, Span};

use crate::ids::TypeId;
use crate::lang::Lang;
use crate::program::{Named, Program};
use crate::types::{RefMode, Ty};

const INT2: &[Scalar] = &[Int, Int];
const INT1: &[Scalar] = &[Int];

/// The closed set. A name is in the set exactly when it has a row here.
pub const TABLE: &[Row] = &[
    Row {
        prim: Primitive::Add,
        name: "add",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Sub,
        name: "sub",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Mul,
        name: "mul",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Div,
        name: "div",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Rem,
        name: "rem",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Neg,
        name: "neg",
        params: INT1,
        ret: Int,
    },
    Row {
        prim: Primitive::And,
        name: "and",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Or,
        name: "or",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Xor,
        name: "xor",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Not,
        name: "not",
        params: INT1,
        ret: Int,
    },
    Row {
        prim: Primitive::Shl,
        name: "shl",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Shr,
        name: "shr",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Sar,
        name: "sar",
        params: INT2,
        ret: Int,
    },
    Row {
        prim: Primitive::Eq,
        name: "eq",
        params: INT2,
        ret: Bool,
    },
    Row {
        prim: Primitive::Lt,
        name: "lt",
        params: INT2,
        ret: Bool,
    },
    Row {
        prim: Primitive::Le,
        name: "le",
        params: INT2,
        ret: Bool,
    },
    Row {
        prim: Primitive::Ltu,
        name: "ltu",
        params: INT2,
        ret: Bool,
    },
];

impl Primitive {
    /// The row of this primitive. Every primitive has one; a unit test checks that.
    pub fn row(self) -> &'static Row {
        TABLE
            .iter()
            .find(|row| row.prim == self)
            .expect("every primitive has a row in TABLE")
    }

    /// The name the surface uses.
    pub fn name(self) -> &'static str {
        self.row().name
    }

    /// The primitive a name denotes, if the name is in the closed set.
    pub fn from_name(name: &str) -> Option<Primitive> {
        TABLE
            .iter()
            .find(|row| row.name == name)
            .map(|row| row.prim)
    }
}

/// Checks an intrinsic declaration against the closed table: its name, its arity, and the scalar
/// type of each parameter and of the result. The reader and the desugarer both check their
/// declarations here, so one rule decides which intrinsics exist and what each takes. A declaration
/// that passes names its primitive. `None` is returned when a type the declaration mentions is an
/// error that is already reported, so a check against it is suppressed; any other mismatch is the
/// diagnostic at the declaration.
pub fn check_declaration(
    program: &Program,
    name: &str,
    span: Span,
    params: &[Named],
    ret: Option<TypeId>,
) -> Result<Option<Primitive>, Box<Diagnostic>> {
    let Some(row) = TABLE.iter().find(|row| row.name == name) else {
        let known: Vec<&str> = TABLE.iter().map(|row| row.name).collect();
        return Err(Box::new(
            Diagnostic::new(Code::UnknownName, format!("no intrinsic named `{name}`"))
                .with_primary(span, "this intrinsic is not in the runtime's set")
                .with_note(format!("the intrinsics are: {}", known.join(", "))),
        ));
    };
    let expected = format!(
        "({}) -> {}",
        row.params
            .iter()
            .map(|s| scalar_name(*s))
            .collect::<Vec<_>>()
            .join(", "),
        scalar_name(row.ret)
    );
    if params.len() != row.params.len() {
        return Err(Box::new(
            Diagnostic::new(
                Code::WrongArgumentCount,
                format!(
                    "intrinsic `{name}` takes {} parameters, not {}",
                    row.params.len(),
                    params.len()
                ),
            )
            .with_primary(span, "this declaration has the wrong number of parameters")
            .with_note(format!("the signature of `{name}` is {expected}")),
        ));
    }
    let bool_def = program.lang.get(Lang::Bool);
    let scalar_of = |ty: TypeId| match program.types.get(ty) {
        Ty::Int => Some(Scalar::Int),
        Ty::Data(d) if Some(d) == bool_def => Some(Scalar::Bool),
        _ => None,
    };
    // A parameter may be a view of an `Int`: a view of a plain `Int` is that `Int`'s value, so the
    // comparisons of the operator traits, which take their operands by view, are the intrinsics.
    let param_scalar_of = |ty: TypeId| match program.types.get(ty) {
        Ty::Ref(RefMode::View, inner) if matches!(program.types.get(inner), Ty::Int) => {
            Some(Scalar::Int)
        }
        _ => scalar_of(ty),
    };
    let Some(ret) = ret else { return Ok(None) };
    let Some(param_tys) = params.iter().map(|p| p.ty).collect::<Option<Vec<TypeId>>>() else {
        return Ok(None);
    };
    let params_ok = param_tys
        .iter()
        .zip(row.params)
        .all(|(&ty, want)| param_scalar_of(ty) == Some(*want));
    if !(params_ok && scalar_of(ret) == Some(row.ret)) {
        return Err(Box::new(
            Diagnostic::new(
                Code::TypeMismatch,
                format!("intrinsic `{name}` has the wrong signature"),
            )
            .with_primary(span, "this declaration's types are not the runtime's")
            .with_note(format!("the signature of `{name}` is {expected}")),
        ));
    }
    Ok(Some(row.prim))
}

/// The surface name of a scalar, as a signature in a diagnostic writes it.
fn scalar_name(scalar: Scalar) -> &'static str {
    match scalar {
        Scalar::Int => "Int",
        Scalar::Bool => "Bool",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_unique_and_round_trip() {
        for row in TABLE {
            assert_eq!(Primitive::from_name(row.name), Some(row.prim));
            assert_eq!(row.prim.name(), row.name);
            assert_eq!(TABLE.iter().filter(|r| r.name == row.name).count(), 1);
        }
        assert_eq!(Primitive::from_name("fadd"), None);
    }
}
