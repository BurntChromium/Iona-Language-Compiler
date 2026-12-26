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
    Ne,
    Lt,
    Le,
    Ltu,
    Leu,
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
        prim: Primitive::Ne,
        name: "ne",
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
    Row {
        prim: Primitive::Leu,
        name: "leu",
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
