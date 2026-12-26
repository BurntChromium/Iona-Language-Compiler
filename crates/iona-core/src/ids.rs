//! Typed 32-bit ids. Each id is a newtype, so an index of one kind cannot be used as another.

macro_rules! id {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);

        impl $name {
            /// The id with the given index. Callers keep indices below `u32::MAX`.
            pub fn new(index: usize) -> Self {
                $name(u32::try_from(index).expect("id index fits in u32"))
            }

            /// The index as a `usize`, for addressing a table.
            pub fn index(self) -> usize {
                self.0 as usize
            }

            /// The raw value.
            pub fn raw(self) -> u32 {
                self.0
            }
        }
    };
}

id! {
    /// A top-level definition: a data type, a constructor, a function or an intrinsic.
    DefId
}
id! {
    /// An interned type. Equal types have equal ids within one [`Types`](crate::Types).
    TypeId
}
id! {
    /// An interned name used as a selector: a field or method name, indexed in [`Program::symbols`].
    SymbolId
}
id! {
    /// A node of one body's core, indexed by its position in the postorder arrays.
    NodeId
}
id! {
    /// A local binding of one body. Parameters take the first ids, in order.
    LocalId
}
