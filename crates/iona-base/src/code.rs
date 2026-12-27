//! Diagnostic codes. Each code names the rule that was broken, never the phase that found it.

use std::fmt;

/// Whether a diagnostic is an error, which fails the compilation, or a warning, which does not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    /// The word that starts a rendered diagnostic.
    pub fn word(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

/// Declares every code once. The enum, `Code::ALL`, the names, the severities and the
/// explanations are all generated from this table, so they cannot drift apart.
macro_rules! codes {
    ($( $variant:ident => $name:literal, $severity:ident, $explanation:expr; )+) => {
        /// A diagnostic code.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Code {
            $( $variant, )+
        }

        impl Code {
            /// Every code, in declaration order.
            pub const ALL: &'static [Code] = &[ $( Code::$variant, )+ ];

            /// The kebab-case name, as shown in brackets and accepted by `iona explain`.
            pub fn name(self) -> &'static str {
                match self {
                    $( Code::$variant => $name, )+
                }
            }

            /// Whether the code is an error or a warning.
            pub fn severity(self) -> Severity {
                match self {
                    $( Code::$variant => Severity::$severity, )+
                }
            }

            /// A short account of the rule, with a small example.
            pub fn explanation(self) -> &'static str {
                match self {
                    $( Code::$variant => $explanation, )+
                }
            }

            /// The code with the given name, if there is one.
            pub fn from_name(name: &str) -> Option<Code> {
                Code::ALL.iter().copied().find(|code| code.name() == name)
            }
        }
    };
}

codes! {
    SyntaxError => "syntax-error", Error, concat!(
        "The source is not in a form the parser accepts. The parser reports the place where it ",
        "could not go on, which is usually a piece of punctuation that is missing or extra just ",
        "before that place.\n\n",
        "For example, a bracket that is opened and never closed leaves the parser at the end of ",
        "the file, still expecting more text.\n",
    );
    UnknownName => "unknown-name", Error, concat!(
        "A name is used where no definition of that name can be seen. The name must be spelled ",
        "as its definition is spelled, and the definition must be visible at the place of use.\n\n",
        "For example, a use of `lenght` when the only definition is `length` reports `lenght` as ",
        "unknown. The fix is to correct the spelling.\n",
    );
    TypeMismatch => "type-mismatch", Error, concat!(
        "A value is used where a value of a different type is expected. Each expression has one ",
        "type, and a position such as an argument, a field, a pattern or a branch of a match ",
        "expects one type. The label on the expected type shows where that expectation comes from.\n\n",
        "For example, passing `(copy p)` where the parameter is declared `(ref view Point)` is a ",
        "mismatch: `copy` gives a `Point`, and the parameter wants a reference to one.\n",
    );
    DuplicateName => "duplicate-name", Error, concat!(
        "A name is declared twice in the same scope. Top-level types, constructors, functions and ",
        "intrinsics each have one name, and a pattern or parameter list binds each name once.\n\n",
        "For example, two functions both named `total` in one file. Rename one of them, or remove ",
        "the one that is not wanted.\n",
    );
    WrongArgumentCount => "wrong-argument-count", Error, concat!(
        "A call, a constructor application or a constructor pattern gives a different number of ",
        "arguments or fields than its declaration has. The label on the declaration shows how many ",
        "it expects.\n\n",
        "For example, `(new Pair x)` for a `Pair` declared with two fields is missing its second ",
        "field.\n",
    );
    UseAfterMove => "use-after-move", Error, concat!(
        "A value is used after it was moved. A move hands the value to its new place, and the ",
        "name it came from no longer holds anything, so every later use of that name is an error.\n\n",
        "For example, `(call add (move p) (copy p.x))` moves `p` into the first argument and then ",
        "reads a field of it. Copy the value before the move, or use it before the move.\n",
    );
    UseAfterKill => "use-after-kill", Error, concat!(
        "A reference is used after the place it points into was changed or given away. A write ",
        "changes the value at a place, so references to parts of that value may no longer point at ",
        "what they did. A move or the end of a scope gives the value away, and every reference into ",
        "it ends with it.\n\n",
        "For example, `head` borrows the field `xs.head`, then `xs` is moved, then `head` is read. ",
        "Read the reference before the change, or borrow the place again after it.\n",
    );
    PartialMove => "partial-move", Error, concat!(
        "A field of a value is moved out of it, leaving the rest of the value half gone. Only a ",
        "whole value can be moved, because the rest of its fields would have no owner.\n\n",
        "For example, `(move p.x)` on a record `p` is rejected. Copy the field with `copy`, or move ",
        "the whole record.\n",
    );
    MoveOutOfReference => "move-out-of-reference", Error, concat!(
        "A field is moved out through a reference. A reference does not own the value it points ",
        "to, so it cannot give up a part of that value.\n\n",
        "For example, `(move r.v)` where `r` is a reference to a record. Copy the field with `copy`, ",
        "or borrow it with `view` or `edit`.\n",
    );
    EditThroughView => "edit-through-view", Error, concat!(
        "A write, or an edit reference, is made through a view reference. A view reference lets ",
        "its holder read the place and nothing else, so no write may go through it.\n\n",
        "For example, `(assign r.v 1)` where `r` is `(ref view Box)`. Declare the parameter as ",
        "`(ref edit Box)` if the function must write, or copy the value out to change it.\n",
    );
    ReferenceEscapes => "reference-escapes", Error, concat!(
        "A reference outlives the value it points into. A value is dropped when its scope ends, ",
        "so a reference into it cannot leave that scope, and a function can only return a reference ",
        "into a reference it was given.\n\n",
        "For example, a function that declares a local `n` and returns `(view n)` returns a reference ",
        "to a value that is dropped when the function returns.\n",
    );
    StoredReference => "stored-reference", Error, concat!(
        "A data declaration has a field whose type is a reference. References are second class: ",
        "they can be passed to functions and returned, but they cannot be kept in data.\n\n",
        "For example, `(data Holder (H (r (ref view Box))))` is rejected. Store the value, or pass ",
        "the reference to the function that needs it.\n",
    );
    OwnedSlice => "owned-slice", Error, concat!(
        "A slice is owned where it must be borrowed. A `Slice[T]` views the elements of a buffer, ",
        "and owns nothing, so it is only ever a reference to one. A parameter, a field, an ",
        "associated type or a type argument cannot hold a `Slice[T]` that is not behind a reference.\n\n",
        "For example, `(fn f (s Slice[Int]) -> Int)` is rejected. Write `view Slice[Int]` instead.\n",
    );
    NotDisjoint => "not-disjoint", Error, concat!(
        "Two arguments may refer to overlapping places, but the function declares its parameters ",
        "disjoint. A function that declares `disjoint` relies on its two reference parameters ",
        "never naming the same place, so the call must pass places that do not overlap.\n\n",
        "For example, `(call swap (edit p.a) (edit p.a))` passes the same field twice to a function ",
        "declared `(disjoint a b)`.\n",
    );
    NotCopyable => "not-copyable", Error, concat!(
        "A value of a type with no copy is copied. Copying needs every part of a value to be ",
        "copyable, and a type with a part that can only be moved cannot be copied.\n\n",
        "Move the value instead, or use a copyable type. Every type in the current language is ",
        "copyable, so this is reported only once such a type exists.\n",
    );
    NonExhaustiveMatch => "non-exhaustive-match", Error, concat!(
        "A match does not cover every value of the matched type. Each arm names a constructor or a \
         literal, and some value of the type matches none of them: a constructor with no arm, an \
         integer other than the literals, or a nested pattern that leaves a combination of its \
         parts unmatched.\n\n",
        "Add an arm for the missing case, or a catch-all `_` arm, which matches every value no \
         earlier arm matches.\n",
    );
    RefutableLet => "refutable-let", Error, concat!(
        "A `let` binds a pattern that some values of the type do not match. A `let` can only \
         destructure a value whose type has one constructor, with patterns that match every value \
         of their parts: a literal, or a constructor of a type with several, cannot be bound by a \
         `let`.\n\n",
        "Match the value with a `match` instead, which says what happens for each case, or bind \
         the whole value to a name and take its parts with field access.\n",
    );
    MatchTooComplex => "match-too-complex", Error, concat!(
        "A match cannot be checked by the compiler. Either its exhaustiveness check runs over the \
         compiler's budget, because it nests several constructor patterns, so the number of \
         combinations grows with each level, or a pattern nests more than 256 constructors.\n\n",
        "For the budget, add a catch-all `_` arm, which makes the match exhaustive without checking \
         the nesting. A pattern nested past 256 levels needs splitting into smaller matches, since a \
         catch-all arm does not change its depth.\n",
    );
    LangItem => "lang-item", Error, concat!(
        "A `lang` marker names a declaration that the compiler's rules depend on, such as the \
         type marked `unit` or `bool`. Only the standard library may write one. Each role is \
         marked once, by one declaration, and the marked type has the shape its role needs.\n\n",
        "For example, `lang \"unit\" pub type Unit { | Unit Int }` is reported, because a unit \
         type has no fields. A `lang` marker in a program's own file is reported as well: the \
         program declares its own types without a role, which the compiler does not look for.\n",
    );
    Frame => "frame", Error, concat!(
        "A function's frame would need more registers than the machine has. A function's \
         parameters, its scratch registers and the widest argument list of its calls must fit \
         in the frame's 256 registers.\n\n",
        "A function may have at most 251 parameters. A call may pass at most 252 minus the \
         caller's own parameter count in arguments, because the caller's frame also holds its \
         parameters and its scratch registers. Pass fewer values, or group some of them in a \
         constructor value, which is one argument.\n",
    );
    UnterminatedString => "unterminated-string", Error, concat!(
        "A string literal is not closed on the line where it starts. Strings are one line long, so ",
        "the closing quote must come before the end of the line.\n\n",
        "For example, `\"hello` with no closing quote. Add the quote, or split the text.\n",
    );
    BadEscape => "bad-escape", Error, concat!(
        "A backslash in a string is not followed by one of the escapes the language has: `\\\\`, ",
        "`\\\"`, `\\n`, `\\r`, `\\t` and `\\u{…}`, where the braces hold one to six hex digits.\n\n",
        "For example, `\\q` is not an escape. Write the character itself, or one of the listed escapes.\n",
    );
    InvalidUnicodeScalar => "invalid-unicode-scalar", Error, concat!(
        "A `\\u{…}` escape names a number that is not a Unicode scalar value. Scalar values are the ",
        "code points up to 10FFFF, except the surrogates D800 to DFFF.\n\n",
        "For example, `\\u{D800}` is rejected. Use a code point outside the surrogate range.\n",
    );
    BadNumber => "bad-number", Error, concat!(
        "A number literal is malformed. Underscores may appear only between two digits, a hexadecimal ",
        "literal needs at least one digit after `0x`, and a float has digits on both sides of its point.\n\n",
        "For example, `1_` and `0x` are rejected, and `1_000` is accepted.\n",
    );
    NumberTooLarge => "number-too-large", Error, concat!(
        "An integer literal is larger than the largest 64-bit signed integer. The one value just past ",
        "that range, 9223372036854775808, is valid only directly after a prefix `-`, which makes the ",
        "smallest integer.\n\n",
        "For example, `-9223372036854775808` is accepted, and `9223372036854775808` is not.\n",
    );
    UnexpectedCharacter => "unexpected-character", Error, concat!(
        "A character appears that is not part of the language's text: not a letter, digit, string, ",
        "comment or punctuation mark the language uses. Names are ASCII.\n\n",
        "For example, `@` or `é` in a name is rejected. Remove the character.\n",
    );
    NestingTooDeep => "nesting-too-deep", Error, concat!(
        "Parentheses, blocks, or other nested constructs go deeper than the parser's limit of 256 ",
        "levels. The limit keeps the compiler's own stack bounded whatever the input.\n\n",
        "Split the deeply nested expression into named parts with `let`, or into separate functions.\n",
    );
    MissingModule => "missing-module", Error, concat!(
        "An `import` names a module that is not in the package or the standard library. A module ",
        "`a.b` is the file `a/b.iona` under the package's source root, and a path that starts with ",
        "`std` names a module of the standard library.\n\n",
        "For example, `import util.strings` needs a file `util/strings.iona` next to the entry file. ",
        "Check the spelling of the path, or create the file.\n",
    );
    ImportCycle => "import-cycle", Error, concat!(
        "Modules import each other in a cycle: a module depends on itself through its imports. ",
        "Each module needs its imports to be checked first, so a cycle has no order in which to ",
        "check its modules.\n\n",
        "For example, `a` imports `b` and `b` imports `a`. Move the declarations both need into a ",
        "third module that neither of them imports back.\n",
    );
    PrivateAccess => "private-access", Error, concat!(
        "A name is used from another module, and its declaration is not `pub`. Only `pub` ",
        "declarations are visible outside their module. The constructors and fields of a `pub` ",
        "type are visible too, unless the type is `opaque`, which hides them.\n\n",
        "For example, `util.helper` is rejected when `helper` is declared without `pub`. Mark the ",
        "declaration `pub`, or use a `pub` function that calls it.\n",
    );
    PubImportNeedsList => "pub-import-needs-list", Error, concat!(
        "A `pub import` re-exports names, so it must say which names with a `with` list. A ",
        "re-export without a list would publish every name of the module, and the list is what ",
        "says which names a module offers.\n\n",
        "For example, `pub import std.option` is rejected; write `pub import std.option with ",
        "Option, Some, None` to re-export the three names.\n",
    );
    MissingBody => "missing-body", Error, concat!(
        "A function is declared without a body, which is allowed only in two places: the standard ",
        "library, where the body is provided by the compiler, and a trait, where it declares a ",
        "method that each implementation must write. Anywhere else a function needs its `= ...`.\n\n",
        "For example, `fn size (x : Int) -> Int` in a user module is rejected. Write the body after ",
        "`=`, or remove the function.\n",
    );
    MissingResultType => "missing-result-type", Error, concat!(
        "A `pub` function does not write its result type. Other modules see only the signature, ",
        "so the result type of a public function must be written, not inferred from its body.\n\n",
        "For example, `pub fn double (x : Int) = x + x` is rejected. Write `-> Int` after the ",
        "parameters.\n",
    );
    LangOutsideStd => "lang-outside-std", Error, concat!(
        "A `lang` marker is written outside the standard library. A `lang` marker names a type ",
        "that the compiler's rules depend on, so only the standard library may mark one.\n\n",
        "For example, `lang \"bool\" pub type Flag { | Off | On }` in a user module is rejected. ",
        "Declare an ordinary type instead.\n",
    );
    LangRoleUnknown => "lang-role-unknown", Error, concat!(
        "A `lang` marker names a role the compiler does not know. The roles are fixed by the ",
        "compiler, and each marks one type of the standard library.\n\n",
        "For example, `lang \"maybe\"` is rejected, because there is no such role. Check the ",
        "spelling against the roles the compiler defines.\n",
    );
    LangRoleDuplicate => "lang-role-duplicate", Error, concat!(
        "Two declarations are marked with the same `lang` role. A role is found by its marker, so ",
        "it must name exactly one declaration.\n\n",
        "For example, two types marked `lang \"bool\"` are rejected. Keep the marker on one of ",
        "them.\n",
    );
    LangRoleMissing => "lang-role-missing", Error, concat!(
        "A role the compiler needs has no declaration marked with it in the standard library. ",
        "Without the declaration, the rules that use the role cannot be checked.\n\n",
        "This is reported against the standard library, so it means the library and the compiler ",
        "disagree. Mark the declaration that the role names.\n",
    );
    LangRoleShape => "lang-role-shape", Error, concat!(
        "A `lang` marker is on a declaration whose shape its role does not allow. The `bool` role ",
        "marks a type with the two constructors `False` and `True`, in that order. The `unit` role ",
        "marks a type with one value, a record with no fields or a sum with one constructor with no ",
        "fields.\n\n",
        "For example, `lang \"bool\"` on a type with three constructors is rejected.\n",
    );
    AmbiguousConstructor => "ambiguous-constructor", Error, concat!(
        "A constructor name is shared by several sum types, and the place it is used does not say \
         which one is meant. A use of the bare name takes the constructor of the type expected \
         there, and a use with no expected type, or with one none of the candidates belongs to, \
         cannot be resolved.\n\n",
        "For example, `Other` is a constructor of both `A` and `B`, and `(f Other)` where `f` takes \
         a `B` picks `B.Other`. Write `Type.Ctor`, such as `A.Other`, to name a constructor \
         without an expected type.\n",
    );
    TypeAnnotationNeeded => "type-annotation-needed", Error, concat!(
        "A type cannot be inferred from the program, so the compiler asks for an annotation. A \
         private function may leave out its result type, and the type is then taken from its \
         body; this is reported when the body does not settle the type, such as a function that \
         only calls itself.\n\n",
        "For example, `fn f () = f ()` has no value to take its result type from. Write the result \
         type, such as `-> Int`.\n",
    );
    InferredRowWithoutBody => "inferred-row-without-body", Error, concat!(
        "A function without a body declares `!!`. The row of `!!` is inferred from the body, and a ",
        "function without one, such as an intrinsic or a trait's required method, has no body to ",
        "infer it from. Its row is the one it declares.\n\n",
        "For example, `fn read_all () -> Int !!` with no body is rejected. Write the row, such as ",
        "`! {fs.read}`, or leave it out for no effects.\n",
    );
    UndeclaredEffect => "undeclared-effect", Error, concat!(
        "A function performs an effect that its row does not declare. The row of a function that ",
        "writes one is checked against the labels it declares: every label a call brings in must be ",
        "allowed by a label of the declared row. The label on the call says which effect it ",
        "performs, and the label on the declaration names the row it has.\n\n",
        "For example, a function declared with no effects that calls a function performing ",
        "`fs.read` is rejected at that call. Declare the label, or remove the call.\n",
    );
    NotSupportedYet => "not-supported-yet", Error, concat!(
        "The program uses a language feature that the compiler does not implement yet. The message ",
        "names the roadmap item that adds it, and the rest of the program is still checked.\n\n",
        "For example, a lambda `fn x -> x` is rejected until closures arrive, in roadmap item 10f.\n",
    );
    PolymorphicRecursion => "polymorphic-recursion", Error, concat!(
        "A generic function calls itself, or a function in its recursive group, at type arguments \
         that are not its own parameters. Each function of a recursive group is checked at its own \
         type parameters, so the types of the instances it needs are the ones it was given, and \
         the compiler can enumerate them. A call that builds a larger type from a parameter, such \
         as `f(Pair[A])` inside `f[A]`, would need an instance of `f` at a type that is larger \
         than the one it has, without end.\n\n",
        "For example, `fn f[A] (x : A) -> Int = f (Some x)` is rejected. Pass the function's own \
         parameter, as `f x` does, or call a type that does not depend on the parameters.\n",
    );
    UnboundedType => "unbounded-type", Error, concat!(
        "A data type with a type parameter contains itself at a larger argument, as in \
         `type T[A] { | Leaf | Node T[T[A]] }`. Each use of `T` at a type would need `T` at a \
         bigger type, and so on without end, so the compiler cannot enumerate the types that \
         `T` stands for.\n\n",
        "Make the recursive occurrence use the parameters as they are, as `Node T[A]` does, or \
         hold the larger type in a type that is declared apart.\n",
    );
    MissingField => "missing-field", Error, concat!(
        "A record literal or a record pattern does not name every field of its constructor. Each ",
        "field appears once, so the value or the pattern has all of them.\n\n",
        "For example, `Point { x = 1 }` is rejected when `Point` also has a field `y`.\n",
    );
    UnknownTrait => "unknown-trait", Error, concat!(
        "A name used as a trait is not one. A bound (`where T : Name`) or an implementation (`impl Name for T`)\n",
        "names a trait, and the name is either undeclared or is the name of something else.\n\n",
        "For example, `impl Shower for Point` is rejected when no trait `Shower` is in scope.\n",
    );
    MissingMethod => "missing-method", Error, concat!(
        "An implementation does not define a method its trait declares. Each method of the trait must be\n",
        "given once in the implementation, with the trait's signature.\n\n",
        "For example, an `impl Show for Point` that does not define `show` is rejected when `Show` declares it.\n",
    );
    ExtraMethod => "extra-method", Error, concat!(
        "An implementation defines a method its trait does not declare. A method of an implementation must\n",
        "be one of the trait's, since a call to a method is resolved through the trait.\n\n",
        "For example, an `impl Show for Point` that defines `width`, which `Show` does not declare, is rejected.\n",
    );
    MissingAssocType => "missing-assoc-type", Error, concat!(
        "An implementation does not give a type for an associated type its trait declares. Each associated\n",
        "type of the trait must be given once in the implementation, as `type Name = Type`.\n\n",
        "For example, an `impl Iter for Counter` that does not give `type Item` is rejected when `Iter` declares it.\n",
    );
    ExtraAssocType => "extra-assoc-type", Error, concat!(
        "An implementation gives a type for an associated type its trait does not declare.\n\n",
        "For example, an `impl Iter for Counter` that gives `type Index` is rejected when `Iter` declares only `Item`.\n",
    );
    UnknownAssocType => "unknown-assoc-type", Error, concat!(
        "A projection `S.Name` names an associated type that no trait bounding `S` declares, or that two\n",
        "such traits both declare. A projection is resolved through the bounds of its type parameter.\n\n",
        "For example, `S.Item` is rejected in a function whose `S` has no bound declaring `Item`.\n",
    );
    AssocTypeReference => "assoc-type-reference", Error, concat!(
        "An associated type is given a reference type. A projection stands for a type of its own, so a\n",
        "reference cannot be the value of an associated type; a reference is a parameter's mode, not a type.\n\n",
        "For example, `type Item = view Point` is rejected.\n",
    );
    SignatureMismatch => "signature-mismatch", Error, concat!(
        "An implementation's method has a different signature from the trait's. The parameters and the\n",
        "result must be the trait's with `Self` replaced by the type the implementation is for.\n\n",
        "For example, `fn show (self : view Point) -> Int` does not implement a `show` that returns `String`.\n",
    );
    DuplicateImpl => "duplicate-impl", Error, concat!(
        "A trait is implemented twice for the same type. Coherence needs at most one implementation of a\n",
        "trait for each type, so that every use of the trait at a type has one meaning.\n\n",
        "For example, two `impl Show for Point` are rejected; the second is reported.\n",
    );
    OrphanImpl => "orphan-impl", Error, concat!(
        "An implementation is written in a module that defines neither its trait nor its type. An\n",
        "implementation lives with its trait or with its type, so a module that imports both cannot\n",
        "receive a second implementation from elsewhere.\n\n",
        "For example, a module that implements the standard library's trait for a type of another module is rejected.\n",
    );
    TraitNotImplemented => "trait-not-implemented", Error, concat!(
        "A type is used where a trait is required, and it does not implement the trait. A generic function\n",
        "that bounds a type parameter by a trait can be called only at types that implement it, and a\n",
        "method of a trait can be called only on a type that implements the trait.\n\n",
        "For example, `show_all (Point { x = 1 })` is rejected when `Point` has no `impl Show`.\n",
    );
    SupertraitCycle => "supertrait-cycle", Error, concat!(
        "A trait is its own supertrait, through a chain of supertraits. A trait's supertraits are the traits\n",
        "its implementations need, and each trait is implemented before its subtraits, so a cycle has no\n",
        "order in which to implement them.\n\n",
        "For example, `trait A where Self : B` and `trait B where Self : A` are rejected.\n",
    );
    PatersonCondition => "paterson-condition", Error, concat!(
        "A bound in an implementation's `where` clause is on a type parameter that the implementation's\n",
        "head does not mention. Each bound must be on a parameter of the head, so that the implementation\n",
        "for a type says which evidence its bounds need, and the solver for the bounds gets smaller at each step.\n\n",
        "For example, `impl[A, B] Show for Box[A] where B : Show` is rejected: `B` does not occur in `Box[A]`.\n",
    );
    AmbiguousMethod => "ambiguous-method", Error, concat!(
        "A method name is declared by two traits that the type implements, so a call does not say which one\n",
        "is meant. The name of a method must be unique among the traits a type implements.\n\n",
        "For example, `x.show ()` is rejected when both `Show` and `Describe` declare `show` and `x` implements both.\n",
    );
    UnprovenTermination => "unproven-termination", Error, concat!(
        "A recursive function does not show that each of its recursive calls passes a smaller argument, \
         on some parameter, along every cycle of calls. A part taken from a constructor's payload is \
         smaller than the value it came from, and an argument that is the parameter itself is not \
         smaller. A call through a trait method is not checked yet, so a cycle through one is rejected.\n\n",
        "For example, `fn len (xs : List) = match xs { Nil => 0, Cons (_, t) => 1 + len t }` is \
         accepted, since `t` is a payload of `xs`, but `fn f (n : Int) = f (n + 1)` is rejected.\n",
    );
    TerminationTooComplex => "termination-too-complex", Error, concat!(
        "The size-change check of a recursive group needs more call matrices than its budget. The \
         check closes the matrices of the calls within the group under composition, and a group whose \
         closure passes the budget cannot be checked. The message names the group.\n\n",
        "The group is recursive; splitting it so that fewer functions call each other, or simplifying \
         its calls, lets the check finish.\n",
    );
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_unique_kebab_case_and_round_trip() {
        for &code in Code::ALL {
            let name = code.name();
            assert!(!name.is_empty());
            assert!(
                name.chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-'),
                "{name} is not kebab case"
            );
            assert_eq!(Code::from_name(name), Some(code));
            assert!(!code.explanation().is_empty());
        }
        let mut names: Vec<&str> = Code::ALL.iter().map(|c| c.name()).collect();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), Code::ALL.len());
    }

    #[test]
    fn unknown_names_are_not_codes() {
        assert_eq!(Code::from_name("no-such-code"), None);
        assert_eq!(Code::from_name(""), None);
    }

    #[test]
    fn severity_words() {
        assert_eq!(Severity::Error.word(), "error");
        assert_eq!(Severity::Warning.word(), "warning");
    }
}
