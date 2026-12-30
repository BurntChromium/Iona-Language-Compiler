//! The read program: its definitions and the core body of each function.
//!
//! A [`Body`] is the core of one function as parallel arrays in postorder. Children come
//! before their parent, in evaluation order, so the children of a node are the subtrees that
//! end just before it. A node's subtree is the `size` nodes that end at its own index, so a
//! node's first child is at `index + 1 - size` and each child's subtree ends where the next
//! begins. Nothing in the body stores child indices.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use iona_base::Span;

use crate::effects::{Atom, AtomId, Effects};
use crate::ids::{DefId, SymbolId, TypeId};
use crate::intrinsic::Primitive;
use crate::lang::LangItems;
use crate::types::{RefMode, Ty, Types};

/// What a node is. The kinds are the core's table, restricted to the forms the reader makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// An integer literal. Payload: index into [`Body::literals`].
    Lit,
    /// The root of a path occurrence. Payload: the local.
    Local,
    /// A field of the record above it. Payload: the field index.
    Field,
    /// A call of a function or intrinsic. Payload: its definition. Children: the arguments.
    Call,
    /// A constructor application. Payload: the constructor. Children: the fields.
    Construct,
    /// `x.name`, a field or a method read without arguments, on a value whose type Infer decides.
    /// Payload: the symbol ([`Program::symbols`]). Children: the receiver. Only desugared programs
    /// contain it; a later pass replaces it with a field access or a call.
    Member,
    /// `x.name args`, a method call whose receiver's type Infer decides. Payload: the symbol.
    /// Children: the receiver, then the arguments. Only desugared programs contain it.
    Method,
    /// A pipe stage whose bare name may be a method of the piped value. Payload: offset in
    /// [`Body::extra`] of the symbol, then the function the name resolved to, or
    /// [`NO_CANDIDATE`]. Children: the piped value, then the arguments. Infer calls the method of
    /// the value's type with that name when there is one, and otherwise the candidate. Only
    /// desugared programs contain it.
    PipeName,
    /// A constructor application whose constructor name is shared by several sum types, so that
    /// the constructor is not yet known. Payload: offset in [`Body::extra`] of the candidate list.
    /// Children: the fields. Only desugared programs contain it; Infer picks the candidate of the
    /// expected type and writes a [`Kind::Construct`] in its place.
    CtorChoice,
    /// Marks the start of a `let`. No children, no effect at run time.
    LetIntro,
    /// `let`. Payload: offset in [`Body::extra`] of its bound locals. Children: the marker,
    /// the value, the pattern, the body. The pattern is checked after the value.
    Let,
    /// Writes a place. Children: the target path, the value.
    Assign,
    /// Sequencing. Children: the first, which is unit, then the second.
    Seq,
    /// Marks the start of a match arm. No children, no effect at run time.
    ArmIntro,
    /// One arm of a match. Payload: offset in [`Body::extra`] of its bound locals. Children:
    /// the marker, the pattern, the body.
    Arm,
    /// A match. Payload: the number of arms. Children: the scrutinee, then the arms.
    Match,
    /// Leaves the function early, with its child as the function's result: the `Err` of a `?`.
    /// Children: the value. The path ends here. Each arm that holds a `Exit` contributes nothing to
    /// the state after its match, and the locals the path still holds are released by the back end
    /// before it exits, as at a tail call.
    Exit,
    /// A total counted loop over a half-open integer range `[start, end)`.
    /// Payload: the loop variable's local index. Children: `start`, `end`, `body`.
    /// Evaluates to `Unit`.
    For,
    /// A scoped host resource provider override: `with resource = provider { body }`.
    /// Payload: the resource's index in [`Program::resources`]. Children: `provider`, `body`.
    /// Evaluates to `body`'s result with `provider` installed for `resource`.
    With,
    /// A top-level function referenced as a first-class value (callback argument, branch arm, etc.).
    /// Payload: the function's [`DefId`]. No children.
    FnRef,
    /// A closure value instantiating a lifted lambda [`DefId`] with its captured locals.
    /// Payload: the lifted closure [`DefId`]. Children: the captured values in capture order.
    Closure,
    /// An indirect call through a value of type [`Ty::Fn`].
    /// Payload: 0. Children: the callee expression, followed by its arguments.
    CallValue,
    /// A pattern binding one local. Payload: the local. A `_` pattern is a `PVar` on an
    /// anonymous local, so that Own sees the value it takes.
    PVar,
    /// A pattern for one integer. Payload: index into [`Body::literals`].
    PLit,
    /// A constructor pattern. Payload: the constructor. Children: the sub-patterns.
    PCtor,
    /// A constructor pattern whose constructor name is shared, as [`Kind::CtorChoice`] is for
    /// expressions. Payload: offset in [`Body::extra`] of the candidate list. Children: the
    /// sub-patterns. Infer replaces it with a [`Kind::PCtor`].
    PCtorChoice,
}

impl Kind {
    /// Whether a node of this kind is a place: a local or a field path, which a match or a
    /// reference reads where it stands rather than as a value.
    pub fn is_place(self) -> bool {
        matches!(self, Kind::Local | Kind::Field)
    }
}

/// How a path occurrence uses its place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseMode {
    Move,
    Copy,
    View,
    Mut,
}

/// Why a path occurrence in a checked surface body moves its value. Decided with the use modes,
/// and read by Own to say why a moved value was moved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MoveWhy {
    /// Passed by value to a parameter of this function or intrinsic.
    Argument { callee: DefId },
    /// Stored in a field of this constructor.
    Field { ctor: DefId },
    /// The value of a `let`.
    LetValue,
    /// The result of the function.
    Result,
    /// The value assigned to a place.
    Assigned,
    /// The value of a sequence's first part, which is then dropped.
    Discarded,
    /// The scrutinee of a match, moved because an arm moves a binder.
    Scrutinee,
}

/// A local that Own releases after a match, because some arm moved or dropped it and another
/// left it owned. Own's residue: the interpreter empties the local when the match ends, and does
/// nothing else.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchDrop {
    /// The match's node.
    pub matched: u32,
    pub local: u32,
}

/// The instantiation of a node with no type arguments: see [`Body::inst`].
pub const NO_INST: u32 = u32::MAX;

/// The evidence of a node that needs none: see [`Body::evid`].
pub const NO_EVIDENCE: u32 = u32::MAX;

/// The evidence a generic use takes for one of its bounds: a bound of the enclosing function, by its
/// index among the function's bounds, or the implementation of the bound's trait for the type it is
/// used at. Infer chooses it once; no later pass selects one.
///
/// An implementation may have parameters of its own (`impl[A] Show for Box[A]`). Its evidence names
/// the types its parameters take, and the evidence of each of its own bounds, so a term is a tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Evidence {
    /// Bound `k` of the function the use is in.
    Param(u32),
    /// An implementation, a [`DefKind::Impl`] definition, applied to `args`, one type for each of its
    /// parameters in order, with `subs` the evidence of each of its bounds in order.
    Impl {
        implementation: DefId,
        args: Vec<TypeId>,
        subs: Vec<Evidence>,
    },
}

/// The candidate of a [`Kind::PipeName`] that names no function: the name is only a method.
pub const NO_CANDIDATE: u32 = u32::MAX;

/// The payload of a [`Kind::Seq`] that sequences a piped value before a callee with no parameters.
/// Its first child is the piped value, which must be `()` to be passed on as no argument; any
/// other value is a pipe into a function that takes none. The payload of every other sequence is 0.
pub const PIPED_SEQ: u32 = 1;

/// The scope of a [`ScopeDrop`] that is the body's: its parameters, dropped when the body ends.
pub const FUNCTION_SCOPE: u32 = u32::MAX;

/// A local that a scope ends still holding a value, and so is dropped there. Own's residue: the
/// owned and reference locals still held when the scope ends, and no others. The scope is the
/// `Let` or `Arm` node that bound the local, or [`FUNCTION_SCOPE`] for a parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopeDrop {
    pub scope: u32,
    pub local: u32,
}

/// The roots of a reference: the locals it borrows from, or, when Own summarized its origins
/// past the cap, every place of the body. A reference with unknown roots is dead after any
/// consumption of an owned local or a reference parameter, which is how Own kills it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefRoots {
    /// Sorted, without repeats, at most as many as the origin cap. A reference parameter is its
    /// own root.
    Locals(Vec<u32>),
    Unknown,
}

/// The roots of a reference-valued node: a value node, or a pattern binder of reference type.
/// Sorted by node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeRoots {
    pub node: u32,
    pub roots: RefRoots,
}

/// One function's core, as parallel arrays indexed by node.
#[derive(Clone, Debug, Default)]
pub struct Body {
    /// The module whose syntax the body was read from. A field read is checked against it.
    pub module: u32,
    pub kind: Vec<Kind>,
    pub payload: Vec<u32>,
    /// The number of nodes in the subtree rooted here, the node itself included.
    pub size: Vec<u32>,
    pub origin: Vec<Span>,
    /// The node's type. For a node of a path chain other than its top, the type of the place.
    pub ty: Vec<TypeId>,
    /// The instantiation of a node that names a generic definition or constructor, or matches one:
    /// the offset in [`Body::extra`] of the type arguments, a count then the arguments in order, or
    /// [`NO_INST`]. Written by inference, once the arguments are known.
    pub inst: Vec<u32>,
    /// The use mode of a path occurrence, on its top node only.
    pub mode: Vec<Option<UseMode>>,
    /// Variable-length payloads: a count, then the entries.
    pub extra: Vec<u32>,
    pub literals: Vec<i64>,
    /// Locals are numbered from zero: the parameters first, in order, then the others.
    pub local_count: u32,
    pub param_count: u32,
    /// The source name of each local, for messages. Parallel to the locals.
    pub local_names: Vec<String>,
    /// Whether each local is a temporary that the ownership pass bound for an expression's value,
    /// which the source does not name. Empty until that pass has run: a local past its end is not
    /// a temporary. See [`Body::is_temporary`].
    pub local_temporary: Vec<bool>,
    /// Own's residue: static uniqueness (`Uniq` vs `Shared`) of each local, decided by V2 `Own`
    /// and carried to SIR/MIR so `uniq` buffers skip the runtime `rc == 1` CoW check.
    pub local_uniq: Vec<crate::Uniq>,
    /// Own's residue: the locals each match releases, sorted by match.
    pub drops: Vec<MatchDrop>,
    /// Own's residue: the locals each scope drops, sorted by scope, then by local in decreasing
    /// order, so that a scope drops its most recent binder first.
    pub scope_drops: Vec<ScopeDrop>,
    /// Own's residue: the owned locals an early exit may still hold, in increasing order. Each is
    /// released once, by the body's shared exit chain, so an exit's releases do not depend on the
    /// exit's place.
    pub exit_locals: Vec<u32>,
    /// Own's residue: the roots of each reference-valued node, sorted by node.
    pub node_roots: Vec<NodeRoots>,
    /// Own's residue: the parameters the result may refer to, sorted. Empty when the result is
    /// not a reference.
    pub returns: Vec<u32>,
    /// Own's residue: the `Assign` nodes whose target holds a value, so the old value is dropped
    /// (`replace`); the others fill an empty target. Sorted.
    pub assigns_full: Vec<u32>,
    /// For each match node: whether it lowers as one switch (`true`) or as a chain of tests. Decided
    /// once, by [`Body::decide_routes`], after the body is checked; the lowering reads it.
    pub flat: Vec<bool>,
    /// For each path occurrence whose inferred use mode is a move: why it moves. Sorted by node.
    /// Written with the modes of a surface body; empty for a textual body, whose modes are written.
    pub move_why: Vec<(u32, MoveWhy)>,
    /// The nodes whose value is widened to an error union, sorted by node, with the union: a member's
    /// value in a union position (an error of `?`, or a constructor's field of a union type). The
    /// node's own type is the member's; lowering converts it to the union. Written by inference.
    pub widen: Vec<(u32, TypeId)>,
    /// The evidence of each use of a bounded definition, as an offset into [`Body::extra`] of a count
    /// then one pair of words per term (a tag, then the index or definition), or [`NO_EVIDENCE`]. One
    /// entry per node, written by inference once the types the bounds are at are known.
    pub evid: Vec<u32>,
    /// For each `Kind::With` node, the provider type's resolved inherent methods matching the
    /// resource's operations in declaration order. Sorted by node index; decided once by Infer.
    pub with_methods: Vec<(u32, Vec<DefId>)>,
}

impl Body {
    /// Whether a local is a temporary the ownership pass bound, so that a message shows it as a
    /// temporary value rather than by its name.
    pub fn is_temporary(&self, local: usize) -> bool {
        self.local_temporary.get(local).copied().unwrap_or(false)
    }

    /// The resolved provider methods for a `Kind::With` node, in the resource's operation order.
    pub fn with_methods_of(&self, node: usize) -> Option<&[DefId]> {
        let key = node as u32;
        self.with_methods
            .binary_search_by_key(&key, |(n, _)| *n)
            .ok()
            .map(|idx| self.with_methods[idx].1.as_slice())
    }

    /// Decides each match's route: a match is flat when it lowers as one switch, and a chain
    /// otherwise. Called once, after the body is checked.
    pub fn decide_routes(&mut self) {
        for i in 0..self.len() {
            if self.kind[i] == Kind::Match {
                self.flat[i] = is_flat(self, i);
            }
        }
    }

    /// Removes the leaves at the given indices, sorted and distinct, and renumbers the rest. A
    /// removed leaf's ancestors shrink by one node each. Only leaves can go, so no node's children
    /// change except by losing that leaf; the per-node columns move with their nodes.
    pub fn remove_leaves(&mut self, removed: &[usize]) {
        let n = self.len();
        let mut gone = vec![0usize; n + 1];
        let mut is_gone = vec![false; n];
        for &i in removed {
            debug_assert!(self.size[i] == 1, "only a leaf is removed");
            is_gone[i] = true;
        }
        for i in 0..n {
            gone[i + 1] = gone[i] + usize::from(is_gone[i]);
        }
        let kept: Vec<usize> = (0..n).filter(|&i| !is_gone[i]).collect();
        // A widened node that is kept moves down by the leaves removed before it; order is kept.
        let widen: Vec<(u32, TypeId)> = self
            .widen
            .iter()
            .filter(|&&(node, _)| !is_gone[node as usize])
            .map(|&(node, ty)| (node - gone[node as usize] as u32, ty))
            .collect();
        let mut out = Body {
            module: self.module,
            extra: std::mem::take(&mut self.extra),
            literals: std::mem::take(&mut self.literals),
            local_count: self.local_count,
            param_count: self.param_count,
            local_names: std::mem::take(&mut self.local_names),
            drops: std::mem::take(&mut self.drops),
            scope_drops: std::mem::take(&mut self.scope_drops),
            exit_locals: std::mem::take(&mut self.exit_locals),
            node_roots: std::mem::take(&mut self.node_roots),
            returns: std::mem::take(&mut self.returns),
            assigns_full: std::mem::take(&mut self.assigns_full),
            move_why: std::mem::take(&mut self.move_why),
            widen,
            ..Body::default()
        };
        for &i in &kept {
            let first = i + 1 - self.size[i] as usize;
            let size = self.size[i] as usize - (gone[i + 1] - gone[first]);
            out.kind.push(self.kind[i]);
            out.payload.push(self.payload[i]);
            out.size.push(size as u32);
            out.origin.push(self.origin[i]);
            out.ty.push(self.ty[i]);
            out.inst.push(self.inst[i]);
            out.evid.push(self.evid[i]);
            out.mode.push(self.mode[i]);
            out.flat.push(false);
        }
        *self = out;
    }

    /// Whether a pattern is a catch-all: a variable (a `_` is one), which matches any value. The
    /// exhaustiveness check, the route and the lowering all read the catch-all through this.
    pub fn is_catch_all(&self, pattern: usize) -> bool {
        self.kind[pattern] == Kind::PVar
    }

    /// The top nodes of the children of `i`, left to right. A node's children are the subtrees
    /// that end just before it.
    pub fn children(&self, i: usize) -> Vec<usize> {
        let start = i + 1 - self.size[i] as usize;
        let mut out = Vec::new();
        let mut end = i;
        while end > start {
            let child = end - 1;
            out.push(child);
            end = child + 1 - self.size[child] as usize;
        }
        out.reverse();
        out
    }

    pub fn len(&self) -> usize {
        self.kind.len()
    }

    pub fn is_empty(&self) -> bool {
        self.kind.is_empty()
    }

    /// The index of the body's result: its last node.
    pub fn root(&self) -> Option<usize> {
        self.len().checked_sub(1)
    }

    /// Appends a node whose subtree began at index `start`, so its size is everything since.
    pub fn push(
        &mut self,
        kind: Kind,
        payload: u32,
        origin: Span,
        ty: TypeId,
        mode: Option<UseMode>,
        start: usize,
    ) -> usize {
        let index = self.len();
        self.kind.push(kind);
        self.payload.push(payload);
        self.size.push((index + 1 - start) as u32);
        self.origin.push(origin);
        self.ty.push(ty);
        self.inst.push(NO_INST);
        self.evid.push(NO_EVIDENCE);
        self.mode.push(mode);
        self.flat.push(false);
        index
    }

    /// The evidence a node's use takes, one term per bound of the definition it uses, in the order of
    /// the bounds. Empty when the node has none.
    pub fn evidence(&self, node: usize) -> Vec<Evidence> {
        let at = self.evid[node];
        if at == NO_EVIDENCE {
            return Vec::new();
        }
        let at = at as usize;
        let count = self.extra[at] as usize;
        let mut pos = at + 1;
        (0..count)
            .map(|_| decode_evidence(&self.extra, &mut pos))
            .collect()
    }

    /// Whether a node's use takes any evidence, without reading the terms.
    pub fn has_evidence(&self, node: usize) -> bool {
        let at = self.evid[node];
        at != NO_EVIDENCE && self.extra[at as usize] > 0
    }

    /// Records the evidence of a node, appending its terms to [`Body::extra`]. A node with none keeps
    /// [`NO_EVIDENCE`].
    pub fn set_evidence(&mut self, node: usize, terms: &[Evidence]) {
        if terms.is_empty() {
            return;
        }
        self.evid[node] = self.extra.len() as u32;
        self.extra.push(terms.len() as u32);
        for term in terms {
            encode_evidence(&mut self.extra, term);
        }
    }

    /// The union a node's value is widened to, when it is widened.
    pub fn widened_to(&self, node: usize) -> Option<TypeId> {
        let at = self
            .widen
            .binary_search_by_key(&(node as u32), |&(n, _)| n)
            .ok()?;
        Some(self.widen[at].1)
    }

    /// The entries of a variable-length payload at `offset` in [`Body::extra`].
    pub fn list(&self, offset: u32) -> &[u32] {
        read_list(&self.extra, offset)
    }
}

/// Appends one evidence term to an extra table: a tag and a value, and for an implementation its
/// argument count and arguments, then its count of sub-terms and the sub-terms in order.
fn encode_evidence(extra: &mut Vec<u32>, term: &Evidence) {
    match term {
        Evidence::Param(k) => extra.extend([0, *k]),
        Evidence::Impl {
            implementation,
            args,
            subs,
        } => {
            extra.extend([1, implementation.index() as u32, args.len() as u32]);
            extra.extend(args.iter().map(|arg| arg.raw()));
            extra.push(subs.len() as u32);
            for sub in subs {
                encode_evidence(extra, sub);
            }
        }
    }
}

/// Reads the evidence term at `pos` in an extra table, and moves `pos` past it.
fn decode_evidence(extra: &[u32], pos: &mut usize) -> Evidence {
    let tag = extra[*pos];
    let value = extra[*pos + 1];
    *pos += 2;
    if tag == 0 {
        return Evidence::Param(value);
    }
    let arg_count = extra[*pos] as usize;
    *pos += 1;
    let args = extra[*pos..*pos + arg_count]
        .iter()
        .map(|&arg| TypeId::new(arg as usize))
        .collect();
    *pos += arg_count;
    let sub_count = extra[*pos] as usize;
    *pos += 1;
    let subs = (0..sub_count)
        .map(|_| decode_evidence(extra, pos))
        .collect();
    Evidence::Impl {
        implementation: DefId::new(value as usize),
        args,
        subs,
    }
}

/// Appends a count-prefixed list to an extra table, and returns its offset. [`read_list`] reads it
/// back. Every extra table of the compiler uses this layout.
pub fn push_list(extra: &mut Vec<u32>, items: &[u32]) -> u32 {
    let offset = extra.len() as u32;
    extra.push(items.len() as u32);
    extra.extend_from_slice(items);
    offset
}

/// The entries of the count-prefixed list at `offset` in an extra table.
pub fn read_list(extra: &[u32], offset: u32) -> &[u32] {
    let offset = offset as usize;
    let count = extra[offset] as usize;
    &extra[offset + 1..offset + 1 + count]
}

/// Where a field is hidden by its type's `opaque`: the module that declares the type, by its index,
/// and the module's name, which the diagnostic states.
#[derive(Clone, Debug)]
pub struct Hidden {
    pub module: u32,
    pub module_name: String,
}

/// A named slot: a field of a constructor or a parameter of a function or intrinsic.
#[derive(Clone, Debug)]
pub struct Named {
    /// Set when a field is hidden by its type's `opaque`: a read of it from another module is an error.
    pub hidden: Option<Hidden>,
    pub name: String,
    /// `None` when the declared type has an error, which suppresses checks against it.
    pub ty: Option<TypeId>,
    /// The span of the declared type, which is where a mismatch points.
    pub span: Span,
    /// Optional OxCaml-style boundary qualifier (`unique` / `local`) on function parameters.
    pub qual: crate::BoundaryQual,
}

#[derive(Clone, Debug)]
pub enum DefKind {
    /// A data type and its constructors, in declaration order.
    Data { ctors: Vec<DefId> },
    /// A constructor of `data`, the `index`th in its declaration.
    Ctor {
        data: DefId,
        index: u32,
        fields: Rc<[Named]>,
        /// The declared slot of each named field, by its selector symbol.
        field_index: HashMap<SymbolId, u32>,
    },
    /// A function with no body, implemented by the runtime. `prim` is the primitive the
    /// declaration names; it is absent only when the reader rejected the declaration.
    Intrinsic {
        prim: Option<Primitive>,
        params: Rc<[Named]>,
        ret: Option<TypeId>,
        ret_span: Span,
    },
    /// A function. `body` is absent only when its body had an error, in which case the
    /// program is not run, or when it is a trait's required method, which has no body of its own.
    Fn {
        params: Rc<[Named]>,
        ret: Option<TypeId>,
        ret_span: Span,
        body: Option<Box<Body>>,
    },
    /// A trait, with its own type parameter `Self` as its only parameter. `methods` are its methods, in
    /// declaration order: each is a [`DefKind::Fn`] whose [`Def::owner`] is this trait.
    Trait { methods: Vec<DefId> },
    /// An implementation of `trait_def` for `head`, a data type applied to distinct parameters of the
    /// implementation: `head_params` is the parameter index of each argument of the head, in order. The
    /// implementation's parameters and bounds are its definition's [`Def::params`] and [`Def::bounds`].
    /// `methods` holds the implementation of each method of the trait, in the trait's order; one that
    /// is not written is `None`: a default method of the trait is used, when the trait has one, and
    /// otherwise it is an error reported at the implementation. `supers` is the evidence that the
    /// head implements each bound of a default method after its first, which is the trait's
    /// supertraits, in the order of those bounds. `self_ty` is the head applied to the implementation's
    /// own parameters: what `Self` means in the implementation, and the type its methods are checked at.
    Impl {
        trait_def: DefId,
        head: DefId,
        head_params: Vec<u32>,
        self_ty: TypeId,
        methods: Vec<Option<DefId>>,
        supers: Vec<Evidence>,
    },
}

#[derive(Clone, Debug)]
pub struct Def {
    pub name: String,
    pub span: Span,
    pub kind: DefKind,
    /// The names of the type parameters the definition declares, in order; a parameter's index is
    /// its position here. A constructor's are its data type's, since its fields and its result are
    /// written over the data type's parameters.
    pub params: Vec<SymbolId>,
    /// Whether the definition exists only for the tests: a `test` block's function, or a type the
    /// test runner makes. It is checked like any other definition, and lowered only by the test
    /// runner, so a run of the program pays nothing for it.
    pub test_only: bool,
    /// The trait or implementation the definition is a method of, when it is one.
    pub owner: Option<Owner>,
    /// The trait bounds the definition declares on its type parameters, in the order written. An
    /// evidence parameter of the definition is one bound, by its index here. A trait's required
    /// method is bounded by its trait at `Self`.
    pub bounds: Vec<Bound>,
    /// Capability bounds (`where T: Plain`, `Strict`, `Send`, `Wire`) checked at instantiation.
    /// Stored separately from [`Def::bounds`] so trait-witness indexing stays untouched.
    pub cap_bounds: Vec<(u32, crate::CapBound, Span)>,
    /// The definition's effects: what its source declares, and the row it may perform.
    pub effects: Effects,
    /// Whether this function is marked `partial` (may diverge; excluded from host effect rows).
    pub partial: bool,
}

/// The trait, implementation, or enclosing function a definition belongs to. A trait method names
/// its trait and its position in the trait; an implementation method names its implementation;
/// a lifted closure names the function whose body defines it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    Trait { of: DefId, slot: u32 },
    Impl(DefId),
    Closure { parent: DefId },
}

/// How many associated types a walk may expand, one inside another, before it gives up: an associated
/// type that names itself would otherwise never end. Only expansions count: a type's own structure is
/// finite, so a deep type is not a deep projection.
pub const MAX_PROJECTION_DEPTH: usize = 64;

/// The type an implementation gives an associated type, with what its head's parameters are.
#[derive(Clone, Debug)]
pub struct AssocValue {
    /// The parameter of the implementation that each argument of its head is, in order.
    pub head_params: Vec<u32>,
    /// The number of the implementation's parameters.
    pub params: usize,
    /// The type, in the implementation's parameters.
    pub value: TypeId,
}

/// Builds the substitution environment mapping an implementation's parameters to `args`
/// (for each head parameter position) and `fresh()` for any other parameter. Shared across
/// core normalization, inference, and monomorphization.
pub fn assoc_subst_env<T: Copy>(
    params: usize,
    head_params: &[u32],
    args: &[T],
    mut fresh: impl FnMut() -> T,
) -> Vec<T> {
    let mut subst: Vec<T> = (0..params).map(|_| fresh()).collect();
    for (&index, &arg) in head_params.iter().zip(args) {
        subst[index as usize] = arg;
    }
    subst
}

impl AssocValue {
    /// Delegates to [`assoc_subst_env`] with this implementation's parameter layout.
    pub fn subst_env<T: Copy>(&self, args: &[T], fresh: impl FnMut() -> T) -> Vec<T> {
        assoc_subst_env(self.params, &self.head_params, args, fresh)
    }
}

/// Why a projection does not normalize to a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unnormalized {
    /// The projected type's head has no implementation of the trait.
    NoImpl { trait_def: DefId, head: DefId },
    /// The implementation gives no type for the associated type. The error is reported where the
    /// implementation is written.
    NoValue,
    /// Following the projections does not end.
    Cycle,
}

/// A trait bound of a definition: the type parameter it bounds, by index, and the trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub param: u32,
    pub trait_def: DefId,
    pub span: Span,
}

/// A `test` declaration: its function, the name it is written with, and where it is.
#[derive(Clone, Debug)]
pub struct TestCase {
    /// The function whose result is the test's outcome.
    pub def: DefId,
    /// The string written after `test`, with its escapes read.
    pub name: String,
    /// The span of the declaration's name.
    pub span: Span,
    /// Whether the test is declared in the entry module, which is the module `iona test` runs.
    pub entry: bool,
    /// Whether the block ends in a comparison. Such a test returns the operands with its outcome,
    /// so a failure can show both values.
    pub compare: bool,
}

impl Def {
    /// The number of type parameters the definition declares.
    pub fn arity(&self) -> usize {
        self.params.len()
    }
}

/// A read program: the definitions of all files, and the type table they share.
/// Which front end made a program. The textual form writes every use mode, every reference
/// annotation and every binder's type, so inference checks it strictly and Own keeps its modes.
/// A surface program has none of these, so inference is loose across references and Own decides
/// the modes. The form is set once, by whichever front end read the program.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Form {
    #[default]
    Surface,
    Textual,
}

/// One declared host resource and its operations, in declaration order.
/// Recorded once by desugaring; later layers index by `u32` id, never by name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceDef {
    pub name: SymbolId,
    pub span: Span,
    /// The definitions of the resource's operations (`DefKind::Fn` without body), in order.
    pub ops: Vec<DefId>,
    /// Optional index domain type (`index <Type>` in the resource declaration).
    pub index_ty: Option<DefId>,
    /// Resolved index domain matcher for this resource (computed once by desugaring).
    pub index_kind: crate::IndexKind,
    /// Operation indices marked `commute` (sorted, deduplicated).
    pub commute: Vec<u32>,
}

impl ResourceDef {
    /// Whether two operations on this resource are declared to commute with each other.
    pub fn commutes(&self, op_a: u32, op_b: u32) -> bool {
        self.commute.binary_search(&op_a).is_ok() && self.commute.binary_search(&op_b).is_ok()
    }
}

/// Identifies the resource and operation index of a host operation definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResourceOpInfo {
    pub resource: u32,
    pub op: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub types: Types,
    pub defs: Vec<Def>,
    /// The front end that made the program.
    pub form: Form,
    /// The `main` function, when there is one.
    pub main: Option<DefId>,
    /// The entry module's `main` declaration, whatever it is, when desugaring found one. Inference
    /// checks its signature; [`Program::main`] is set only when it is a function with no parameters.
    pub entry_main: Option<DefId>,
    /// Each definition's 3-tier capability (`Plain`, `Value`, `Strict`), by index. Set by
    /// [`crate::capability::compute`].
    pub cap: Vec<crate::Cap>,
    /// Each definition's recursive flag, and whether it is a data type that instantiates without
    /// bound. Set by [`crate::capability::compute`], and read when it is extended.
    pub recursive: Vec<bool>,
    pub nested: Vec<bool>,
    /// The number of interned types whose capability is decided. Set by
    /// [`crate::capability::extend`].
    pub computed: usize,
    /// Each interned type's 3-tier capability, by [`TypeId`]. Set by
    /// [`crate::capability::compute`] and extended by [`crate::capability::extend`].
    pub cap_ty: Vec<crate::Cap>,
    /// The field types of each applied data type, by its [`TypeId`], with the arguments
    /// substituted: one entry per constructor, in declaration order, and each entry's fields in
    /// order. Set with [`Program::cap_ty`], so that every later reader of a field type of an
    /// applied type finds it here, and no pass substitutes into a type.
    pub instances: HashMap<TypeId, Box<[Box<[TypeId]>]>>,
    /// Each definition's recursive group, by index: the representative of its strongly connected
    /// component in the field graph. A definition that is in no cycle is its own group. Set by
    /// [`crate::capability::compute`] with `owned`.
    pub group: Vec<DefId>,
    /// The first generic declaration the user wrote, when there is one. The back end does not lower
    /// generic code yet, so a program with one is reported there, at this span.
    pub first_generic: Option<Span>,
    /// The `test` declarations of every module, in source order, once desugaring has declared them.
    pub tests: Vec<TestCase>,
    /// The prelude's lang items. Set by the reader; every role is present in a program that is
    /// read without errors.
    pub lang: LangItems,
    /// The names of the selectors ([`Kind::Member`], [`Kind::Method`], [`Kind::PipeName`]), by
    /// [`SymbolId`]. The reader interns the field names of its constructors here, as desugar does.
    pub symbols: Vec<String>,
    /// The interned host labels, by [`AtomId`]. Desugar interns each label a declaration writes.
    pub atoms: Vec<Atom>,
    /// The id of each interned label, so that a label is interned once.
    pub atom_ids: HashMap<Atom, AtomId>,
    /// Declared host resources, indexed by resource id.
    pub resources: Vec<ResourceDef>,
    /// Mapping from each resource operation definition to its `(resource, op)` id pair.
    pub resource_ops: HashMap<DefId, ResourceOpInfo>,
    /// Mapping from resource name symbol to its resource id.
    pub resource_of: HashMap<SymbolId, u32>,
    /// The methods of each data type: a function in its body whose first parameter is `self`, by
    /// its data type and name. Desugar fills it; Infer resolves each method call through it.
    pub methods: HashMap<(DefId, SymbolId), DefId>,
    /// The data type whose body declares each function of a type body, methods and functions that
    /// take no `self` alike. A function not listed here is a free function.
    pub declared_in: HashMap<DefId, DefId>,
    /// The implementation of each trait for each data type, keyed by the trait and the data type. Desugar
    /// fills it, and at most one implementation has each key: a second is a duplicate.
    pub impls: HashMap<(DefId, DefId), DefId>,
    /// The implementations of each data type, in declaration order, for a method call to search.
    pub impls_of: HashMap<DefId, Vec<DefId>>,
    /// The trait method each `(data, method_name)` resolves to across `impls_of`: `Ok(method)` when
    /// unique, `Err(())` when two implemented traits declare the same method name. Built once when
    /// implementations are registered so method lookup is O(1).
    pub type_trait_methods: HashMap<(DefId, SymbolId), Result<DefId, ()>>,
    /// The methods of each trait, by the trait and the method name.
    pub trait_methods: HashMap<(DefId, SymbolId), DefId>,
    /// The associated types of each trait, by name, in declaration order: an associated type's slot
    /// is its position here, and a [`Ty::Proj`] names its trait and slot. Desugar fills it.
    pub trait_assoc: HashMap<DefId, Vec<SymbolId>>,
    /// The type each implementation gives each associated type of its trait, by slot, in the
    /// implementation's own parameters. Desugar fills it; a slot with no type is an error.
    pub impl_assoc: HashMap<DefId, Vec<Option<TypeId>>>,
    /// The head of the implementations for `Int`, which is not a data type. It is a data definition
    /// with no constructors, named `Int`, that no value has: an implementation is keyed by it as by a
    /// data type, and [`Program::applied_head`] reads `Int` as it. Desugar creates it, when the first
    /// implementation for `Int` is read.
    pub int_head: Option<DefId>,
    /// The symbol of each name in [`Program::symbols`], so a name is interned once.
    symbol_ids: HashMap<String, SymbolId>,
}

impl Program {
    /// The head an implementation is keyed by, and the arguments the head is applied to, in order: a
    /// data type applied to its arguments, or `Int` (whose head is [`Program::int_head`]). The one rule
    /// every reader of implementation heads uses.
    pub fn applied_head(&self, ty: TypeId) -> Option<(DefId, Vec<TypeId>)> {
        let mut args = Vec::new();
        let mut at = ty;
        loop {
            match self.types.get(at) {
                Ty::Apply(head, arg) => {
                    args.push(arg);
                    at = head;
                }
                Ty::Data(data) => {
                    args.reverse();
                    return Some((data, args));
                }
                Ty::Int if args.is_empty() => return self.int_head.map(|head| (head, args)),
                _ => return None,
            }
        }
    }

    /// The slot of an associated type of a trait, by its name.
    pub fn assoc_slot(&self, trait_def: DefId, name: SymbolId) -> Option<u32> {
        let names = self.trait_assoc.get(&trait_def)?;
        names.iter().position(|&n| n == name).map(|at| at as u32)
    }

    /// Replaces each projection in a type whose projected type has a head, by the type its
    /// implementation gives it. A projection of a type parameter is rigid and stays: it is left as it
    /// is. The rewriting is a walk of the type, and the result of each replacement is normalized
    /// again, so a projection that a projection names is followed. A walk that does not end, since an
    /// associated type names itself, is cut off at a fixed depth and reported as a cycle.
    pub fn normalize(&mut self, ty: TypeId) -> Result<TypeId, Unnormalized> {
        self.normalize_at(ty, 0)
    }

    fn normalize_at(&mut self, ty: TypeId, depth: usize) -> Result<TypeId, Unnormalized> {
        if depth > MAX_PROJECTION_DEPTH {
            return Err(Unnormalized::Cycle);
        }
        match self.types.get(ty) {
            Ty::Proj {
                trait_def,
                slot,
                name,
                of,
            } => {
                let of = self.normalize_at(of, depth)?;
                let Some((head, args)) = self.applied_head(of) else {
                    // A parameter, or a type headed by one: the projection is rigid.
                    return Ok(self.types.intern(Ty::Proj {
                        trait_def,
                        slot,
                        name,
                        of,
                    }));
                };
                let assoc = self.assoc_value(trait_def, slot, head)?;
                let opt_args: Vec<Option<TypeId>> = args.into_iter().map(Some).collect();
                let subst = assoc.subst_env(&opt_args, || None);
                let value = self.substitute_params(assoc.value, &subst);
                self.normalize_at(value, depth + 1)
            }
            Ty::Apply(f, a) => {
                let f2 = self.normalize_at(f, depth)?;
                let a2 = self.normalize_at(a, depth)?;
                if f2 == f && a2 == a {
                    return Ok(ty);
                }
                Ok(self.types.intern(Ty::Apply(f2, a2)))
            }
            Ty::Ref(mode, inner) => {
                let inner2 = self.normalize_at(inner, depth)?;
                if inner2 == inner {
                    return Ok(ty);
                }
                Ok(self.types.intern(Ty::Ref(mode, inner2)))
            }
            _ => Ok(ty),
        }
    }

    /// The type an implementation gives an associated type of its trait, for a data type `head`: the
    /// type in the implementation's own parameters, and the parameter of each argument of its head.
    /// Inference reads the same rule through its variables, and calls this for the implementation.
    pub fn assoc_value(
        &self,
        trait_def: DefId,
        slot: u32,
        head: DefId,
    ) -> Result<AssocValue, Unnormalized> {
        let Some(&implementation) = self.impls.get(&(trait_def, head)) else {
            return Err(Unnormalized::NoImpl { trait_def, head });
        };
        let DefKind::Impl { head_params, .. } = &self.defs[implementation.index()].kind else {
            return Err(Unnormalized::NoValue);
        };
        let value = self
            .impl_assoc
            .get(&implementation)
            .and_then(|values| values.get(slot as usize))
            .copied()
            .flatten()
            .ok_or(Unnormalized::NoValue)?;
        Ok(AssocValue {
            head_params: head_params.clone(),
            params: self.defs[implementation.index()].params.len(),
            value,
        })
    }

    /// The type with each parameter `i` replaced by `subst[i]`, where that is given.
    fn substitute_params(&mut self, ty: TypeId, subst: &[Option<TypeId>]) -> TypeId {
        match self.types.get(ty) {
            Ty::Param { index, .. } => subst.get(index as usize).copied().flatten().unwrap_or(ty),
            Ty::Apply(f, a) => {
                let f = self.substitute_params(f, subst);
                let a = self.substitute_params(a, subst);
                self.types.intern(Ty::Apply(f, a))
            }
            Ty::Ref(mode, inner) => {
                let inner = self.substitute_params(inner, subst);
                self.types.intern(Ty::Ref(mode, inner))
            }
            Ty::Proj {
                trait_def,
                slot,
                name,
                of,
            } => {
                let of = self.substitute_params(of, subst);
                self.types.intern(Ty::Proj {
                    trait_def,
                    slot,
                    name,
                    of,
                })
            }
            Ty::Fn(sig_id) => {
                let sig = self.types.fn_sig(sig_id).clone();
                let params = sig
                    .params
                    .iter()
                    .map(|&p| self.substitute_params(p, subst))
                    .collect();
                let ret = self.substitute_params(sig.ret, subst);
                self.types.intern_fn(crate::types::FnSig {
                    params,
                    ret,
                    row: sig.row,
                    once: sig.once,
                    partial: sig.partial,
                })
            }
            _ => ty,
        }
    }

    /// Whether a data definition is the head of `Int`'s implementations, which stands for the type
    /// `Int` wherever a head is read as a type: the inverse of the `Int` case of [`Program::applied_head`].
    pub fn is_int_head(&self, data: DefId) -> bool {
        self.int_head == Some(data)
    }

    /// The symbol of a selector name, interned on first use.
    /// The id of a host label, interning it on first use.
    pub fn intern_atom(&mut self, atom: Atom) -> AtomId {
        if let Some(&id) = self.atom_ids.get(&atom) {
            return id;
        }
        let id = AtomId::new(self.atoms.len());
        self.atoms.push(atom.clone());
        self.atom_ids.insert(atom, id);
        id
    }

    pub fn symbol(&mut self, text: &str) -> SymbolId {
        if let Some(&id) = self.symbol_ids.get(text) {
            return id;
        }
        let id = SymbolId::new(self.symbols.len());
        self.symbols.push(text.to_string());
        self.symbol_ids.insert(text.to_string(), id);
        id
    }

    /// The symbol of a selector name that is already interned, if it is.
    pub fn find_symbol(&self, text: &str) -> Option<SymbolId> {
        self.symbol_ids.get(text).copied()
    }

    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.index()]
    }

    /// The 3-tier capability of a type, decided once by [`crate::capability::compute`].
    pub fn cap_of(&self, ty: crate::TypeId) -> crate::Cap {
        cap_in(&self.cap_ty, ty)
    }

    /// Whether a type is `Plain` (zero RC traffic, copy by bits).
    pub fn is_plain(&self, ty: crate::TypeId) -> bool {
        self.cap_of(ty).is_plain()
    }

    /// Whether a type is `Strict` (linear, no implicit copy or drop).
    pub fn is_strict(&self, ty: crate::TypeId) -> bool {
        self.cap_of(ty).is_strict()
    }

    /// Whether a type is owned (`Value` or `Strict`): its values require ownership management.
    pub fn is_owned(&self, ty: crate::TypeId) -> bool {
        self.cap_of(ty).is_owned()
    }

    /// The type of a field of a constructor, at a parent type: the type of the value the field is
    /// read from. For an applied type, the field's type with its arguments substituted. `None` when
    /// the field has an error, which is already reported.
    pub fn field_type(&self, parent: crate::TypeId, ctor: DefId, field: usize) -> Option<TypeId> {
        if let Some(fields) = self.instances.get(&parent) {
            let index = match &self.defs[ctor.index()].kind {
                DefKind::Ctor { index, .. } => *index as usize,
                _ => return None,
            };
            return fields.get(index)?.get(field).copied();
        }
        match &self.defs[ctor.index()].kind {
            DefKind::Ctor { fields, .. } => fields.get(field)?.ty,
            _ => None,
        }
    }
}

/// The 3-tier capability of a type, given the capability table. A type past the table was
/// interned after the capabilities were computed: a reference or a plain type, which is `Plain`.
pub fn cap_in(cap_ty: &[crate::Cap], ty: crate::TypeId) -> crate::Cap {
    cap_ty.get(ty.index()).copied().unwrap_or(crate::Cap::Plain)
}

/// Whether a value of a type can be copied/retained: every non-`Strict` type (`Plain` copies by
/// bits; `Value` retains its Perceus RC). Only `Strict` linear resources are move-only.
pub fn copyable_in(cap_ty: &[crate::Cap], ty: crate::TypeId) -> bool {
    !cap_in(cap_ty, ty).is_strict()
}

/// The type a path occurrence produces, from its mode. This is the one rule, shared by inference,
/// which types a written occurrence, and the ownership check, which decides the mode of a surface
/// one. It is generic over the representation of types: `root` is the declared type of the root
/// local, `root_is_ref` whether that is a reference, `place` the type of the place the occurrence
/// names, and `has_fields` whether the path has fields. `reference` builds the reference of a mode
/// to a type. A value moved or copied out of an owned place has the place's type; a reference has
/// the reference type of the place; a move of a reference itself, which names no field, has the
/// reference's own type.
pub fn occurrence_result<T: Copy>(
    root: T,
    root_is_ref: bool,
    mode: UseMode,
    place: T,
    has_fields: bool,
    reference: impl FnOnce(RefMode, T) -> T,
) -> T {
    match (root_is_ref, mode) {
        (true, UseMode::Move) if !has_fields => root,
        (_, UseMode::Move | UseMode::Copy) => place,
        (_, UseMode::View) => reference(RefMode::View, place),
        (_, UseMode::Mut) => reference(RefMode::Mut, place),
    }
}

/// Whether a match can be one switch. A match of constructors is flat when each names a constructor
/// once, with catch-alls for its fields only. An integer match is flat when its literals are
/// distinct and at most one catch-all comes last. Any other match is a chain.
fn is_flat(body: &Body, i: usize) -> bool {
    let kids = body.children(i);
    let arms = &kids[1..];
    let Some(&first) = arms.first() else {
        return true;
    };
    let kind_of = |arm: usize| body.kind[body.children(arm)[1]];
    match kind_of(first) {
        Kind::PCtor => {
            let mut seen: HashSet<u32> = HashSet::with_capacity(arms.len());
            for &arm in arms {
                let pattern = body.children(arm)[1];
                if body.kind[pattern] != Kind::PCtor {
                    return false;
                }
                let subs = body.children(pattern);
                if subs.iter().any(|&s| body.kind[s] != Kind::PVar) {
                    return false;
                }
                let c = body.payload[pattern];
                if !seen.insert(c) {
                    return false;
                }
            }
            true
        }
        Kind::PLit => {
            let mut seen: HashSet<i64> = HashSet::with_capacity(arms.len());
            for (k, &arm) in arms.iter().enumerate() {
                let pattern = body.children(arm)[1];
                match body.kind[pattern] {
                    Kind::PLit => {
                        let v = body.literals[body.payload[pattern] as usize];
                        if !seen.insert(v) {
                            return false;
                        }
                    }
                    _ if k + 1 == arms.len() && body.is_catch_all(pattern) => {}
                    _ => return false,
                }
            }
            true
        }
        _ => false,
    }
}
