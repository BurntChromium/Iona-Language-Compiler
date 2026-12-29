//! The capability of each declared data type, decided once on the core's types before any
//! later phase reads it, and the recursive group each data type belongs to.
//!
//! A data type is owned when it is recursive, meaning it lies on a cycle of the declaration
//! graph, or when one of its fields is an owned data type. Every other data type is plain:
//! its capability is the meet of its fields, and all fields are plain. Plain values are copied,
//! owned values are not. References and `Int` are always plain.
//!
//! A recursive group is a strongly connected component of the same graph. Each definition is
//! given the representative of its group, which is a member of it, so two types are in one group
//! exactly when each reaches the other through fields. Lowering carries the groups to SIR, where
//! the glue of a group is generated once.
//!
//! The walk is linear: an iterative Tarjan pass finds the components, then a worklist over the
//! reverse field edges marks every type that contains an owned one.

use std::collections::HashMap;

use crate::ids::{DefId, TypeId};
use crate::program::{DefKind, Program};
use crate::types::{Ty, Types};

/// The 3-tier capability lattice from `formalization/Iona/V2/Syntax.lean`:
/// - `Plain`: copy by bits, trivial drop (zero RC traffic).
/// - `Value`: Perceus-managed (O(1) retain, eager drop, CoW when shared, in-place when unique).
/// - `Strict`: linear (no copy, no implicit drop; must be consumed by its protocol/close op).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Cap {
    #[default]
    Plain,
    Value,
    Strict,
}

impl Cap {
    /// Lattice join: `Strict` dominates `Value`, which dominates `Plain`.
    pub const fn join(self, other: Cap) -> Cap {
        match (self, other) {
            (Cap::Strict, _) | (_, Cap::Strict) => Cap::Strict,
            (Cap::Value, _) | (_, Cap::Value) => Cap::Value,
            (Cap::Plain, Cap::Plain) => Cap::Plain,
        }
    }

    /// Ordering `Plain <= Value <= Strict`.
    pub const fn le(self, other: Cap) -> bool {
        matches!(
            (self, other),
            (Cap::Plain, _) | (Cap::Value, Cap::Value | Cap::Strict) | (Cap::Strict, Cap::Strict)
        )
    }

    pub const fn is_plain(self) -> bool {
        matches!(self, Cap::Plain)
    }

    pub const fn is_value(self) -> bool {
        matches!(self, Cap::Value)
    }

    pub const fn is_strict(self) -> bool {
        matches!(self, Cap::Strict)
    }

    /// Whether a value of this capability requires ownership management (not `Plain`).
    pub const fn is_owned(self) -> bool {
        !self.is_plain()
    }
}

/// Optional capability/property bounds on generic type parameters (`where T: Plain`, etc.).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CapBound {
    /// Requires `Cap::Plain` (bit-copyable, trivial drop, zero RC traffic).
    Plain,
    /// Requires `Cap::Strict` (linear resource, must be explicitly consumed).
    Strict,
    /// May be transferred across task/channel boundaries (never a local borrow).
    Send,
    /// Serializable wire format representation.
    Wire,
}

impl CapBound {
    /// Parses a capability bound keyword (`Plain`, `Strict`, `Send`, `Wire`).
    pub fn from_name(name: &str) -> Option<CapBound> {
        match name {
            "Plain" => Some(CapBound::Plain),
            "Strict" => Some(CapBound::Strict),
            "Send" => Some(CapBound::Send),
            "Wire" => Some(CapBound::Wire),
            _ => None,
        }
    }

    /// Display name of the capability bound.
    pub const fn name(self) -> &'static str {
        match self {
            CapBound::Plain => "Plain",
            CapBound::Strict => "Strict",
            CapBound::Send => "Send",
            CapBound::Wire => "Wire",
        }
    }

    /// Checks whether a concrete [`Cap`] satisfies `Plain` or `Strict` bounds.
    /// (`Send` and `Wire` depend on additional type structure checked by inference/sessions.)
    pub const fn satisfied_by_cap(self, cap: Cap) -> Option<bool> {
        match self {
            CapBound::Plain => Some(cap.is_plain()),
            CapBound::Strict => Some(cap.is_strict()),
            CapBound::Send | CapBound::Wire => None,
        }
    }
}

/// Static uniqueness of a live `Value` binding (`Uniq` in `V2/Syntax.lean`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Uniq {
    /// Statically guaranteed `rc == 1` (`AllRcOne` in `V2/Heap.lean`).
    Uniq,
    /// Possibly aliased (`rc >= 1`); runtime CoW checks `rc == 1`.
    #[default]
    Shared,
}

impl Uniq {
    /// Lattice meet used by `pair` (`joinUniq` in `V2/Typing.lean`) and `BelowV` joins.
    pub const fn join(self, other: Uniq) -> Uniq {
        match (self, other) {
            (Uniq::Uniq, Uniq::Uniq) => Uniq::Uniq,
            _ => Uniq::Shared,
        }
    }
}

/// Optional OxCaml-style boundary qualifier on parameter/return signatures (FQ1).
/// Normal unannotated code uses `BoundaryQual::None` with seamless Perceus fallback.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum BoundaryQual {
    #[default]
    None,
    /// Guarantees `rc == 1` on entry/exit (`unique T <: T`) for branchless in-place mutation.
    Unique,
    /// Guarantees non-escaping scoped borrow (`T <: local T`) with zero RC traffic.
    Local,
}

impl BoundaryQual {
    /// Checks whether a caller holding uniqueness `actual` satisfies a parameter's boundary.
    pub const fn accepts_uniq(self, actual: Uniq) -> bool {
        match self {
            BoundaryQual::Unique => matches!(actual, Uniq::Uniq),
            BoundaryQual::None | BoundaryQual::Local => true,
        }
    }

    /// Checks whether a value with qualifier `self` may escape its enclosing scope (e.g. be
    /// returned, captured by a reusable closure, or stored in a container).
    pub const fn may_escape(self) -> bool {
        !matches!(self, BoundaryQual::Local)
    }
}

/// Decides the capability of every interned type and the recursive group of every definition in
/// `program`, and stores them there. Returns the data types that instantiate without bound: one
/// that applies itself to a type that is not one of its own parameters, as in
/// `type T[A] { N T[T[A]] }`. Each of them is reported once by the caller and is owned, since its
/// instances cannot be enumerated.
///
/// The capability of an applied type is the meet over its constructors' fields, with the arguments
/// substituted, and the substituted field types are interned here, once per applied type, in
/// [`Program::instances`]. A recursive data type is owned whatever its arguments.
pub fn compute(program: &mut Program) -> Vec<DefId> {
    let n = program.defs.len();
    // The constructors of each union, by tag: each member's constructors, once the defs are read.
    let defs = &program.defs;
    program
        .types
        .number_unions(|member| match &defs[member.index()].kind {
            DefKind::Data { ctors } => ctors.len(),
            _ => 0,
        });

    // The data-to-data edges: each data type to every data type its fields mention, at any depth.
    // An edge is flagged when its occurrence applies the type to an argument that is not one of
    // the declaration's own parameters, so that the instances of the target grow with the source.
    let mut edges: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n];
    let mut is_data = vec![false; n];
    for (d, def) in program.defs.iter().enumerate() {
        let DefKind::Data { ctors } = &def.kind else {
            continue;
        };
        is_data[d] = true;
        for ctor in ctors {
            let DefKind::Ctor { fields, .. } = &program.defs[ctor.index()].kind else {
                continue;
            };
            for field in fields.iter() {
                if let Some(ty) = field.ty {
                    mentions(&program.types, ty, d, &mut edges);
                }
            }
        }
    }

    let plain: Vec<Vec<usize>> = edges
        .iter()
        .map(|outs| outs.iter().map(|&(e, _)| e).collect())
        .collect();
    let group_of = components(&plain);
    let mut size = vec![0usize; n];
    for &g in &group_of {
        size[g] += 1;
    }
    let recursive: Vec<bool> = (0..n)
        .map(|d| size[group_of[d]] > 1 || edges[d].iter().any(|&(e, _)| e == d))
        .collect();

    // A flagged edge inside a cycle lets the cycle's instances grow without bound.
    let mut nested: Vec<DefId> = Vec::new();
    let mut is_nested = vec![false; n];
    for d in 0..n {
        if is_data[d]
            && edges[d]
                .iter()
                .any(|&(e, flagged)| flagged && group_of[e] == group_of[d])
        {
            nested.push(DefId::new(d));
            is_nested[d] = true;
        }
    }

    program.recursive = recursive;
    program.nested = is_nested;
    program.instances.clear();
    program.cap_ty.clear();
    program.computed = 0;
    // Each data type's own type, interned so that its capability is in the table, by definition.
    for (d, _) in is_data.iter().enumerate().filter(|&(_, &data)| data) {
        program.types.intern(Ty::Data(DefId::new(d)));
    }
    extend(program);
    program.cap = (0..n)
        .map(|d| {
            if !is_data[d] {
                return Cap::Plain;
            }
            program
                .types
                .lookup(&Ty::Data(DefId::new(d)))
                .map_or(Cap::Plain, |t| program.cap_ty[t.index()])
        })
        .collect();
    program.group = group_of.into_iter().map(DefId::new).collect();
    nested
}

/// Decides the capability of every type interned since the last call, and builds the instances of
/// the applied types among them, so that a type a later phase builds by substitution (a monomorphic
/// instance of a generic type, for one) gets its capability from the same rules as every other type.
/// The rules and the tables are those of [`compute`]: nothing is decided twice, and a type already
/// decided keeps its answer. Linear in the number of types it adds.
pub fn extend(program: &mut Program) {
    // A `Buf` is owned whatever its element, since it is the runtime's buffer and it owns its slots.
    // A `Slice` is owned too, though it owns nothing: it has no value to copy, so a copy of the
    // referent of a slice reference is a move out of that reference, which is refused.
    let owners = Owners {
        buf: program.lang.get(crate::lang::Lang::Buf),
        slice: program.lang.get(crate::lang::Lang::Slice),
        chan: program.lang.get(crate::lang::Lang::Chan),
    };
    let Program {
        types,
        defs,
        cap_ty,
        instances,
        recursive,
        nested,
        computed,
        ..
    } = program;
    let start = *computed;
    let unknown = types.intern(Ty::Unknown);

    // The instances of every saturated applied type, closed under the substitution. A type
    // interned by the substitution is itself visited, so the loop walks the table as it grows.
    let mut next = start;
    while next < types.len() {
        let t = TypeId::new(next);
        next += 1;
        let Ty::Apply(..) = types.get(t) else {
            continue;
        };
        let (head, args) = spine(types, t);
        let Ty::Data(d) = types.get(head) else {
            continue;
        };
        // A type that instantiates without bound is rejected, and its instances are not built.
        if nested[d.index()] {
            continue;
        }
        let DefKind::Data { ctors } = &defs[d.index()].kind else {
            continue;
        };
        if args.len() != defs[d.index()].arity() {
            continue;
        }
        let mut per_ctor: Vec<Box<[TypeId]>> = Vec::with_capacity(ctors.len());
        for ctor in ctors {
            let DefKind::Ctor { fields, .. } = &defs[ctor.index()].kind else {
                per_ctor.push(Box::new([]));
                continue;
            };
            let templates: Vec<Option<TypeId>> = fields.iter().map(|f| f.ty).collect();
            let mut out = Vec::with_capacity(templates.len());
            for template in templates {
                out.push(match template {
                    Some(ty) => subst(types, ty, &args, unknown),
                    None => unknown,
                });
            }
            per_ctor.push(out.into_boxed_slice());
        }
        instances.insert(t, per_ctor.into_boxed_slice());
    }

    // The capabilities of the new types. A type decided before keeps its answer.
    let len = types.len();
    let mut memo: Vec<Option<Cap>> = vec![None; len];
    for (t, slot) in memo.iter_mut().enumerate().take(start) {
        *slot = Some(cap_ty[t]);
    }
    let mut visiting = vec![false; len];
    for t in start..len {
        let cap = cap_of(
            TypeId::new(t),
            types,
            defs,
            instances,
            recursive,
            owners,
            &mut memo,
            &mut visiting,
        );
        cap_ty.push(cap);
    }
    *computed = len;
}

/// The 3-tier capability of one type, memoized in `memo`, matching `capOf` in
/// `formalization/Iona/V2/Syntax.lean`.
#[allow(clippy::too_many_arguments)]
fn cap_of(
    t: TypeId,
    types: &Types,
    defs: &[crate::program::Def],
    instances: &HashMap<TypeId, Box<[Box<[TypeId]>]>>,
    recursive: &[bool],
    owners: Owners,
    memo: &mut [Option<Cap>],
    visiting: &mut [bool],
) -> Cap {
    if let Some(known) = memo[t.index()] {
        return known;
    }
    if visiting[t.index()] {
        return Cap::Value;
    }
    visiting[t.index()] = true;
    let cap = match types.get(t) {
        Ty::Int | Ty::Ref(..) | Ty::Session(_) | Ty::Unknown => Cap::Plain,
        // Unbounded type parameters and rigid projections default to `Value` (non-strict).
        Ty::Param { .. } | Ty::Proj { .. } => Cap::Value,
        // Per V2/Syntax.lean: reusable closures are `Value`; `once` closures are `Strict`.
        Ty::Fn(sig_id) => {
            if types.fn_sig(sig_id).once {
                Cap::Strict
            } else {
                Cap::Value
            }
        }
        Ty::Data(d) => cap_data(d, types, defs, instances, recursive, owners, memo, visiting),
        // An error union's capability is the join of its members'.
        Ty::Union(index) => types
            .union_members(index)
            .iter()
            .fold(Cap::Plain, |acc, &m| {
                acc.join(cap_data(
                    m, types, defs, instances, recursive, owners, memo, visiting,
                ))
            }),
        Ty::Apply(..) => {
            let (head, args) = spine(types, t);
            match types.get(head) {
                Ty::Data(d) if Some(d) == owners.chan => Cap::Strict,
                Ty::Data(d) if Some(d) == owners.buf => {
                    // `Buf[T]` is `Strict` iff `T` is `Strict`, otherwise `Value`.
                    let elem_cap = args.first().map_or(Cap::Plain, |&e| {
                        cap_of(e, types, defs, instances, recursive, owners, memo, visiting)
                    });
                    if elem_cap.is_strict() {
                        Cap::Strict
                    } else {
                        Cap::Value
                    }
                }
                Ty::Data(d) if Some(d) == owners.slice => Cap::Value,
                Ty::Data(d) if recursive[d.index()] => {
                    // Recursive ADTs are `Value`, or `Strict` if any field is `Strict`.
                    let field_join = instances.get(&t).map_or(Cap::Value, |per_ctor| {
                        per_ctor.iter().fold(Cap::Plain, |acc, fields| {
                            fields.iter().fold(acc, |acc, &ty| {
                                acc.join(cap_of(
                                    ty, types, defs, instances, recursive, owners, memo, visiting,
                                ))
                            })
                        })
                    });
                    Cap::Value.join(field_join)
                }
                Ty::Data(_) => match instances.get(&t) {
                    Some(per_ctor) => per_ctor.iter().fold(Cap::Plain, |acc, fields| {
                        fields.iter().fold(acc, |acc, &ty| {
                            acc.join(cap_of(
                                ty, types, defs, instances, recursive, owners, memo, visiting,
                            ))
                        })
                    }),
                    None => Cap::Value,
                },
                _ => Cap::Plain,
            }
        }
    };
    visiting[t.index()] = false;
    memo[t.index()] = Some(cap);
    cap
}

/// The data types that are never `Plain`: the buffer (`Value`/`Strict`) and the first-class slice (`Value`).
#[derive(Clone, Copy)]
struct Owners {
    buf: Option<DefId>,
    slice: Option<DefId>,
    chan: Option<DefId>,
}

/// The capability of a declared data type.
#[allow(clippy::too_many_arguments)]
fn cap_data(
    d: DefId,
    types: &Types,
    defs: &[crate::program::Def],
    instances: &HashMap<TypeId, Box<[Box<[TypeId]>]>>,
    recursive: &[bool],
    owners: Owners,
    memo: &mut [Option<Cap>],
    visiting: &mut [bool],
) -> Cap {
    let def = &defs[d.index()];
    match &def.kind {
        // A parameterized type named bare or a recursive type is at least `Value`.
        _ if def.arity() > 0 || recursive[d.index()] => Cap::Value,
        DefKind::Data { ctors } => ctors.iter().fold(Cap::Plain, |acc, &ctor| {
            ctor_fields_of(defs, ctor)
                .iter()
                .fold(acc, |acc, field| match field.ty {
                    Some(ty) => acc.join(cap_of(
                        ty, types, defs, instances, recursive, owners, memo, visiting,
                    )),
                    None => acc,
                })
        }),
        _ => Cap::Plain,
    }
}

/// The fields of a constructor, or none when the definition is not one.
fn ctor_fields_of(defs: &[crate::program::Def], ctor: DefId) -> &[crate::program::Named] {
    match &defs[ctor.index()].kind {
        DefKind::Ctor { fields, .. } => fields,
        _ => &[],
    }
}

/// The head and the arguments of an application spine, the arguments from the left. A type that
/// is not an application is its own head, with none.
fn spine(types: &Types, t: TypeId) -> (TypeId, Vec<TypeId>) {
    let mut args = Vec::new();
    let mut head = t;
    while let Ty::Apply(f, arg) = types.get(head) {
        args.push(arg);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// Substitutes the arguments for the parameters of a field type. Each new application is interned,
/// so the result is an interned type like any other. The walk is an explicit stack, so a type of
/// any depth substitutes without recursion; each type is substituted once.
fn subst(types: &mut Types, ty: TypeId, args: &[TypeId], unknown: TypeId) -> TypeId {
    let mut memo: HashMap<TypeId, TypeId> = HashMap::new();
    // Each entry is a type and whether its parts are done.
    let mut stack = vec![(ty, false)];
    while let Some((t, ready)) = stack.pop() {
        if memo.contains_key(&t) {
            continue;
        }
        match types.get(t) {
            Ty::Param { index, .. } => {
                let out = args.get(index as usize).copied().unwrap_or(unknown);
                memo.insert(t, out);
            }
            Ty::Apply(f, a) if ready => {
                let out = types.intern(Ty::Apply(memo[&f], memo[&a]));
                memo.insert(t, out);
            }
            Ty::Ref(mode, inner) if ready => {
                let out = types.intern(Ty::Ref(mode, memo[&inner]));
                memo.insert(t, out);
            }
            Ty::Apply(f, a) => {
                stack.push((t, true));
                stack.push((a, false));
                stack.push((f, false));
            }
            Ty::Ref(_, inner) => {
                stack.push((t, true));
                stack.push((inner, false));
            }
            Ty::Fn(sig_id) if ready => {
                let sig = types.fn_sig(sig_id).clone();
                let params = sig.params.iter().map(|p| memo[p]).collect();
                let ret = memo[&sig.ret];
                let out = types.intern_fn(crate::types::FnSig {
                    params,
                    ret,
                    row: sig.row,
                    once: sig.once,
                    partial: sig.partial,
                });
                memo.insert(t, out);
            }
            Ty::Fn(sig_id) => {
                let sig = types.fn_sig(sig_id);
                let ret = sig.ret;
                let params: Vec<TypeId> = sig.params.to_vec();
                stack.push((t, true));
                stack.push((ret, false));
                for p in params {
                    stack.push((p, false));
                }
            }
            _ => {
                memo.insert(t, t);
            }
        }
    }
    memo[&ty]
}

/// Whether a type contains a parameter, at any depth.
pub fn has_param(types: &Types, ty: TypeId) -> bool {
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        match types.get(t) {
            Ty::Param { .. } => return true,
            Ty::Apply(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            Ty::Ref(_, inner) => stack.push(inner),
            Ty::Proj { of, .. } => stack.push(of),
            Ty::Fn(sig_id) => {
                let sig = types.fn_sig(sig_id);
                stack.extend(sig.params.iter().copied());
                stack.push(sig.ret);
            }
            Ty::Int | Ty::Data(_) | Ty::Union(_) | Ty::Session(_) | Ty::Unknown => {}
        }
    }
    false
}

/// Records each data type a field type mentions, as an edge from `from`. An application is an
/// edge to its head, flagged when an argument has a parameter that is not the argument itself.
fn mentions(types: &Types, root: TypeId, from: usize, edges: &mut [Vec<(usize, bool)>]) {
    let mut stack = vec![root];
    while let Some(t) = stack.pop() {
        match types.get(t) {
            Ty::Data(e) => edges[from].push((e.index(), false)),
            Ty::Union(index) => edges[from].extend(
                types
                    .union_members(index)
                    .iter()
                    .map(|m| (m.index(), false)),
            ),
            Ty::Ref(_, inner) => stack.push(inner),
            Ty::Apply(..) => {
                let (head, args) = spine(types, t);
                if let Ty::Data(e) = types.get(head) {
                    let flagged = args
                        .iter()
                        .any(|&a| !matches!(types.get(a), Ty::Param { .. }) && has_param(types, a));
                    edges[from].push((e.index(), flagged));
                }
                stack.extend(args);
            }
            Ty::Proj { of, .. } => stack.push(of),
            // Function types break recursive data-type cycles; they are always Cap::Value/Strict.
            Ty::Fn(_) => {}
            Ty::Int | Ty::Param { .. } | Ty::Session(_) | Ty::Unknown => {}
        }
    }
}

/// The representative of each node's strongly connected component: a member of the component,
/// the one Tarjan's search started it from. Iterative, so a long chain cannot overflow the stack.
pub fn components(edges: &[Vec<usize>]) -> Vec<usize> {
    let n = edges.len();
    const NONE: usize = usize::MAX;
    let mut index = vec![NONE; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut group = vec![NONE; n];
    let mut next = 0usize;
    // Each frame is a node and the position of its next edge.
    let mut frames: Vec<(usize, usize)> = Vec::new();
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        frames.push((root, 0));
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut pos)) = frames.last_mut() {
            if *pos < edges[v].len() {
                let w = edges[v][*pos];
                *pos += 1;
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    loop {
                        let w = stack.pop().expect("the root is on the stack");
                        on_stack[w] = false;
                        group[w] = v;
                        if w == v {
                            break;
                        }
                    }
                }
            }
        }
    }
    group
}

/// Whether a value of type `ty` may cross a local task/channel boundary (`Send`).
///
/// A type is `Send` when it contains no borrowed references (`Ty::Ref`). Recursive ADTs and
/// generic applications are traversed iteratively using a visited set so deep or cyclic types
/// stay linear and never overflow the Rust stack.
pub fn is_send(program: &Program, ty: TypeId) -> bool {
    check_transfer(program, ty, false)
}

/// Whether a value of type `ty` may cross a remote node boundary (`Wire`).
///
/// A type is `Wire` when it is `Send` and additionally contains no closures (`Ty::Fn`) and no
/// local channel endpoints (`Lang::Chan`).
pub fn is_wire(program: &Program, ty: TypeId) -> bool {
    check_transfer(program, ty, true)
}

fn check_transfer(program: &Program, root: TypeId, wire: bool) -> bool {
    let chan_def = program.lang.get(crate::lang::Lang::Chan);
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        if !visited.insert(ty) {
            continue;
        }
        match program.types.get(ty) {
            Ty::Int | Ty::Session(_) | Ty::Unknown => {}
            Ty::Ref(..) => return false,
            Ty::Fn(sig_id) => {
                if wire {
                    return false;
                }
                let sig = program.types.fn_sig(sig_id);
                for &p in sig.params.iter() {
                    stack.push(p);
                }
                stack.push(sig.ret);
            }
            Ty::Param { .. } | Ty::Proj { .. } => {}
            Ty::Data(def) => {
                if wire && Some(def) == chan_def {
                    return false;
                }
                if let DefKind::Data { ctors } = &program.defs[def.index()].kind {
                    for &ctor_id in ctors.iter() {
                        if let DefKind::Ctor { fields, .. } = &program.defs[ctor_id.index()].kind {
                            for field in fields.iter() {
                                if let Some(ft) = field.ty {
                                    stack.push(ft);
                                }
                            }
                        }
                    }
                }
            }
            Ty::Union(index) => {
                for &member in program.types.union_members(index) {
                    if let DefKind::Data { ctors } = &program.defs[member.index()].kind {
                        for &ctor_id in ctors.iter() {
                            if let DefKind::Ctor { fields, .. } =
                                &program.defs[ctor_id.index()].kind
                            {
                                for field in fields.iter() {
                                    if let Some(ft) = field.ty {
                                        stack.push(ft);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ty::Apply(..) => {
                let (head, args) = spine(&program.types, ty);
                if wire && matches!(program.types.get(head), Ty::Data(d) if Some(d) == chan_def) {
                    return false;
                }
                for arg in args {
                    stack.push(arg);
                }
                if let Some(per_ctor) = program.instances.get(&ty) {
                    for fields in per_ctor.iter() {
                        for &f in fields.iter() {
                            stack.push(f);
                        }
                    }
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::components;

    #[test]
    fn groups_cycles_and_singletons() {
        // 0 -> 1 -> 0 is a cycle; 2 -> 2 a self loop; 3 -> 0 is not on one.
        let edges = vec![vec![1], vec![0], vec![2], vec![0]];
        let group = components(&edges);
        assert_eq!(group[0], group[1]);
        assert_ne!(group[0], group[3]);
        assert_eq!(group[2], 2);
        assert_eq!(group[3], 3);
    }

    #[test]
    fn cap_lattice_laws() {
        use super::Cap;
        let all = [Cap::Plain, Cap::Value, Cap::Strict];
        for &a in &all {
            for &b in &all {
                assert_eq!(a.join(b), b.join(a));
                assert!(a.le(a.join(b)));
                assert!(b.le(a.join(b)));
                for &c in &all {
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                }
            }
        }
        assert!(!Cap::Plain.is_owned());
        assert!(Cap::Value.is_owned());
        assert!(Cap::Strict.is_owned());
        assert!(Cap::Strict.is_strict());
    }
}
