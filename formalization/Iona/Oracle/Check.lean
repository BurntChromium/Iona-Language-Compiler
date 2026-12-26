import Iona.Oracle.Finite

/-!
The typing oracle: an executable decision procedure for `HasCmd`. `run E c Γ` computes the context
a command leaves behind, or rejects with the rule that failed and the premise it failed on. Each
clause is one rule of `HasCmd`, with the same name. The two places where the relation leaves a
choice are resolved here:

* `case` and `matchRef` leave the joined context `Γ'` existential (`Below`). The oracle takes
  `joinF`, the least joined context: a reference joins to the union of its origins, other
  disagreements between non-owners join to `gone`, and an owner that differs between arms is a
  conflict. Every other valid joined context is at least as restrictive.
* `call` quantifies over the callee's output. The callee body is checked by `run` under the row
  of the call, so its output is computed, and `retBind` is functional.

The row's kill is an opaque function on `Ctx`. `run` applies it to the denoted context and reads
the result back at the bound variables (`restrictKill`); this is exact for kills that never bind an
unbound variable (`Sound.lean` takes that as a hypothesis).
-/

namespace Iona.Oracle

/-- The rules of `HasCmd`, one per constructor. -/
inductive Rule where
  | skip | seq | lit | move | copy | pair | inl | inr | unpair | case | borrow | read
  | assign | drop | matchRef | reborrow | refcopy | call
  deriving DecidableEq, Repr

/-- The premise that failed. -/
inductive Why where
  | notFresh          -- a variable that must be unbound is bound
  | notOwned          -- a variable that must own a value does not
  | notRef            -- a reference is missing, of the wrong shape, or not writable
  | notAt             -- a path does not have a static type
  | notPlain          -- a borrowed path goes through a variant
  | notCopyable       -- the copied type is not copyable
  | notReadable       -- a path the command reads is not readable under the row
  | notWritable       -- a path the command writes is not writable under the row
  | notEqual          -- the assigned owner has another type, or the reference changed
  | notDistinct       -- two variables that must differ are equal
  | payloadOwned      -- a payload reference is an owner after an arm
  | joinConflict      -- two arms own different things at one variable
  | callArgFresh      -- a parameter name is bound, or repeated
  | callArgNotRef     -- a consumed argument does not yield two references
  | callDecl          -- a declared write or read is not a parameter path, or is not allowed
  | callDisjoint      -- two parameters declared disjoint may alias
  | retOut            -- the callee's result slot is neither an owner nor a reference
  | retDst            -- the caller's destination is bound
  | retOwnedElsewhere -- the callee leaves an owner other than its result
  | retRefRoot        -- a returned reference is not rooted at a parameter
  | retRefOwns        -- the callee leaves an owner while returning a reference
  deriving DecidableEq, Repr

/-- A rejection: the rule that failed and the premise. -/
structure Reject where
  rule : Rule
  why : Why
  deriving DecidableEq, Repr

/-- The type of an owned entry. -/
def ownedTy : Option Entry → Option Ty
  | some (.owned τ) => some τ
  | _ => none

/-- Copyability is decided by recursion on the type. -/
def copyableB : Ty → Bool
  | .int => true
  | .prod a b => copyableB a && copyableB b
  | .sum a b => copyableB a && copyableB b

def ownedOr (e : Option Entry) (r : Rule) (w : Why) : Except Reject Ty :=
  match ownedTy e with
  | some τ => .ok τ
  | none => .error ⟨r, w⟩

def guardB (b : Bool) (r : Rule) (w : Why) : Except Reject Unit :=
  if b then .ok () else .error ⟨r, w⟩

/-- The callee's context: its two reference parameters, its owned argument, its abstract roots
(gone), then every caller slot that is bound, as gone. The first binding of a variable wins, which
matches the order of `calleeCtx`. -/
def calleeF (Γc : FCtx) (a₁ a₂ xp ρ₁ ρ₂ : Var) (m₁ m₂ : Mode) (t₁ t₂ t : Ty) : FCtx :=
  [(a₁, .ref m₁ [⟨ρ₁, []⟩] t₁), (a₂, .ref m₂ [⟨ρ₂, []⟩] t₂), (xp, .owned t),
    (ρ₁, .gone), (ρ₂, .gone)] ++ Γc.map (fun p => (p.1, Entry.gone))

/-- The declared writes and reads of a callee, checked against the parameter paths. -/
def declOK (E : Row) (ρ₁ ρ₂ : Var) (t₁ t₂ : Ty) (P₁ P₂ : List Path) (W : List (Path × Ty))
    (Rd : List Path) : Bool :=
  W.all (fun w => decide (w.1.root = ρ₁ ∨ w.1.root = ρ₂) &&
      decide (Ty.at (if w.1.root = ρ₁ then t₁ else t₂) w.1.steps = some w.2) &&
      (argPaths ρ₁ P₁ P₂ w.1).all E.canWrite) &&
    Rd.all (fun w => decide (w.root = ρ₁ ∨ w.root = ρ₂) && (argPaths ρ₁ P₁ P₂ w).all E.canRead)

/-- Two parameters declared disjoint have incomparable origins, unless their roots are equal, an
owned caller slot, or declared disjoint by the row. -/
def disjOK (E : Row) (Γc : FCtx) (decl : Decl) (P₁ P₂ : List Path) : Bool :=
  !decl.disj || P₁.all (fun p => P₂.all (fun p' => !compB p p' &&
    (decide (p.root = p'.root) || (ownedTy (look Γc p.root)).isSome ||
      (ownedTy (look Γc p'.root)).isSome || E.dis p.root p'.root)))

/-- The entries of a finite context that are owners. -/
def ownedOnlyAt (out : Var) (Δ : FCtx) : Bool :=
  Δ.all (fun p => match p.2 with
    | .owned _ => decide (p.1 = out)
    | _ => true)

def noOwned (Δ : FCtx) : Bool :=
  Δ.all (fun p => match p.2 with
    | .owned _ => false
    | _ => true)

/-- The result step of a call (`RetBind`): the callee's result `out` becomes the caller's `dst`. -/
def retBind (Γk Δ : FCtx) (out dst ρ₁ ρ₂ : Var) (P₁ P₂ : List Path) : Except Reject FCtx :=
  match look Δ out with
  | some (.owned tr) => do
    guardB (ownedOnlyAt out Δ) .call .retOwnedElsewhere
    guardB (decide (look Γk dst = none)) .call .retDst
    .ok (put Γk dst (some (.owned tr)))
  | some (.ref m qs t) => do
    guardB (qs.all (fun q => decide (q.root = ρ₁ ∨ q.root = ρ₂))) .call .retRefRoot
    guardB (noOwned Δ) .call .retRefOwns
    guardB (decide (look Γk dst = none)) .call .retDst
    .ok (put Γk dst (some (.ref m (retOrigins ρ₁ P₁ P₂ qs) t)))
  | _ => .error ⟨.call, .retOut⟩

/-- The typing oracle. Each clause is the rule of the same name in `HasCmd`. -/
def run : Row → Cmd → FCtx → Except Reject FCtx
  | _, .skip, Γ => .ok Γ
  | E, .seq c₁ c₂, Γ => do
    let Γ₁ ← run E c₁ Γ
    run E c₂ Γ₁
  | _, .lit x _, Γ => do
    guardB (decide (look Γ x = none)) .lit .notFresh
    return put Γ x (some (.owned .int))
  | _, .move x y, Γ => do
    guardB (decide (look Γ x = none)) .move .notFresh
    let τ ← ownedOr (look Γ y) .move .notOwned
    return put (consumeVarF Γ y) x (some (.owned τ))
  | _, .copy x y, Γ => do
    guardB (decide (look Γ x = none)) .copy .notFresh
    let τ ← ownedOr (look Γ y) .copy .notOwned
    guardB (copyableB τ) .copy .notCopyable
    return put Γ x (some (.owned τ))
  | _, .pair x a b, Γ => do
    guardB (decide (look Γ x = none)) .pair .notFresh
    let τa ← ownedOr (look Γ a) .pair .notOwned
    let τb ← ownedOr (look (consumeVarF Γ a) b) .pair .notOwned
    return put (consumeVarF (consumeVarF Γ a) b) x (some (.owned (.prod τa τb)))
  | _, .inl x a t, Γ => do
    guardB (decide (look Γ x = none)) .inl .notFresh
    let τa ← ownedOr (look Γ a) .inl .notOwned
    return put (consumeVarF Γ a) x (some (.owned (.sum τa t)))
  | _, .inr x b s, Γ => do
    guardB (decide (look Γ x = none)) .inr .notFresh
    let τb ← ownedOr (look Γ b) .inr .notOwned
    return put (consumeVarF Γ b) x (some (.owned (.sum s τb)))
  | _, .unpair a b x, Γ =>
    match look Γ x with
    | some (.owned (.prod τa τb)) => do
      guardB (decide (look Γ a = none)) .unpair .notFresh
      guardB (decide (look Γ b = none)) .unpair .notFresh
      guardB (decide (a ≠ b)) .unpair .notDistinct
      return put (put (consumeVarF Γ x) a (some (.owned τa))) b (some (.owned τb))
    | _ => .error ⟨.unpair, .notOwned⟩
  | E, .case x y c₁ c₂, Γ =>
    match look Γ x with
    | some (.owned (.sum a b)) => do
      guardB (decide (look Γ y = none)) .case .notFresh
      let Γ₁ ← run E c₁ (put (consumeVarF Γ x) y (some (.owned a)))
      let Γ₂ ← run E c₂ (put (consumeVarF Γ x) y (some (.owned b)))
      match joinF Γ₁ Γ₂ with
      | some J => .ok J
      | none => .error ⟨.case, .joinConflict⟩
    | _ => .error ⟨.case, .notOwned⟩
  | _, .borrow r m p, Γ => do
    guardB (decide (look Γ r = none)) .borrow .notFresh
    let τ₀ ← ownedOr (look Γ p.root) .borrow .notOwned
    match Ty.at τ₀ p.steps with
    | none => .error ⟨.borrow, .notAt⟩
    | some τ => do
      guardB (plainS p.steps) .borrow .notPlain
      return put Γ r (some (.ref m [p] τ))
  | E, .read x r, Γ => do
    guardB (decide (look Γ x = none)) .read .notFresh
    match look Γ r with
    | some (.ref _ P τ) => do
      guardB (copyableB τ) .read .notCopyable
      guardB (P.all (fun p => E.canRead p)) .read .notReadable
      return put Γ x (some (.owned τ))
    | _ => .error ⟨.read, .notRef⟩
  | E, .assign r y, Γ =>
    match look Γ r with
    | some (.ref .edit P τ) => do
      let τy ← ownedOr (look Γ y) .assign .notOwned
      guardB (decide (τy = τ)) .assign .notEqual
      guardB (decide (look (consumeVarF Γ y) r = some (.ref .edit P τ))) .assign .notEqual
      guardB (P.all (fun p => E.canWrite p)) .assign .notWritable
      return killAllF E.kill (P.map (fun p => (p, τ))) (consumeVarF Γ y)
    | _ => .error ⟨.assign, .notRef⟩
  | _, .drop x, Γ => do
    guardB (ownedTy (look Γ x)).isSome .drop .notOwned
    return consumeVarF Γ x
  | E, .matchRef r y c₁ c₂, Γ =>
    match look Γ r with
    | some (.ref m P (.sum a b)) => do
      guardB (decide (look Γ y = none)) .matchRef .notFresh
      guardB (P.all (fun p => E.canRead p)) .matchRef .notReadable
      let Γ₁ ← run E c₁ (put Γ y (some (.ref m (P.map fun p => p.ext .inl) a)))
      let Γ₂ ← run E c₂ (put Γ y (some (.ref m (P.map fun p => p.ext .inr) b)))
      guardB (nonOwned (look Γ₁ y) && nonOwned (look Γ₂ y)) .matchRef .payloadOwned
      match joinF Γ₁ Γ₂ with
      | some J => .ok (put J y (some .gone))
      | none => .error ⟨.matchRef, .joinConflict⟩
    | _ => .error ⟨.matchRef, .notRef⟩
  | _, .reborrow r s step, Γ => do
    guardB (decide (look Γ r = none)) .reborrow .notFresh
    match look Γ s with
    | some (.ref m P (.prod a b)) =>
      match Ty.at (.prod a b) [step] with
      | some τ => .ok (put Γ r (some (.ref m (P.map fun p => p.ext step) τ)))
      | none => .error ⟨.reborrow, .notAt⟩
    | _ => .error ⟨.reborrow, .notRef⟩
  | _, .refcopy r s, Γ => do
    guardB (decide (look Γ r = none)) .refcopy .notFresh
    match look Γ s with
    | some (.ref m P τ) => .ok (put Γ r (some (.ref m P τ)))
    | _ => .error ⟨.refcopy, .notRef⟩
  | E, .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body, Γ => do
    let t ← ownedOr (look Γ xa) .call .notOwned
    let Γc := consumeVarF Γ xa
    match look Γc r₁, look Γc r₂ with
    | some (.ref m₁ P₁ t₁), some (.ref m₂ P₂ t₂) => do
      guardB (decide [a₁, a₂, xp, ρ₁, ρ₂, out].Nodup) .call .callArgFresh
      guardB ([a₁, a₂, xp, ρ₁, ρ₂, out].all (fun x => decide (look Γc x = none)))
        .call .callArgFresh
      guardB (declOK E ρ₁ ρ₂ t₁ t₂ P₁ P₂ decl.W decl.Rd) .call .callDecl
      guardB (disjOK E Γc decl P₁ P₂) .call .callDisjoint
      let Δ ← run (callRow (toCtx Γc) ρ₁ ρ₂ (disRel ρ₁ ρ₂ decl.disj) decl.W decl.Rd) body
        (calleeF Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t)
      let Γk := killAllF E.kill (callKills ρ₁ P₁ P₂ decl.W) Γc
      retBind Γk Δ out dst ρ₁ ρ₂ P₁ P₂
    | _, _ => .error ⟨.call, .callArgNotRef⟩

end Iona.Oracle
