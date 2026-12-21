module

public import Diagram.Typing.Label
public import Diagram.Theory.Shape.DenseSparse
public import Diagram.Internal.Cod

/-!
# Diagram.Typing.Decode — sparse codes as dense diagrams over the label level

`dec sig pg n` decodes an `n`-diagram code into an object of `Zⁿ(labLevel sig pg)` and an
`n`-rewrite (out of a given domain code) into a dense zigzag map, so that N3's relative
normaliser and the dense constructions of K2 apply to codes.

* Level zero: a point is itself; `Rew0.id` is the identity and `Rew0.step a b l` is the
  typed incidence `(a, l, b)`.
* An `(n+1)`-diagram decodes to the zigzag of its decoded slices, with the decoded cospan
  legs.
* A sparse `(n+1)`-rewrite decodes through its dense bodies (`sparseToDense`, K0): the
  singular map is `denseMap` of the bodies, the regular map its Wraith dual, the singular
  components are the decoded singular witnesses, and the regular components are identities
  (sparse rewrites are globular: regular slices are preserved).

Decoding is partial (`Option`): it fails exactly when slices or splices fail or the
lengths do not line up, which a checked code never does.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape

/-! ## Total functions out of partial ones -/

/-- A function on `Fin n` whose values all exist. -/
def optFn {α : Type} {n : Nat} (f : Fin n → Option α) : Option (Fin n → α) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

theorem optFn_eq_some {α : Type} {n : Nat} {f : Fin n → Option α} {g : Fin n → α} :
    optFn f = some g ↔ ∀ i, f i = some (g i) := by
  unfold optFn
  constructor
  · intro h
    split at h
    · cases h; intro i; simp
    · cases h
  · intro h
    split
    · congr 1; funext i; simp [h i]
    · rename_i hn; exact absurd (fun i => by rw [h i]; rfl) hn

/-! ## One level of decoding, for any level operations and any label level -/

section Lift

variable {D R : Type} [Inhabited D] (o : LevelOps D R) (L : Level)
  (dO : D → Option L.Obj) (dM : D → R → Option L.Mor)

/-- Decode a diagram of the next level: the zigzag of its decoded slices and legs. -/
def decZ (d : DiagN D R) : Option (Zigzag L) :=
  match slicesAux o d.source d.cospans with
  | .error _ => none
  | .ok sl => do
    let k := d.cospans.length
    let reg ← optFn fun i : Fin (k + 1) => dO (sl.getD (2 * i.val) default)
    let sing ← optFn fun j : Fin k => dO (sl.getD (2 * j.val + 1) default)
    let fwd ← optFn fun j : Fin k => dM (sl.getD (2 * j.val) default) d.cospans[j].fwd
    let bwd ← optFn fun j : Fin k => dM (sl.getD (2 * (j.val + 1)) default) d.cospans[j].bwd
    pure { len := k, reg, sing, fwd, bwd }

/-- Decode a sparse rewrite of the next level out of `d`, through its dense bodies: the
singular map is `denseMap`, the regular map its Wraith dual, the singular components the
decoded singular witnesses (identities on `keep` heights), the regular components
identities (sparse rewrites are globular). -/
def decZM (d : DiagN D R) (cones : List (Cone R)) : Option (ZMap L) :=
  match decZ o L dO dM d, spliceFwd o 0 cones d.cospans, slicesAux o d.source d.cospans,
      sparseToDense o.idR d.cospans cones with
  | some X, .ok cs', .ok sl, some bs =>
    match decZ o L dO dM ⟨d.source, cs'⟩ with
    | some Y =>
      if h : (bs.flatMap ConeBody.source).length = X.len ∧ bs.length = Y.len then do
        let sm : Fin X.len → Fin Y.len := fun j => Fin.cast h.2 (denseMap bs (Fin.cast h.1.symm j))
        let singC ← optFn fun j : Fin X.len =>
          dM (sl.getD (2 * j.val + 1) default) ((bs.flatMap ConeBody.sing).getD j.val o.idR)
        pure { dom := X, cod := Y, sing := sm, reg := regDual sm, singC,
               regC := fun i => L.id (X.reg (regDual sm i)) }
      else none
    | none => none
  | _, _, _, _ => none

end Lift

variable (sig : Signature) (pg : Gen → FrameLabel → Option Gen)

/-- The labels of a code: `Zⁿ` of the label level. -/
abbrev LL (n : Nat) : Level := (labLevel sig pg).iter n

/-- Level-zero decoding: a point is itself, `Rew0.id` the identity, `Rew0.step a b l` the
typed incidence `(a, l, b)`. -/
def dec0M (c : Cell0) (r : Rew0) : Option LMor :=
  match r with
  | .id => some (c, none, c)
  | .step a b l => some (a, l, b)

/-- Decoders for diagrams and rewrites in dimension `n`. -/
def dec : (n : Nat) →
    (Diag n → Option (LL sig pg n).Obj) × (Diag n → Rew n → Option (LL sig pg n).Mor)
  | 0 => (fun c => some (show Cell0 from c), fun c r => dec0M (show Cell0 from c) (show Rew0 from r))
  | n + 1 =>
    letI := Diagram.Internal.instInhabitedDiag n
    (fun d => decZ (ops sig n) (LL sig pg n) (dec n).1 (dec n).2 (show DiagN (Diag n) (Rew n) from d),
     fun d r => decZM (ops sig n) (LL sig pg n) (dec n).1 (dec n).2
       (show DiagN (Diag n) (Rew n) from d) (show List (Cone (Rew n)) from r))

/-- Decode a diagram. -/
def decD (n : Nat) (d : Diag n) : Option (LL sig pg n).Obj := (dec sig pg n).1 d

/-- Decode a rewrite out of a given domain. -/
def decR (n : Nat) (d : Diag n) (r : Rew n) : Option (LL sig pg n).Mor := (dec sig pg n).2 d r

end Diagram.Typing
