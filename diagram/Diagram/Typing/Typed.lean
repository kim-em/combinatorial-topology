module

public import Diagram.Typing.Nbhd
public import Diagram.Internal.Cell

/-!
# Diagram.Typing.Typed — the reference local typing predicate (Dorn Ch. 8)

For a checked presentation `P` (K1) and an `m`-diagram code `d`, `LocalTyped P m d` says:
for **every** point `p` of `d` (a finite set, so the predicate does not depend on any
traversal order), with label `c` whose generator `g` has dimension `k`:

1. `c` is positively oriented (the directed fragment; see below), `k ≤ m`, and `g` has an
   atomic cone `⟦g⟧` in `P` of dimension `k`;
2. the minimal neighbourhood `d//p` (`Diagram.Typing.Nbhd`), normalised, equals the
   normalised `(m-k)`-fold identity on `⟦g⟧`:

   `NF(d//p) = NF(Id^{m-k} ⟦g⟧)`  (Dorn `anc.tex:7660`, with `//p`, not `//ip_g`).

Everything is compared on dense diagrams over the label level `labLevel P.sig pg`
(`pg` = ports typed by the cones), so the comparison sees points with orientation, typed
incidences with frame labels, globularity and both boundaries of the neighbourhood — not
only the central generator name.  Normal forms are N3's absolute normal forms (relative
normalisation with the empty sink) over that level.

**Before or after normalisation.**  The predicate is stated on the code as given (before
normalisation): neighbourhoods are cut out of the unnormalised diagram and only then
normalised.  This is Dorn's definition.  Invariance under permitted degeneracies (identity
levels, weak units) is the reason for the choice; it is not yet proved here.

**Directed fragment.**  Points of orientation `neg`/`zero` are rejected: their reference
neighbourhood is a reflected cone, which needs the orientation action on cones and its
cancellation evidence (PLAN §7.1 `FrameLabel`).  That extension is not part of this file.

`PointTyped` compares normal forms with propositional equality; `pointOK` uses the Boolean
equality `eqOps`, which `eqOps_sound` shows decides it.  `checkLocal` evaluates `pointOK` at
every point; `checkLocal_iff` is `checkLocal = true ↔ LocalTyped` on this finite decidable
fragment.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Boolean equality of dense diagrams -/

/-- Boolean equality on one level. -/
structure EqOps (L : Level) where
  eqO : L.Obj → L.Obj → Bool
  eqM : L.Mor → L.Mor → Bool

variable {L : Level}

/-- Equality of zigzags. -/
def eqZ (E : EqOps L) (X Y : Zigzag L) : Bool :=
  if h : X.len = Y.len then
    (List.finRange (X.len + 1)).all (fun i => E.eqO (X.reg i) (Y.reg (Fin.cast (by omega) i))) &&
    (List.finRange X.len).all (fun j => E.eqO (X.sing j) (Y.sing (Fin.cast h j))) &&
    (List.finRange X.len).all (fun j => E.eqM (X.fwd j) (Y.fwd (Fin.cast h j))) &&
    (List.finRange X.len).all (fun j => E.eqM (X.bwd j) (Y.bwd (Fin.cast h j)))
  else false

/-- Equality of zigzag maps. -/
def eqZM (E : EqOps L) (f g : ZMap L) : Bool :=
  eqZ E f.dom g.dom && eqZ E f.cod g.cod &&
  if h : f.dom.len = g.dom.len ∧ f.cod.len = g.cod.len then
    (List.finRange f.dom.len).all (fun j =>
      (f.sing j).val == (g.sing (Fin.cast h.1 j)).val &&
      E.eqM (f.singC j) (g.singC (Fin.cast h.1 j))) &&
    (List.finRange (f.cod.len + 1)).all (fun i =>
      (f.reg i).val == (g.reg (Fin.cast (by omega) i)).val &&
      E.eqM (f.regC i) (g.regC (Fin.cast (by omega) i)))
  else false

def EqOps.zz (E : EqOps L) : EqOps L.zz := ⟨eqZ E, eqZM E⟩


/-- Boolean equality ops that decide equality. -/
def EqOps.Sound (E : EqOps L) : Prop :=
  (∀ a b, E.eqO a b = true ↔ a = b) ∧ (∀ f g, E.eqM f g = true ↔ f = g)

theorem zigzag_ext {X Y : Zigzag L} (h : X.len = Y.len)
    (hr : ∀ i, X.reg i = Y.reg (Fin.cast (by omega) i))
    (hs : ∀ j, X.sing j = Y.sing (Fin.cast h j))
    (hf : ∀ j, X.fwd j = Y.fwd (Fin.cast h j))
    (hb : ∀ j, X.bwd j = Y.bwd (Fin.cast h j)) : X = Y := by
  cases X; cases Y; simp only at h; subst h
  simp only [Fin.cast_eq_self] at hr hs hf hb
  congr <;> funext i <;> simp [hr, hs, hf, hb]

theorem eqZ_iff {E : EqOps L} (hE : E.Sound) (X Y : Zigzag L) : eqZ E X Y = true ↔ X = Y := by
  constructor
  · intro hxy
    unfold eqZ at hxy
    split at hxy
    · rename_i h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, hE.1, hE.2] at hxy
      exact zigzag_ext h hxy.1.1.1 hxy.1.1.2 hxy.1.2 hxy.2
    · exact absurd hxy (by simp)
  · rintro rfl
    simp [eqZ, hE.1, hE.2]

theorem zmap_ext {f g : ZMap L} (hd : f.dom = g.dom) (hc : f.cod = g.cod)
    (hs : ∀ j, (f.sing j).val = (g.sing (Fin.cast (by rw [hd]) j)).val)
    (hsc : ∀ j, f.singC j = g.singC (Fin.cast (by rw [hd]) j))
    (hr : ∀ i, (f.reg i).val = (g.reg (Fin.cast (by rw [hc]) i)).val)
    (hrc : ∀ i, f.regC i = g.regC (Fin.cast (by rw [hc]) i)) : f = g := by
  cases f; cases g; simp only at hd hc; subst hd; subst hc
  simp only [Fin.cast_eq_self] at hs hsc hr hrc
  congr <;> funext i <;> first | exact Fin.ext (hs i) | exact Fin.ext (hr i) | simp [hsc, hrc]

theorem eqZM_iff {E : EqOps L} (hE : E.Sound) (f g : ZMap L) : eqZM E f g = true ↔ f = g := by
  constructor
  · intro hfg
    unfold eqZM at hfg
    simp only [Bool.and_eq_true, eqZ_iff hE] at hfg
    obtain ⟨⟨hd, hc⟩, hrest⟩ := hfg
    split at hrest
    · rename_i h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, hE.2,
        beq_iff_eq] at hrest
      exact zmap_ext hd hc (fun j => (hrest.1 j).1) (fun j => (hrest.1 j).2)
        (fun i => (hrest.2 i).1) (fun i => (hrest.2 i).2)
    · exact absurd hrest (by simp)
  · rintro rfl
    simp [eqZM, eqZ_iff hE, hE.2]

theorem EqOps.Sound.zz {E : EqOps L} (hE : E.Sound) : E.zz.Sound :=
  ⟨eqZ_iff hE, eqZM_iff hE⟩


variable (sig : Signature) (pg : Gen → FrameLabel → Option Gen)

/-- Equality in every dimension of the label level. -/
def eqOps : (n : Nat) → EqOps (LL sig pg n)
  | 0 => ⟨fun (a b : Cell0) => decide (a = b), fun (f g : LMor) => decide (f = g)⟩
  | n + 1 => (eqOps n).zz

/-- Boolean equality is equality in every dimension. -/
theorem eqOps_sound : (n : Nat) → (eqOps sig pg n).Sound
  | 0 => ⟨fun (a b : Cell0) => decide_eq_true_iff (p := a = b),
      fun (f g : LMor) => decide_eq_true_iff (p := f = g)⟩
  | n + 1 => (eqOps_sound n).zz


/-! ## Normal forms and iterated identities -/

/-- N3's operations on the label level: the rigid base with the identity test. -/
def labOps : NormOps (labLevel sig pg) :=
  NormOps.rigidBase _ (fun f => decide ((f : LMor).1 = (f : LMor).2.2))

/-- The absolute normal form of an `n`-diagram (the domain of its normalisation). -/
def nf (n : Nat) (X : (LL sig pg n).Obj) : (LL sig pg n).Obj :=
  (LL sig pg n).src (((labOps sig pg).iter n).norm X [])

/-- `Id` from dimension `k` up to dimension `m` (`none` if `m < k`). -/
def idTo (k : Nat) : (m : Nat) → (LL sig pg k).Obj → Option (LL sig pg m).Obj
  | 0, X => if h : k = 0 then some (h ▸ X) else none
  | m + 1, X =>
    if h : k = m + 1 then some (h ▸ X)
    else (idTo k m X).map fun Y => show (LL sig pg (m + 1)).Obj from Zigzag.identity Y

end Diagram.Typing

/-- Ports typed by the atomic cones of a checked presentation. -/
def Diagram.Internal.CheckedPres.pg (P : Diagram.Internal.CheckedPres) :
    Diagram.Core.Gen → Diagram.Core.FrameLabel → Option Diagram.Core.Gen :=
  Diagram.Typing.portGen P.sig P.cones

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## The predicate -/

/-- The atomic cone of a generator, with its dimension. -/
def coneOf (P : CheckedPres) (g : Gen) : Option (Σ n, Diag n) :=
  match P.cones[g.id]? with
  | some (some c) => if c.1 = g.dim then some c else none
  | _ => none

/-- The two sides compared at a point `p` of `d`: the minimal neighbourhood `d//p` and the
`(m-k)`-fold identity on the atomic cone of `p`'s generator, both dense over the label level.
`none` if `p` has no label, the code or the cone does not decode, the cone is missing or of the
wrong dimension, `m < k`, or the neighbourhood cannot be cut out. -/
def sides (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    Option ((LL P.sig P.pg m).Obj × (LL P.sig P.pg m).Obj) := do
  let c ← labelAt P.sig m d p
  let D ← decD P.sig P.pg m d
  let ⟨k, cg⟩ ← coneOf P c.gen
  let G ← decD P.sig P.pg k cg
  let G' ← idTo P.sig P.pg k m G
  let e ← (NbOps.iter (labLevel P.sig P.pg) m).nbhd D p
  let N ← (NbOps.iter (labLevel P.sig P.pg) m).restrict D e
  pure (N, G')

/-- **The local typing condition at a point** (Dorn Ch. 8): `p` is labelled by a positively
oriented `c`, and `NF(d//p) = NF(Id^{m-k} ⟦c.gen⟧)`. -/
def PointTyped (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) : Prop :=
  (∃ c, labelAt P.sig m d p = some c ∧ c.ori = .pos) ∧
  ∃ N G, sides P m d p = some (N, G) ∧ nf P.sig P.pg m N = nf P.sig P.pg m G

/-- The local condition at one point, as a Boolean. -/
def pointOK (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) : Bool :=
  (match labelAt P.sig m d p with
   | some c => c.ori == .pos
   | none => false) &&
  match sides P m d p with
  | some (N, G) => (eqOps P.sig P.pg m).eqO (nf P.sig P.pg m N) (nf P.sig P.pg m G)
  | none => false

theorem pointOK_iff (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    pointOK P m d p = true ↔ PointTyped P m d p := by
  unfold pointOK PointTyped
  rw [Bool.and_eq_true]
  apply and_congr
  · cases labelAt P.sig m d p <;> simp
  · rcases sides P m d p with _ | ⟨N, G⟩
    · simp
    · simp [(eqOps_sound P.sig P.pg m).1]

/-- **Local typing** (reference predicate): every point of the diagram satisfies the local
condition.  Quantifies over the finite set of points, independent of traversal order. -/
def LocalTyped (P : CheckedPres) (m : Nat) (d : Diag m) : Prop :=
  ∀ p ∈ points P.sig m d, PointTyped P m d p

/-- The checker. -/
def checkLocal (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  (points P.sig m d).all (pointOK P m d)

/-- **`checkLocal = true ↔ LocalTyped`** on the finite decidable fragment. -/
theorem checkLocal_iff (P : CheckedPres) (m : Nat) (d : Diag m) :
    checkLocal P m d = true ↔ LocalTyped P m d := by
  simp [checkLocal, LocalTyped, List.all_eq_true, pointOK_iff]

instance (P : CheckedPres) (m : Nat) (d : Diag m) : Decidable (LocalTyped P m d) :=
  decidable_of_iff _ (checkLocal_iff P m d)

end Diagram.Typing
