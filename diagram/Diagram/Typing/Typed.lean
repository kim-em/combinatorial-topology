module

public import Diagram.Typing.Nbhd
public import Diagram.Internal.Cell
public import Diagram.Typing.DecodeFast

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

Everything is compared on dense diagrams over the label level `labLevel P.sig`
(ports typed by K0's `GenEntry.ports`, `sigPortGen`), so the comparison sees points with orientation, typed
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


variable (sig : Signature)

/-- Equality in every dimension of the label level. -/
def eqOps : (n : Nat) → EqOps (LL sig n)
  | 0 => ⟨fun (a b : Cell0) => decide (a = b), fun (f g : LMor) => decide (f = g)⟩
  | n + 1 => (eqOps n).zz

/-- Boolean equality is equality in every dimension. -/
theorem eqOps_sound : (n : Nat) → (eqOps sig n).Sound
  | 0 => ⟨fun (a b : Cell0) => decide_eq_true_iff (p := a = b),
      fun (f g : LMor) => decide_eq_true_iff (p := f = g)⟩
  | n + 1 => (eqOps_sound n).zz


/-! ## Normal forms and iterated identities -/

/-- N3's operations on the label level: the rigid base with the identity test. -/
def labOps : NormOps (labLevel sig) :=
  NormOps.rigidBase _ (fun f => decide ((f : LMor).1 = (f : LMor).2.2))

/-- The absolute normal form of an `n`-diagram (the domain of its normalisation). -/
def nf (n : Nat) (X : (LL sig n).Obj) : (LL sig n).Obj :=
  (LL sig n).src (((labOps sig).iter n).norm X [])

/-- `Id` from dimension `k` up to dimension `m` (`none` if `m < k`). -/
def idTo (k : Nat) : (m : Nat) → (LL sig k).Obj → Option (LL sig m).Obj
  | 0, X => if h : k = 0 then some (h ▸ X) else none
  | m + 1, X =>
    if h : k = m + 1 then some (h ▸ X)
    else (idTo k m X).map fun Y => show (LL sig (m + 1)).Obj from Zigzag.identity Y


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
    Option ((LL P.sig m).Obj × (LL P.sig m).Obj) := do
  let c ← labelAt P.sig m d p
  let D ← decD P.sig m d
  let ⟨k, cg⟩ ← coneOf P c.gen
  let G ← decD P.sig k cg
  let G' ← idTo P.sig k m G
  let e ← (NbOps.iter (labLevel P.sig) m).nbhd D p
  let N ← (NbOps.iter (labLevel P.sig) m).restrict D e
  pure (N, G')

/-- **The local typing condition at a point** (Dorn Ch. 8): `p` is labelled by a positively
oriented `c`, and `NF(d//p) = NF(Id^{m-k} ⟦c.gen⟧)`. -/
def PointTyped (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) : Prop :=
  (∃ c, labelAt P.sig m d p = some c ∧ c.ori = .pos) ∧
  ∃ N G, sides P m d p = some (N, G) ∧ nf P.sig m N = nf P.sig m G

/-- The local condition at one point, as a Boolean. -/
def pointOK (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) : Bool :=
  (match labelAt P.sig m d p with
   | some c => c.ori == .pos
   | none => false) &&
  match sides P m d p with
  | some (N, G) => (eqOps P.sig m).eqO (nf P.sig m N) (nf P.sig m G)
  | none => false

theorem pointOK_iff (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    pointOK P m d p = true ↔ PointTyped P m d p := by
  unfold pointOK PointTyped
  rw [Bool.and_eq_true]
  apply and_congr
  · cases labelAt P.sig m d p <;> simp
  · rcases sides P m d p with _ | ⟨N, G⟩
    · simp
    · simp [(eqOps_sound P.sig m).1]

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

/-! ## Fast evaluation in the kernel

`decide +kernel` evaluates the checker lazily and memoises only syntactically equal terms.
The versions below compute the same values with every intermediate result shared: the
decoder `decDF` (`decDF_eq`), the list-memoised normaliser `NormOps.iterL` (`iterL_eq`),
neighbourhood operations and Boolean equality that take their arguments apart first
(`NbOps.iterC_eq`, `eqOpsF_eq`).  `checkLocalF = checkLocal` (`checkLocalF_eq`), and the
`Decidable (LocalTyped P m d)` instance uses `checkLocalF`. -/

/-- `eqZ`, taking the arguments apart first. -/
def eqZC (E : EqOps L) (X Y : Zigzag L) : Bool :=
  match X, Y with
  | ⟨a, b, c, d, e⟩, ⟨a', b', c', d', e'⟩ => eqZ E ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩

/-- `eqZM`, taking the arguments apart first (also when comparing domains and codomains). -/
def eqZMC (E : EqOps L) (f g : ZMap L) : Bool :=
  match f, g with
  | ⟨X, Y, s, r, sc, rc⟩, ⟨X', Y', s', r', sc', rc'⟩ =>
    eqZC E X X' && eqZC E Y Y' &&
    if h : X.len = X'.len ∧ Y.len = Y'.len then
      (List.finRange X.len).all (fun j =>
        (s j).val == (s' (Fin.cast h.1 j)).val && E.eqM (sc j) (sc' (Fin.cast h.1 j))) &&
      (List.finRange (Y.len + 1)).all (fun i =>
        (r i).val == (r' (Fin.cast (by omega) i)).val &&
        E.eqM (rc i) (rc' (Fin.cast (by omega) i)))
    else false

theorem eqZC_eq (E : EqOps L) : eqZC E = eqZ E := by
  funext X Y; cases X; cases Y; rfl

theorem eqZMC_eq (E : EqOps L) : eqZMC E = eqZM E := by
  funext f g; cases f; cases g
  simp only [eqZMC, eqZM, eqZC_eq]

/-- `EqOps.zz` through `eqZC`, `eqZMC`. -/
def EqOps.zzC (E : EqOps L) : EqOps L.zz := ⟨eqZC E, eqZMC E⟩

theorem EqOps.zzC_eq (E : EqOps L) : E.zzC = E.zz := by
  simp only [EqOps.zzC, EqOps.zz, eqZC_eq, eqZMC_eq]

/-- `eqOps` through `EqOps.zzC`. -/
def eqOpsF : (n : Nat) → EqOps (LL sig n)
  | 0 => eqOps sig 0
  | n + 1 => (eqOpsF n).zzC

theorem eqOpsF_eq : ∀ n, eqOpsF sig n = eqOps sig n
  | 0 => rfl
  | n + 1 => by rw [eqOpsF, EqOps.zzC_eq, eqOpsF_eq n]; rfl

/-- The absolute normal form, through the list-memoised normaliser. -/
def nfF (n : Nat) (X : (LL sig n).Obj) : (LL sig n).Obj :=
  (LL sig n).src (((labOps sig).iterL n).norm X [])

theorem nfF_eq (n : Nat) : nfF sig n = nf sig n := by
  funext X
  simp only [nfF, nf, NormOps.iterL_eq]

/-- `sides` through the fast decoder and neighbourhood operations. -/
def sidesF (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    Option ((LL P.sig m).Obj × (LL P.sig m).Obj) := do
  let c ← labelAt P.sig m d p
  let D ← decDF P.sig m d
  let ⟨k, cg⟩ ← coneOf P c.gen
  let G ← decDF P.sig k cg
  let G' ← idTo P.sig k m G
  let e ← (NbOps.iterC (labLevel P.sig) m).nbhd D p
  let N ← (NbOps.iterC (labLevel P.sig) m).restrict D e
  pure (N, G')

theorem sidesF_eq (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    sidesF P m d p = sides P m d p := by
  simp only [sidesF, sides, decDF_eq, NbOps.iterC_eq]

/-- `pointOK`, evaluated fast. -/
def pointOKF (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) : Bool :=
  (match labelAt P.sig m d p with
   | some c => c.ori == .pos
   | none => false) &&
  match sidesF P m d p with
  | some (N, G) => (eqOpsF P.sig m).eqO (nfF P.sig m N) (nfF P.sig m G)
  | none => false

theorem pointOKF_eq (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    pointOKF P m d p = pointOK P m d p := by
  simp only [pointOKF, pointOK, sidesF_eq, eqOpsF_eq, nfF_eq]

/-! ### Normalising each neighbourhood once

Many points have neighbourhoods with the same content (in the syllepsis, 47 distinct
neighbourhoods among 375 points).  `checkLocalGo` keeps the pairs `(N, G)` already checked and
compares a new pair with them (`eqOpsF`) before normalising; only a new pair is normalised.
Every stored pair has equal normal forms, so a hit gives the same answer as the
normalisation (`checkLocalGo_eq`). -/

/-- `pointOKF` along a list of points, normalising only pairs not in `memo`. -/
def checkLocalGo (P : CheckedPres) (m : Nat) (d : Diag m) :
    List (List Height) → List ((LL P.sig m).Obj × (LL P.sig m).Obj) → Bool
  | [], _ => true
  | p :: ps, memo =>
    (match labelAt P.sig m d p with
     | some c => c.ori == .pos
     | none => false) &&
    match sidesF P m d p with
    | some (N, G) =>
      if memo.any (fun q => (eqOpsF P.sig m).eqO G q.2 && (eqOpsF P.sig m).eqO N q.1) then
        checkLocalGo P m d ps memo
      else
        (eqOpsF P.sig m).eqO (nfF P.sig m N) (nfF P.sig m G) &&
          checkLocalGo P m d ps ((N, G) :: memo)
    | none => false

theorem checkLocalGo_eq (P : CheckedPres) (m : Nat) (d : Diag m) :
    ∀ (ps : List (List Height)) (memo : List ((LL P.sig m).Obj × (LL P.sig m).Obj)),
      (∀ q ∈ memo, nf P.sig m q.1 = nf P.sig m q.2) →
      checkLocalGo P m d ps memo = ps.all (pointOK P m d)
  | [], _, _ => rfl
  | p :: ps, memo, hm => by
    have hE := eqOps_sound P.sig m
    rw [List.all_cons, ← pointOKF_eq, checkLocalGo, pointOKF, Bool.and_assoc]
    congr 1
    rcases sidesF P m d p with _ | ⟨N, G⟩
    · rfl
    · simp only
      split
      · rename_i hhit
        obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hhit
        simp only [Bool.and_eq_true, eqOpsF_eq, hE.1] at hqe
        obtain ⟨rfl, rfl⟩ := hqe
        rw [checkLocalGo_eq P m d ps memo hm, eqOpsF_eq, nfF_eq,
          (hE.1 _ _).mpr (hm q hq), Bool.true_and]
      · rw [eqOpsF_eq, nfF_eq]
        cases hNG : (eqOps P.sig m).eqO (nf P.sig m N) (nf P.sig m G)
        · rfl
        · rw [Bool.true_and, Bool.true_and]
          refine checkLocalGo_eq P m d ps _ ?_
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact (hE.1 _ _).mp hNG
          · exact hm q hq

/-- The checker, evaluated fast. -/
def checkLocalF (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  checkLocalGo P m d (points P.sig m d) []

theorem checkLocalF_eq (P : CheckedPres) (m : Nat) (d : Diag m) :
    checkLocalF P m d = checkLocal P m d :=
  checkLocalGo_eq P m d _ [] (by simp)

/-- Decided by the fast checker (`checkLocalF_eq`, `checkLocal_iff`). -/
instance (P : CheckedPres) (m : Nat) (d : Diag m) : Decidable (LocalTyped P m d) :=
  decidable_of_iff _ ((checkLocalF_eq P m d).symm ▸ checkLocal_iff P m d)

end Diagram.Typing
