module

public import Diagram.Theory.Normalize.ZDiagram
public import Mathlib.Logic.Relation

/-!
# Diagram.Theory.Decide.Equiv — the decided equivalence of dense `n`-diagrams (PLAN §7.2 N4)

The fragment: valid dense `(n + 1)`-diagrams `VDiag L n` (zigzags in `L.iter n` with
`Zigzag.OK`), for every `n`, over a lawful level `L` with decidable equality.

* **Generators.** `Step L n X Y`: `Y` is the target of a tower coarsening of `X`
  (`TC n`, the labelled coarsenings of the dense tower of `X` over the point, at every
  level).  `TC` is defined without reference to the normaliser.  The coordinates of a dense
  diagram are its frame positions `Fin`, and a coordinate isomorphism of a frame-ordered
  interval is an identity (`Normalize.eq_id_of_isCoarsening`), so the allowed coordinate
  isomorphisms are the identity coarsenings, which are steps.
* **Unrestricted boundaries.** `Equivalent L n` is the equivalence closure of `Step`.
  A step may change the boundary: it coarsens the source and target `n`-diagrams too.
  **Boundary transport composes**: the boundary normal forms are invariant along
  every composite of steps (`Equivalent.bnf_source`, `Equivalent.bnf_target`), so equivalent
  diagrams have equivalent boundaries one dimension down (`Equivalent.source`,
  `Equivalent.target`).  The key lemma is that the normaliser commutes with the boundary
  (`normalizeZ_source`, `normalizeZ_target`): the regular endpoints of the total poset over
  the point receive no arrows, so their inclusions are open and `NF_pull` applies.
* **Normal form.** `nfZ X := normalizeZ n X.1 X.2`, the top-first normaliser on main.
  - soundness of the normalising arrow, `step_nf`, `equivalent_nf`;
  - invariance under every generator, `Step.nfZ_eq`;
  - idempotence, `nfZ_nf`;
  - uniqueness: the normaliser is the only terminal tower coarsening, and the normal form of
    a strict dense diagram is unique on the nose (labelled isomorphisms of frame-ordered
    diagrams are identities), `isTop_iff_eq_normalizeZC`.
* **Decision.** `equivalent_iff : Equivalent L n X Y ↔ nfZ X = nfZ Y`, with a
  `Decidable` instance under `[Fact (Lawful L)]`.  Positive witnesses are the two normalising
  steps (`equivalent_of_nfZ_eq`); a negative answer is the checked inequality of the normal
  forms (`not_equivalent_of_nfZ_ne`).
* **Fixed boundaries.** `StepFix` keeps the source and target diagrams equal, and
  `EquivalentFix` is its equivalence closure.  On diagrams whose boundaries are normal
  (`NormalBoundary`, automatic for `1`-diagrams), `equivalentFix_iff` decides it by the same
  normal form.
-/

@[expose] public section

namespace Diagram.Theory.Decide

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Relative

variable {L : Level}

/-- Valid dense `(n + 1)`-diagrams labelled in `L`. -/
abbrev VDiag (L : Level) (n : ℕ) : Type := {X : Zigzag (L.iter n) // X.OK}

theorem VDiag.bundle_ok {n : ℕ} (X : VDiag L n) : (ZBundle.ofZigzag X.1).OK :=
  (ZBundle.ofZigzag_ok_iff X.1).2 X.2

/-! ## Generators and the equivalence -/

/-- **The elementary generating maps**: `Y` is the target of a tower coarsening of `X`. -/
def Step (L : Level) (n : ℕ) (X Y : VDiag L n) : Prop :=
  ∃ R : TC n (ZBundle.ofZigzag X.1) X.bundle_ok, (TC.target R).fib 0 = Y.1

/-- **The equivalence** with unrestricted boundaries: the equivalence closure of `Step`. -/
def Equivalent (L : Level) (n : ℕ) : VDiag L n → VDiag L n → Prop :=
  Relation.EqvGen (Step L n)

theorem target_eq_ofZigzag {n : ℕ} {X : Zigzag (L.iter n)} {hX : (ZBundle.ofZigzag X).OK}
    (R : TC n (ZBundle.ofZigzag X) hX) :
    TC.target R = ZBundle.ofZigzag ((TC.target R).fib 0) :=
  (ZBundle.pointEquiv.left_inv _).symm

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- The strict normal form of a valid dense diagram. -/
abbrev nfZ {n : ℕ} (X : VDiag L n) : Zigzag (L.iter n) := normalizeZ n X.1 X.2

variable (hL : Lawful L)
include hL

/-- The normal form, as a valid diagram. -/
def nfV {n : ℕ} (X : VDiag L n) : VDiag L n := ⟨nfZ X, normalizeZ_ok hL n X.1 X.2⟩

/-- **Soundness of the normalising arrow**: the normaliser is a step. -/
theorem step_nf {n : ℕ} (X : VDiag L n) : Step L n X (nfV hL X) := ⟨normalizeZC n X.1 X.2, rfl⟩

theorem equivalent_nf {n : ℕ} (X : VDiag L n) : Equivalent L n X (nfV hL X) :=
  Relation.EqvGen.rel _ _ (step_nf hL X)

/-- **Invariance under every generator.** -/
theorem Step.nfZ_eq {n : ℕ} {X Y : VDiag L n} (h : Step L n X Y) : nfZ Y = nfZ X := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨Y, hY⟩ := Y
  subst hR
  have e := normalizeZ_target (hX := X.2) hL R
  have e' : NF n (ZBundle.ofZigzag ((TC.target R).fib 0)) ((ZBundle.ofZigzag_ok_iff _).2 hY) =
      NF n (TC.target R) (TC.target_ok' hL _ R) :=
    NF_congr n (target_eq_ofZigzag R).symm _ _
  have h := congrArg (fun E => ZBundle.fib E 0) (e'.trans e)
  exact h

theorem Equivalent.nfZ_eq {n : ℕ} {X Y : VDiag L n} (h : Equivalent L n X Y) : nfZ X = nfZ Y := by
  induction h with
  | rel _ _ h => exact (Step.nfZ_eq hL h).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Idempotence.** -/
theorem nfZ_nf {n : ℕ} (X : VDiag L n) : nfZ (nfV hL X) = nfZ X := Step.nfZ_eq hL (step_nf hL X)

/-- **Positive witness**: equal normal forms give an explicit zigzag of two steps. -/
theorem equivalent_of_nfZ_eq {n : ℕ} {X Y : VDiag L n} (h : nfZ X = nfZ Y) : Equivalent L n X Y := by
  have e : nfV hL X = nfV hL Y := Subtype.ext h
  exact Relation.EqvGen.trans _ _ _ (equivalent_nf hL X)
    (e ▸ Relation.EqvGen.symm _ _ (equivalent_nf hL Y))

/-- **N4 decision theorem, unrestricted boundaries.** -/
theorem equivalent_iff {n : ℕ} (X Y : VDiag L n) : Equivalent L n X Y ↔ nfZ X = nfZ Y :=
  ⟨Equivalent.nfZ_eq hL, equivalent_of_nfZ_eq hL⟩

/-- **Checked negative comparison.** -/
theorem not_equivalent_of_nfZ_ne {n : ℕ} {X Y : VDiag L n} (h : nfZ X ≠ nfZ Y) :
    ¬ Equivalent L n X Y := fun e => h (Equivalent.nfZ_eq hL e)

/-- **Uniqueness**: a tower coarsening of `X` is terminal iff it is the normaliser. -/
theorem isTop_iff {n : ℕ} (X : VDiag L n) (R : TC n (ZBundle.ofZigzag X.1) X.bundle_ok) :
    IsTop R ↔ R = normalizeZC n X.1 X.2 := isTop_iff_eq_normalizeZC hL R

end

/-! ## Boundaries -/

namespace Boundary

/-- The inclusion of a regular element of the total poset of a bundle over a base without
arrows. -/
def ptQ (B : OBundle) (b : Fin B.n) (i : Fin (B.len b + 1)) : GMap Graph.point B.total where
  v _ := B.vtx b (rPos i)
  path e := e.elim0
  isPath e := e.elim0

/-- Over a base without arrows, no arrow of the total poset ends at a regular element. -/
theorem tgt_ne_rPos (B : OBundle) (hB : B.na = 0) (a : Fin B.total.na) (b : Fin B.n)
    (i : Fin (B.len b + 1)) : B.total.tgt a ≠ B.vtx b (rPos i) := by
  intro h
  have h' : OBundle.TArr.tgt B (B.dec a) = B.vtx b (rPos i) := h
  generalize B.dec a = t at h'
  cases t with
  | fwd b' j =>
    change B.vtx b' (sPos j) = _ at h'
    have h2 := congrArg B.vdec h'
    rw [OBundle.vdec_vtx, OBundle.vdec_vtx] at h2
    have := congrArg (fun s : (Σ b, Pos (B.len b)) => s.2.val) h2
    simp only [sPos_val, rPos_val] at this
    omega
  | bwd b' j =>
    change B.vtx b' (sPos j) = _ at h'
    have h2 := congrArg B.vdec h'
    rw [OBundle.vdec_vtx, OBundle.vdec_vtx] at h2
    have := congrArg (fun s : (Σ b, Pos (B.len b)) => s.2.val) h2
    simp only [sPos_val, rPos_val] at this
    omega
  | sc a' _ => exact absurd a'.isLt (by omega)
  | rc a' _ => exact absurd a'.isLt (by omega)

theorem ptQ_open (B : OBundle) (hB : B.na = 0) (b : Fin B.n) (i : Fin (B.len b + 1)) :
    (ptQ B b i).Open := fun _ a h => absurd h (tgt_ne_rPos B hB a b i)

end Boundary

open Boundary

section Coarse
variable {G : Graph} {M : Level} {E : ZBundle G M} {hE : E.Typed}

/-- A top coarsening keeps the source regular object of every fibre. -/
theorem czOf_reg_zero (c : E.Coarsening hE) (b : Fin G.n) : (ZBundle.czOf c b).reg 0 = (E.fib b).reg 0 :=
  ZBundle.czOf_reg_of_map c b 0 0 (Fin.ext ((c.fib b).isCoarsening.zero))

/-- A top coarsening keeps the target regular object of every fibre. -/
theorem czOf_reg_last (c : E.Coarsening hE) (b : Fin G.n) :
    (ZBundle.czOf c b).reg (Fin.last _) = (E.fib b).reg (Fin.last _) :=
  ZBundle.czOf_reg_of_map c b _ _ (Fin.ext (by
    have := (c.fib b).isCoarsening.last
    simp only [rPos_val, Fin.val_last]
    exact this))

end Coarse

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- The normal form of a boundary: the identity on labels, `normalizeZ` above. -/
def bnf : (n : ℕ) → (a : (L.iter n).Obj) → (L.iter n).ObjOK a → (L.iter n).Obj
  | 0, a, _ => a
  | m + 1, a, h => normalizeZ m a h

variable (hL : Lawful L)
include hL

/-- The fibre of the normalised unfolding over a regular element is the normal form of that
regular slice. -/
theorem NF_unfold_reg (m : ℕ) (X : Zigzag (L.iter (m + 1))) (hX : X.OK) (i : Fin (X.len + 1)) :
    (NF m ((ZBundle.ofZigzag X).unfold ((ZBundle.ofZigzag_ok_iff X).2 hX).typed)
      (ZBundle.unfold_ok ((ZBundle.ofZigzag_ok_iff X).2 hX))).fib
        (((ZBundle.ofZigzag X).toO ((ZBundle.ofZigzag_ok_iff X).2 hX).typed).vtx 0 (rPos i)) =
      normalizeZ m (X.reg i) (hX.reg_ok i) := by
  have hE := (ZBundle.ofZigzag_ok_iff X).2 hX
  set B := (ZBundle.ofZigzag X).toO hE.typed
  set q := ptQ B 0 i
  have e1 : ZBundle.pull q ((ZBundle.ofZigzag X).unfold hE.typed) = ZBundle.ofZigzag (X.reg i) := by
    unfold ZBundle.pull ZBundle.ofZigzag
    congr 1
    · funext _; exact ZBundle.unfold_fib_rPos _ hE.typed 0 i
    · funext e; exact e.elim0
  have e2 := NF_pull hL m q (ptQ_open B rfl 0 i) _ (ZBundle.unfold_ok hE)
  have e3 := NF_congr m e1 (ZBundle.pull_ok (hL.iter m) q (ZBundle.unfold_ok hE))
    ((ZBundle.ofZigzag_ok_iff _).2 (hX.reg_ok i))
  have := congrArg (fun E => ZBundle.fib E 0) (e2.symm.trans e3)
  exact this

/-- **The normaliser commutes with the source boundary.** -/
theorem normalizeZ_source : ∀ (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK),
    (normalizeZ n X hX).source = bnf n X.source (hX.reg_ok 0)
  | 0, _, _ => czOf_reg_zero _ 0
  | m + 1, X, hX => (czOf_reg_zero _ 0).trans (NF_unfold_reg hL m X hX 0)

/-- **The normaliser commutes with the target boundary.** -/
theorem normalizeZ_target' : ∀ (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK),
    (normalizeZ n X hX).target = bnf n X.target (hX.reg_ok _)
  | 0, _, _ => czOf_reg_last _ 0
  | m + 1, X, hX => (czOf_reg_last _ 0).trans (NF_unfold_reg hL m X hX (Fin.last _))

/-- **Boundary transport composes**: the normal forms of the source boundaries agree along
every composite of steps. -/
theorem Equivalent.bnf_source {n : ℕ} {X Y : VDiag L n} (h : Equivalent L n X Y) :
    bnf n X.1.source (X.2.reg_ok 0) = bnf n Y.1.source (Y.2.reg_ok 0) :=
  (normalizeZ_source hL n X.1 X.2).symm.trans
    ((congrArg Zigzag.source (Equivalent.nfZ_eq hL h)).trans (normalizeZ_source hL n Y.1 Y.2))

theorem Equivalent.bnf_target {n : ℕ} {X Y : VDiag L n} (h : Equivalent L n X Y) :
    bnf n X.1.target (X.2.reg_ok _) = bnf n Y.1.target (Y.2.reg_ok _) :=
  (normalizeZ_target' hL n X.1 X.2).symm.trans
    ((congrArg Zigzag.target (Equivalent.nfZ_eq hL h)).trans (normalizeZ_target' hL n Y.1 Y.2))

/-- Equivalent diagrams have equivalent source boundaries, one dimension down. -/
theorem Equivalent.source {m : ℕ} {X Y : VDiag L (m + 1)} (h : Equivalent L (m + 1) X Y) :
    Equivalent L m ⟨X.1.source, X.2.reg_ok 0⟩ ⟨Y.1.source, Y.2.reg_ok 0⟩ :=
  equivalent_of_nfZ_eq hL (Equivalent.bnf_source hL h)

/-- Equivalent diagrams have equivalent target boundaries, one dimension down. -/
theorem Equivalent.target {m : ℕ} {X Y : VDiag L (m + 1)} (h : Equivalent L (m + 1) X Y) :
    Equivalent L m ⟨X.1.target, X.2.reg_ok _⟩ ⟨Y.1.target, Y.2.reg_ok _⟩ :=
  equivalent_of_nfZ_eq hL (Equivalent.bnf_target hL h)

end

/-! ## Fixed boundaries -/

/-- A step that keeps both boundary diagrams. -/
def StepFix (L : Level) (n : ℕ) (X Y : VDiag L n) : Prop :=
  Step L n X Y ∧ X.1.source = Y.1.source ∧ X.1.target = Y.1.target

/-- **The equivalence with fixed boundaries.** -/
def EquivalentFix (L : Level) (n : ℕ) : VDiag L n → VDiag L n → Prop :=
  Relation.EqvGen (StepFix L n)

theorem EquivalentFix.equivalent {n : ℕ} {X Y : VDiag L n} (h : EquivalentFix L n X Y) :
    Equivalent L n X Y :=
  by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ h.1
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem EquivalentFix.source {n : ℕ} {X Y : VDiag L n} (h : EquivalentFix L n X Y) :
    X.1.source = Y.1.source ∧ X.1.target = Y.1.target := by
  induction h with
  | rel _ _ h => exact h.2
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- The fixed-boundary fragment: both boundary diagrams are normal. -/
def NormalBoundary {n : ℕ} (X : VDiag L n) : Prop :=
  bnf n X.1.source (X.2.reg_ok 0) = X.1.source ∧ bnf n X.1.target (X.2.reg_ok _) = X.1.target

instance {n : ℕ} (X : VDiag L n) : Decidable (NormalBoundary X) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every `1`-diagram has normal boundaries (they are labels). -/
theorem normalBoundary_zero (X : VDiag L 0) : NormalBoundary X := ⟨rfl, rfl⟩

variable (hL : Lawful L)
include hL

/-- On the fixed-boundary fragment the normalising arrow keeps the boundaries. -/
theorem stepFix_nf {n : ℕ} (X : VDiag L n) (hX : NormalBoundary X) : StepFix L n X (nfV hL X) :=
  ⟨step_nf hL X, ((normalizeZ_source hL n X.1 X.2).trans hX.1).symm,
    ((normalizeZ_target' hL n X.1 X.2).trans hX.2).symm⟩

/-- **N4 decision theorem, fixed boundaries.** -/
theorem equivalentFix_iff {n : ℕ} {X Y : VDiag L n} (hX : NormalBoundary X)
    (hY : NormalBoundary Y) : EquivalentFix L n X Y ↔ nfZ X = nfZ Y := by
  refine ⟨fun h => Equivalent.nfZ_eq hL h.equivalent, fun h => ?_⟩
  have e : nfV hL X = nfV hL Y := Subtype.ext h
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (stepFix_nf hL X hX))
    (e ▸ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (stepFix_nf hL Y hY)))

end

/-- `Equivalent` is decided by comparing normal forms. -/
instance instDecidableEquivalent [DecidableEq L.Obj] [DecidableEq L.Mor] [Fact (Lawful L)]
    (n : ℕ) : DecidableRel (Equivalent L n) := fun X Y =>
  decidable_of_iff _ (equivalent_iff (Fact.out : Lawful L) X Y).symm

/-- `EquivalentFix` is decided on the fixed-boundary fragment. -/
def decEquivalentFix [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) {n : ℕ}
    (X Y : VDiag L n) (hX : NormalBoundary X) (hY : NormalBoundary Y) :
    Decidable (EquivalentFix L n X Y) :=
  decidable_of_iff _ (equivalentFix_iff hL hX hY).symm

end Diagram.Theory.Decide
