module

public import FCT.Truss.DenseTowerComparisonExist

/-!
# CN6 without a presentation hypothesis (B4; `wt/briefs/N-fct-tower.md`)

A finite poset `B` is presented by its **canonical graph** `canonGraph B`, which has the points as
vertices and an arrow for every `x ≤ y`, along `canonPt B`.  By `TPres.exists_par` and `TPres.eq`,
every fibrewise-open labelled tower `A` over `B` has a unique valid dense tower over the canonical
graph that presents it.  This is `A.denseZ hA`, with presentation `A.denseP hA`.  The main
theorems of `FCT.Truss.DenseTowerComparisonMain` therefore hold for every such tower.

* **`LSTower.existsUnique_tPres`**, `LSTower.denseZ`, `denseZ_ok`, `denseP`, `eq_denseZ`.
* **`LSTower.Out.orderIsoDense`**: `Antisymmetrization (Out A) ≃o TC n (A.denseZ hA) _`.
* **`LSTower.Out.isTop_iff_dense`**: an outgoing coarsening is terminal iff it corresponds to
  diagram's normaliser `TC.N`.
* **`LSTower.Out.denseZ_tgt_of_isTop`**: the dense tower of FCT's normal form is diagram's strict
  normal form `NF` of the dense tower.

Scope as in `FCT.Truss.DenseTowerComparisonMain`: bases in `PartOrd.{0}` for the order statements
(existence and uniqueness of the dense tower hold over any universe), labels in a small category
`C` with `Category.{0}`, dense towers over `catLevel C`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

universe u

/-! ### The canonical graph of a finite poset -/

section CanonGraph

variable (B : Type u) [PartialOrder B] [Finite B]

/-- The **canonical graph** of a finite poset: its points, with an arrow for every `x ≤ y`. -/
noncomputable def canonGraph : Graph :=
  ⟨Nat.card B, Nat.card {q : B × B // q.1 ≤ q.2},
    fun a => Finite.equivFin B (Bundle.canonArr a).1.1,
    fun a => Finite.equivFin B (Bundle.canonArr a).1.2⟩

/-- The vertices of the canonical graph are the points. -/
noncomputable def canonPt : Fin (canonGraph B).n ≃ B := (Finite.equivFin B).symm

variable {B}

lemma canonPt_le (a : Fin (canonGraph B).na) :
    canonPt B ((canonGraph B).src a) ≤ canonPt B ((canonGraph B).tgt a) :=
  Bundle.canonArr_le a

lemma canonPt_gen (b b' : Fin (canonGraph B).n) (h : canonPt B b ≤ canonPt B b') :
    Relation.ReflTransGen (fun c c' => ∃ a, (canonGraph B).src a = c ∧ (canonGraph B).tgt a = c')
      b b' := by
  refine Relation.ReflTransGen.single ⟨Bundle.canonArr.symm ⟨(canonPt B b, canonPt B b'), h⟩, ?_, ?_⟩
  · change Finite.equivFin B (Bundle.canonArr (Bundle.canonArr.symm _)).1.1 = b
    rw [Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply (Finite.equivFin B) (b : Fin (Nat.card B))
  · change Finite.equivFin B (Bundle.canonArr (Bundle.canonArr.symm _)).1.2 = b'
    rw [Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply (Finite.equivFin B) (b' : Fin (Nat.card B))

end CanonGraph

/-! ### The dense tower of a fibrewise-open tower -/

namespace LSTower

variable {C : Type} [Category.{0} C] {n : ℕ} {B : PartOrd.{u}} [Finite B]

/-- **Every fibrewise-open labelled tower over a finite poset is presented** by a valid dense tower
over its canonical graph, and the dense tower is unique (`TPres.eq`). -/
theorem existsUnique_tPres (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    ∃! Z : ZBundle (canonGraph B) ((catLevel C).iter n),
      ∃ hZ : Z.OK, Nonempty (TPres n A.tower A.label (canonPt B) Z hZ) := by
  obtain ⟨Z, hZ, -, hP⟩ :=
    TPres.exists_par n A.tower A.label hA (canonPt B) canonPt_le canonPt_gen
  refine ⟨Z, ⟨hZ, hP⟩, ?_⟩
  rintro Z' ⟨hZ', ⟨P'⟩⟩
  obtain ⟨P⟩ := hP
  exact TPres.eq n _ _ _ Z' Z hZ' hZ P' P

/-- **The dense tower** of a fibrewise-open labelled tower over a finite poset: the dense tower
presenting it over the canonical graph. -/
noncomputable def denseZ (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    ZBundle (canonGraph B) ((catLevel C).iter n) :=
  (existsUnique_tPres A hA).exists.choose

lemma denseZ_ok (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) : (A.denseZ hA).OK :=
  (existsUnique_tPres A hA).exists.choose_spec.choose

/-- The presentation of a tower by its dense tower. -/
noncomputable def denseP (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    TPres n A.tower A.label (canonPt B) (A.denseZ hA) (A.denseZ_ok hA) :=
  (existsUnique_tPres A hA).exists.choose_spec.choose_spec.some

/-- A dense tower presenting `A` over the canonical graph is the dense tower of `A`. -/
lemma eq_denseZ {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    {Z : ZBundle (canonGraph B) ((catLevel C).iter n)} {hZ : Z.OK}
    (P : TPres n A.tower A.label (canonPt B) Z hZ) : Z = A.denseZ hA :=
  TPres.eq n _ _ _ Z _ hZ (A.denseZ_ok hA) P (A.denseP hA)

end LSTower

/-! ### The main theorems without a presentation hypothesis -/

namespace LSTower

open scoped IterDec

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]
  {n : ℕ} {B : PartOrd.{0}} [Finite B] {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)

/-- **The order isomorphism of CN6**, for every fibrewise-open tower over a finite poset:
outgoing labelled coarsenings of `A` up to factorisation equivalence are diagram's tower
coarsenings of the dense tower of `A`. -/
noncomputable def Out.orderIsoDense :
    Antisymmetrization (Out A) (· ≤ ·) ≃o TC n (A.denseZ hA) (A.denseZ_ok hA) :=
  Out.orderIsoTC (A.denseP hA)

/-- **FCT's normal form is diagram's normaliser** (CN6), for every fibrewise-open tower over a
finite poset. -/
theorem Out.isTop_iff_dense (R : Out A) :
    IsTop R ↔ Out.orderIsoDense hA (toAntisymmetrization (· ≤ ·) R) =
      TC.N n (A.denseZ hA) (A.denseZ_ok hA) :=
  Out.isTop_iff_toTCn_eq_N (A.denseP hA) R

include hA in
/-- The target of an outgoing coarsening of a fibrewise-open tower is fibrewise open. -/
lemma Out.isFibOpen_tgt (R : Out A) : R.tgt.tower.IsFibOpen := by
  obtain ⟨P⟩ := Out.nonempty_tPres_toTCn (A.denseP hA) R
  exact TPres.isFibOpen n _ _ _ _ _ P

/-- **The dense tower of FCT's normal form is diagram's normal form of the dense tower.** -/
theorem Out.denseZ_tgt_of_isTop {R : Out A} (hR : IsTop R) :
    R.tgt.denseZ (Out.isFibOpen_tgt hA R) = NF n (A.denseZ hA) (A.denseZ_ok hA) := by
  obtain ⟨P⟩ := Out.isTop_presents_NF (A.denseP hA) hR
  exact (eq_denseZ _ P).symm

end LSTower

end FCT.Truss
