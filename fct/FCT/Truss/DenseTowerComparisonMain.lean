module

public import FCT.Truss.DenseTowerComparisonSurj

/-!
# FCT's tower normal form is diagram's normaliser (B4, CN6; `wt/briefs/N-fct-tower.md`)

The main theorem of the B4 lane.  Let `A` be a labelled tower of height `n + 1` over a poset
`B`, labelled in a category `C`, and presented (`TPres`) by a dense tower `Z` of diagram's
normaliser over the label level `catLevel C`.

* Outgoing coarsenings of `A` correspond to diagram's tower coarsenings of `Z` (`Corr`), and the
  correspondence is an **order isomorphism** `Antisymmetrization (Out A) ≃o TC n Z hZ`
  (`Out.orderIsoTC`): `Corr.exists` and `Corr.unique` make it a function, `Corr.le_iff` an order
  embedding and `Corr.surj` surjective.
* **`Out.isTop_iff_toTCn_eq_N`**: an outgoing coarsening is terminal (FCT's normal form, Wei
  Construction 2.48, `LSTower.exists_isTop'`) iff its tower coarsening is diagram's normaliser
  `TC.N n Z hZ` (`normalizeZ`).
* **`Out.isTop_presents_NF`**, **`Out.eq_NF_of_isTop`**: the target of every terminal
  coarsening is presented by diagram's strict normal form `NF n Z hZ`, and `NF n Z hZ` is the
  only dense tower presenting it along `pt` (`TPres.eq`).  FCT's normal form is unique up to
  unique compatible isomorphism (`LSTower.existsUnique_iso_of_isTop`), and every representative is
  presented by diagram's strict normal form.

The presentation is not an extra hypothesis: every fibrewise-open tower over a finite poset has a
unique presenting dense tower over the canonical graph (`FCT.Truss.DenseTowerComparisonCanon`,
`LSTower.denseZ`), where these theorems are restated without `P`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

open scoped IterDec

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]
  {n : ℕ} {B : PartOrd.{0}} {A : LSTower B (n + 1) C} {G : Graph} {pt : Fin G.n ≃ B}
  {Z : ZBundle G ((catLevel C).iter n)} {hZ : Z.OK} (P : TPres n A.tower A.label pt Z hZ)

namespace LSTower

/-- **The tower coarsening of an outgoing coarsening**: the corresponding one. -/
noncomputable def Out.toTCn (R : Out A) : TC n Z hZ := (Corr.exists n A pt Z hZ P R).choose

lemma Out.corr_toTCn (R : Out A) : Corr n A pt Z hZ P R (Out.toTCn P R) :=
  (Corr.exists n A pt Z hZ P R).choose_spec.1

lemma Out.eq_toTCn {R : Out A} {r : TC n Z hZ} (h : Corr n A pt Z hZ P R r) :
    r = Out.toTCn P R :=
  Corr.unique h (Out.corr_toTCn P R)

lemma Out.toTCn_le_iff (R R' : Out A) : Out.toTCn P R ≤ Out.toTCn P R' ↔ R ≤ R' :=
  (Corr.le_iff (Out.corr_toTCn P R) (Out.corr_toTCn P R')).symm

lemma Out.exists_toTCn_eq (r : TC n Z hZ) : ∃ R : Out A, Out.toTCn P R = r := by
  obtain ⟨R, h⟩ := Corr.surj n A pt Z hZ P r
  exact ⟨R, (Out.eq_toTCn P h).symm⟩

/-- The target of an outgoing coarsening is presented by the target of its tower coarsening. -/
lemma Out.nonempty_tPres_toTCn (R : Out A) :
    Nonempty (TPres n R.tgt.tower R.tgt.label pt (TC.target (Out.toTCn P R))
      (TC.target_ok' (catLevel_lawful C) hZ _)) := by
  obtain ⟨r, h, hP⟩ := Corr.exists n A pt Z hZ P R
  obtain rfl := Out.eq_toTCn P h
  exact hP

/-- **The order isomorphism at every height**: outgoing labelled coarsenings of `A` up to
factorisation equivalence are diagram's tower coarsenings of `Z`. -/
noncomputable def Out.orderIsoTC : Antisymmetrization (Out A) (· ≤ ·) ≃o TC n Z hZ where
  toFun := Quotient.lift (Out.toTCn P) fun R R' h =>
    le_antisymm ((Out.toTCn_le_iff P R R').2 h.1) ((Out.toTCn_le_iff P R' R).2 h.2)
  invFun r := toAntisymmetrization (· ≤ ·) (Out.exists_toTCn_eq P r).choose
  left_inv := by
    refine Quotient.ind fun R => ?_
    have h := (Out.exists_toTCn_eq P (Out.toTCn P R)).choose_spec
    refine Quotient.sound ⟨?_, ?_⟩
    · exact (Out.toTCn_le_iff P _ _).1 h.le
    · exact (Out.toTCn_le_iff P _ _).1 h.ge
  right_inv r := (Out.exists_toTCn_eq P r).choose_spec
  map_rel_iff' := by
    intro R R'
    induction R using Quotient.ind
    induction R' using Quotient.ind
    exact (Out.toTCn_le_iff P _ _).trans toAntisymmetrization_le_toAntisymmetrization_iff.symm

lemma Out.orderIsoTC_mk (R : Out A) :
    Out.orderIsoTC P (toAntisymmetrization (· ≤ ·) R) = Out.toTCn P R := rfl

/-- **FCT's normal form is diagram's normaliser** (CN6): an outgoing labelled coarsening of `A`
is terminal iff its tower coarsening is `TC.N n Z hZ`. -/
theorem Out.isTop_iff_toTCn_eq_N (R : Out A) : IsTop R ↔ Out.toTCn P R = TC.N n Z hZ := by
  rw [← TC.isTop_iff_eq_N (catLevel_lawful C) (Out.toTCn P R)]
  constructor
  · intro h r
    obtain ⟨R', rfl⟩ := Out.exists_toTCn_eq P r
    exact (Out.toTCn_le_iff P R' R).2 (h R')
  · intro h R'
    exact (Out.toTCn_le_iff P R' R).1 (h _)

/-- **Terminal coarsenings are those corresponding to the normaliser**, unconditionally. -/
theorem Out.isTop_iff_corr_N (R : Out A) : IsTop R ↔ Corr n A pt Z hZ P R (TC.N n Z hZ) :=
  Corr.isTop_iff (Corr.surj n A pt Z hZ P _)

/-- **The target of a terminal coarsening is presented by diagram's strict normal form.** -/
theorem Out.isTop_presents_NF (P : TPres n A.tower A.label pt Z hZ) {R : Out A} (hR : IsTop R) :
    Nonempty (TPres n R.tgt.tower R.tgt.label pt (NF n Z hZ)
      (TC.target_ok' (catLevel_lawful C) hZ _)) := by
  have h := Out.nonempty_tPres_toTCn P R
  rwa [(Out.isTop_iff_toTCn_eq_N P R).1 hR] at h

/-- **Diagram's strict normal form is the only dense tower presenting FCT's normal form.** -/
theorem Out.eq_NF_of_isTop (P : TPres n A.tower A.label pt Z hZ) {R : Out A} (hR : IsTop R) (Z' : ZBundle G ((catLevel C).iter n))
    (hZ' : Z'.OK) (P' : TPres n R.tgt.tower R.tgt.label pt Z' hZ') : Z' = NF n Z hZ := by
  obtain ⟨Q⟩ := Out.isTop_presents_NF P hR
  exact TPres.eq n _ _ pt Z' _ hZ' _ P' Q

/-- **FCT's normal form exists and is presented by diagram's strict normal form.** -/
theorem exists_isTop_presents_NF (P : TPres n A.tower A.label pt Z hZ) :
    ∃ R : Out A, IsTop R ∧ Nonempty (TPres n R.tgt.tower R.tgt.label pt (NF n Z hZ)
      (TC.target_ok' (catLevel_lawful C) hZ _)) := by
  obtain ⟨R, hR⟩ := exists_isTop' A
  exact ⟨R, hR, Out.isTop_presents_NF P hR⟩

end LSTower

end FCT.Truss
