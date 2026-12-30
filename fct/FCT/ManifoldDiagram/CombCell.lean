module

public import FCT.ManifoldDiagram.PosetDual
public import FCT.ManifoldDiagram.CubeProduct

/-!
# Combinatorial cell diagrams (MD arXiv:2208.13758, Defn. 2.4.9, 2.4.10, Obs. 2.4.12)

MD defines combinatorial cell diagrams by dualising combinatorial conicality: a normalized closed
stratified truss is a combinatorial cell diagram if, at every cell `x`, the normal form of the
stratified truss closure `(T^{≥x}, f^{≥x})` is a closed truss point times a closed facet,
`NF(T^{≥x}, f^{≥x}) = C𝕋ᵏ × (D_x, d_x)` (MD Defn. 2.4.9, 2.4.10).  MD bases this on
`NF((T, g)†) = NF(T, g)†`, which is false for the coarsening normal form
(`LSTower.not_nf_dual_rsrConst`); the dual of a coarsening is a degeneracy, so on the cell side
"normalized" and `NF` are read with **degeneracies**: `IsDNormal` and the degeneracy normal form
`dnf` (`FCT.ManifoldDiagram.DegeneracyNormal`).  With this reading MD Obs. 2.4.12 holds.

* `LSTower.cunitL B n K`: **the closed truss point** `C𝕋ⁿ` over `B` labelled by `K` (MD
  Term. 2.4.8), every cell singular at every level (`dimSig_cunitL`).  `LSTower.cshift k U`:
  **the closed shift** `C𝕋ᵏ × U`, singular at the bottom `k` levels (`dimSig_cshift_lt`) and with
  the signature of `U` above (`dimSig_cshift_add`).  Both are built as duals of the open cube
  truss and of the shift over `Bᵒᵈ`.
* `LSTower.IsPointFacet`, **`LSTower.IsCubeFacet N`**: `N` is degeneracy-isomorphic to a closed
  truss point on a point facet, or to `C𝕋ᵏ × D` with `D` a closed facet (`IsClosedFacet`, MD
  Term. 2.4.7).  **`isCubeFacet_iff_isCubeCone_dualP`**: `N` is a cube facet iff its dual is a cube
  cone (`IsCubeCone`).
* `LSTower.IsCombFacetalAt A x` (MD Defn. 2.4.9): the degeneracy normal form of the stratified truss
  closure `stratClosure A x` is a cube facet.  **`LSTower.IsCombCellDiag`** (MD Defn. 2.4.10):
  stratified, fibrewise closed, degeneracy-normal and combinatorially facetal at every cell.
* **`LSTower.isCombFacetalAt_iff`**: `A` is combinatorially facetal at `x` iff `A†` is
  combinatorially conical at `x`.  **`LSTower.isCombCellDiag_iff_isCombMDiag_dualP`** (MD
  Obs. 2.4.12): `A` is a combinatorial cell diagram iff `A†` is a combinatorial manifold diagram.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OrderDual

universe u u₁ u₂ u₃

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-! ### Isomorphisms, relabelling and cube cones -/

/-- Coarsenings in both directions are inverse isomorphisms. -/
lemma Coarsening.isIso_of_back {C : Type*} [Category C] {X Y : LSTower B n C}
    (c : Coarsening X Y) (d : Coarsening Y X) : c.IsIso :=
  Coarsening.isIso_of_comp_eq_id (d := d) (Coarsening.eq_id _)

/-- **Cube cones are invariant under isomorphism**, in both directions. -/
theorem isCubeCone_iff_of_isIso {C : Type*} [Category C] {N N' : LSTower B n C}
    {c : Coarsening N N'} (hc : c.IsIso) : N.IsCubeCone ↔ N'.IsCubeCone := by
  obtain ⟨d, hd⟩ := hc.exists_inv
  exact ⟨fun h => h.of_isIso hd, fun h => h.of_isIso hc⟩

/-- Cube cones stay cube cones after an injective relabelling. -/
theorem IsCubeCone.relabel {N : LSTower B n Q} (h : N.IsCubeCone) {π : Q →o P}
    (hπ : Function.Injective π) : (N.relabel π).IsCubeCone := by
  rcases h with ⟨K, hK, c, hc⟩ | ⟨m, k, rfl, U, hU, c, hc⟩
  · exact .inl ⟨K ⋙ π.monotone.functor, hK.relabel hπ, c.relabel π, hc.relabel π⟩
  · exact .inr ⟨m, k, rfl, U.relabel π, hU.relabel hπ, c.relabel π, hc.relabel π⟩

/-- **Cube cones are invariant under relabelling along order isomorphisms.** -/
theorem isCubeCone_relabel_iff (W : LSTower B n Q) (e : Q ≃o P) :
    (W.relabel e.toHom').IsCubeCone ↔ W.IsCubeCone := by
  refine ⟨fun h => ?_, fun h => h.relabel e.injective⟩
  have := h.relabel (π := e.symm.toHom') e.symm.injective
  rwa [relabel_relabel_symm] at this

/-- Being a cube cone can be read in any terminal coarsening. -/
theorem isCubeCone_tgt_iff_of_isTop {C : Type*} [Category C] {Z : LSTower B n C} {R : Out Z}
    (hR : IsTop R) : R.tgt.IsCubeCone ↔ Z.nf.tgt.IsCubeCone := by
  obtain ⟨h, ⟨-, hh⟩, -⟩ := existsUnique_iso_of_isTop hR (isTop_nf Z)
  exact isCubeCone_iff_of_isIso hh

/-- **A tower and any coarsening of it have normal forms that are cube cones together**: the
normal form of the target is a normal form of the source. -/
theorem isCubeCone_nf_iff_of_coarsening {C : Type*} [Category C] {Z Z' : LSTower B n C}
    (c : Coarsening Z Z') : Z.nf.tgt.IsCubeCone ↔ Z'.nf.tgt.IsCubeCone := by
  have hR : IsTop (⟨Z'.nf.tgt, c.comp Z'.nf.map⟩ : Out Z) :=
    (isTop_iff_isNormal_tgt (⟨Z'.nf.tgt, c.comp Z'.nf.map⟩ : Out Z)).2
      (isNormal_tgt_of_isTop (R := Z'.nf) (isTop_nf Z'))
  exact (isCubeCone_tgt_iff_of_isTop hR).symm

private lemma isCompRefining_of_inj (Z : LSTower B n Q) {π : Q →o P} (hπ : Function.Injective π) :
    Z.IsCompRefining π :=
  fun _ _ h => (hπ (SameComp.label_eq (g := (Z.relabel π).label.obj) h)).symm

/-- **Normal forms of towers relabelled along an order isomorphism are cube cones together.** -/
theorem isCubeCone_nf_relabel_iff (Z : LSTower B n Q) (e : Q ≃o P) :
    (Z.relabel e.toHom').nf.tgt.IsCubeCone ↔ Z.nf.tgt.IsCubeCone := by
  have hR := isTop_relabel (isCompRefining_of_inj Z (π := e.toHom') e.injective)
    (isTop_nf Z)
  rw [← isCubeCone_tgt_iff_of_isTop hR]
  exact isCubeCone_relabel_iff _ e

/-- A coarsening of poset-labelled towers, on component splittings: the target labels are read
back along the identification of strata. -/
def Coarsening.ccsMap {A D : LSTower B n Q} (c : Coarsening A D) :
    Coarsening A.ccs (D.ccs.relabel c.compIso.symm.toHom') where
  toFun := c.toFun
  isCoarsening := c.isCoarsening
  label := StratCoarsening.functor_ext fun s => by
    exact c.compIso.symm_apply_eq.2 (c.compIso_mk s).symm

/-- **A poset-labelled tower and any coarsening of it have component splittings whose normal
forms are cube cones together.** -/
theorem isCubeCone_nf_ccs_iff {A D : LSTower B n Q} (c : Coarsening A D) :
    A.ccs.nf.tgt.IsCubeCone ↔ D.ccs.nf.tgt.IsCubeCone :=
  (isCubeCone_nf_iff_of_coarsening c.ccsMap).trans (isCubeCone_nf_relabel_iff _ _)

/-- Stratified open cones are carried along isomorphisms. -/
theorem IsStratOpenCone.map {C : Type*} [Category C] {U V : LSTower B n C} {c : Coarsening U V}
    (hc : c.IsIso) (h : U.IsStratOpenCone) : V.IsStratOpenCone := by
  obtain ⟨hO, t, ht, hs, ho⟩ := h
  exact ⟨c.isCoarsening.isFibOpen hO, c.toFun t, c.isTop_map ht,
    fun i => (congrFun (hc.dimSig_eq t) i).trans (hs i), ho.map c⟩

/-- **Stratified open cones are the duals of closed facets** (poset labels). -/
theorem isStratOpenCone_dualP_iff (U : LSTower B n P) :
    U.dualP.IsStratOpenCone ↔ U.IsClosedFacet := by
  have hown : ∀ t : U.top, U.dualP.IsOwnStratum (U.toDualP t) ↔ U.IsOwnStratum t := fun t =>
    ⟨fun h y hy => congrArg ofDual (h (U.toDualP y) (congrArg toDual hy)),
      fun h y hy => congrArg toDual (h (ofDual y) (congrArg ofDual hy))⟩
  have h01 : ∀ i : Fin 2, 1 - i = 0 ↔ i = 1 := fun i => by
    rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide
  refine and_congr (STower.isFibOpen_dual_iff U.tower) ⟨?_, ?_⟩
  · rintro ⟨t, ht, hs, ho⟩
    refine ⟨ofDual t, fun y => ht (U.toDualP y), fun i => ?_, (hown (ofDual t)).1 ho⟩
    have e1 : U.dualP.tower.dimSig t i = 1 - U.tower.dimSig (ofDual t) i :=
      congrFun (STower.dimSig_dual U.tower t) i
    exact (h01 _).1 (e1.symm.trans (hs i))
  · rintro ⟨t, ht, hs, ho⟩
    refine ⟨U.toDualP t, fun y => ht (ofDual y), fun i => ?_, (hown t).2 ho⟩
    have e1 : U.dualP.tower.dimSig (U.toDualP t) i = 1 - U.tower.dimSig t i :=
      congrFun (STower.dimSig_dual U.tower (toDual t)) i
    exact e1.trans ((h01 _).2 (hs i))

/-- The `k`-fold shift of a coarsening has the same top map. -/
lemma Coarsening.shift_toFun {m : ℕ} {U V : LSTower B (m + 1) P} (c : Coarsening U V) (k : ℕ)
    (e : U.top) : (c.shift k).toFun e = c.toFun e := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-! ### Closed truss points and closed shifts -/

/-- **The closed truss point** `C𝕋ⁿ` over `B`, labelled by `K` (MD Term. 2.4.8): the dual of the
open cube truss over `Bᵒᵈ` (`(C𝕋ⁿ)† = O𝕋ⁿ`), read over `B`. -/
def cunitL (B : PartOrd.{u}) (n : ℕ) (K : B ⥤ P) : LSTower B n P :=
  (unitL (PartOrd.of Bᵒᵈ) n (dualLabel K)).undualP

/-- **Every cell of the closed truss point is singular at every level.** -/
theorem dimSig_cunitL (K : B ⥤ P) (e : (cunitL B n K).top) :
    (cunitL B n K).tower.dimSig e = fun _ => 0 := by
  funext i
  have h := congrFun (STower.dimSig_undual (STower.unit (PartOrd.of Bᵒᵈ) n) e) i
  rw [STower.dimSig_unit] at h
  exact h

/-- **The closed shift** `C𝕋ᵏ × U` (MD Term. 2.4.8 with the product of MD Defn. 2.2.7): the dual of
the `k`-fold shift of the dual of `U`, read over `B`; `k` closed point bundles underneath. -/
def cshift {m : ℕ} (k : ℕ) (U : LSTower B (m + 1) P) : LSTower B (m + k + 1) P :=
  (U.dualP.shift k).undualP

/-- The bottom `k` entries of a signature in the closed shift are singular. -/
theorem dimSig_cshift_lt {m : ℕ} (k : ℕ) (U : LSTower B (m + 1) P) (e : (U.cshift k).top)
    (i : Fin (m + k + 1)) (hi : (i : ℕ) < k) : (U.cshift k).tower.dimSig e i = 0 := by
  have h := congrFun (STower.dimSig_undual (U.dualP.tower.shift k) e) i
  rw [STower.dimSig_shift_lt _ k _ i hi] at h
  exact h

private lemma one_sub_one_sub' (i : Fin 2) : 1 - (1 - i) = i := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> rfl

/-- Above the bottom `k` entries, the closed shift has the signature of `U`. -/
theorem dimSig_cshift_add {m : ℕ} (k : ℕ) (U : LSTower B (m + 1) P) (e : (U.cshift k).top)
    (i : Fin (m + 1)) :
    (U.cshift k).tower.dimSig e ⟨k + i, by omega⟩ = U.tower.dimSig (ofDual (ofDual e)) i := by
  have h := congrFun (STower.dimSig_undual (U.dualP.tower.shift k) e) ⟨k + i, by omega⟩
  have h' := STower.dimSig_shift_add U.dualP.tower k (ofDual e) i
  have h'' : U.dualP.tower.dimSig (ofDual e) i = 1 - U.tower.dimSig (ofDual (ofDual e)) i :=
    congrFun (STower.dimSig_dual U.tower (ofDual e)) i
  rw [h', h'', one_sub_one_sub'] at h
  exact h

/-! ### Cube facets -/

/-- **A point facet** on the base: a labelling of the base with a bottom element that is its own
stratum. -/
def IsPointFacet (K : B ⥤ P) : Prop :=
  ∃ b, IsBot b ∧ ∀ b', K.obj b' = K.obj b → b' = b

/-- **`N` is a closed truss point times a closed facet** (MD Defn. 2.4.9, the right-hand side of
`NF(T^{≥x}) = C𝕋ᵏ × (D_x, d_x)`): `N` is degeneracy-isomorphic to the closed truss point on a
point facet (`k = n`), or to the closed `k`-fold shift of a closed facet of height `m + 1` with
`m + k + 1 = n`. -/
def IsCubeFacet (N : LSTower B n P) : Prop :=
  (∃ K : B ⥤ P, IsPointFacet K ∧ ∃ d : Degeneracy N (cunitL B n K), d.IsIso) ∨
    ∃ (m k : ℕ) (h : m + k + 1 = n) (U : LSTower B (m + 1) P),
      U.IsClosedFacet ∧ ∃ d : Degeneracy N (h ▸ U.cshift k), d.IsIso

lemma isPointCone_dualLabel_iff_isPointFacet (K : B ⥤ P) :
    IsPointCone (dualLabel K) ↔ IsPointFacet K := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨ofDual b, fun y => hb (toDual y),
      fun y hy => congrArg ofDual (h (toDual y) (congrArg toDual hy))⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨toDual b, fun y => hb (ofDual y),
      fun y hy => congrArg toDual (h (ofDual y) (congrArg ofDual hy))⟩

/-- **A tower is a cube facet iff its dual is a cube cone** (MD Term. 2.4.7, 2.4.8: closed facets
and closed truss points are dual to open cones and open cubes). -/
theorem isCubeFacet_iff_isCubeCone_dualP (N : LSTower B n P) :
    N.IsCubeFacet ↔ N.dualP.IsCubeCone := by
  constructor
  · rintro (⟨K, hK, d, d', -, -⟩ | ⟨m, k, rfl, U, hU, d, d', -, -⟩)
    · refine .inl ⟨dualLabel K, (isPointCone_dualLabel_iff_isPointFacet K).2 hK,
        d.dualP.comp (ofUndualDualP _), Coarsening.isIso_of_back _ d'.toCrsDualP⟩
    · refine .inr ⟨m, k, rfl, U.dualP, (isStratOpenCone_dualP_iff U).2 hU,
        d.dualP.comp (ofUndualDualP _), Coarsening.isIso_of_back _ d'.toCrsDualP⟩
  · rintro (⟨K', hK', c, c', -, -⟩ | ⟨m, k, rfl, U', hU', c, c', -, -⟩)
    · refine .inl ⟨undualLabel K', ?_, ?_⟩
      · refine (isPointCone_dualLabel_iff_isPointFacet (B := B) (undualLabel K')).1 ?_
        rw [dualLabel_undualLabel]
        exact hK'
      · show ∃ d : Degeneracy N (unitL (PartOrd.of Bᵒᵈ) n
          (dualLabel (X := B) (undualLabel K'))).undualP, d.IsIso
        rw [dualLabel_undualLabel]
        exact ⟨c.undualDegP, Degeneracy.isIso_of_degeneracy _ c'.unToDegP⟩
    · refine .inr ⟨m, k, rfl, U'.undualP, ?_, ?_⟩
      · rw [← isStratOpenCone_dualP_iff]
        exact hU'.map (toUndualDualP_isIso U')
      · refine ⟨(c.comp ((toUndualDualP U').shift k)).undualDegP,
          Degeneracy.isIso_of_degeneracy _ ?_⟩
        exact (((ofUndualDualP U').shift k).comp c').unToDegP

/-! ### Combinatorial facetality and cell diagrams -/

/-- **`A` is combinatorially facetal at `x`** (MD Defn. 2.4.9): the degeneracy normal form of the
stratified truss closure of `x` is a closed truss point times a closed facet. -/
def IsCombFacetalAt (A : LSTower B n P) (x : A.top) : Prop :=
  (A.stratClosure x).dnf.tgt.IsCubeFacet

/-- **A combinatorial cell diagram** (MD Defn. 2.4.10): a normalized closed stratified tower that
is combinatorially facetal at every cell.  Normalized is read with degeneracies (`IsDNormal`),
the dual of MD's coarsening normality. -/
def IsCombCellDiag (A : LSTower B n P) : Prop :=
  A.IsStrat ∧ A.tower.IsFibClosed ∧ A.IsDNormal ∧ ∀ x, A.IsCombFacetalAt x

/-- Combinatorial conicality read in the local brace over any name of the base point. -/
lemma isCombConicalAt_iff_over (A : LSTower B n P) (x : A.top) (b : B)
    (hb : A.tower.proj x = b) :
    A.IsCombConicalAt x ↔ (A.localBraceOver x b hb).ccs.nf.tgt.IsCubeCone := by
  subst hb; rfl

/-- **The facet criterion on a tower over a dual base**: the degeneracy normal form of the
component splitting of `L` read over `B` is a cube facet iff the normal form of the component
splitting of `L` is a cube cone. -/
theorem isCubeFacet_dnf_undualP_ccs_iff (L : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ) :
    L.undualP.ccs.dnf.tgt.IsCubeFacet ↔ L.ccs.nf.tgt.IsCubeCone := by
  set Y := L.undualP.ccs
  rw [isCubeFacet_iff_isCubeCone_dualP, isCubeCone_tgt_iff_of_isTop (isTop_dualP_dnf Y),
    ccs_dualP, isCubeCone_nf_relabel_iff]
  exact isCubeCone_nf_ccs_iff (ofUndualDualP L)

/-- **Combinatorial facetality is combinatorial conicality of the dual**: `A` is combinatorially
facetal at `x` iff `A†` is combinatorially conical at `x`. -/
theorem isCombFacetalAt_iff (A : LSTower B n P) (x : A.top) :
    A.IsCombFacetalAt x ↔ A.dualP.IsCombConicalAt (A.toDualP x) := by
  rw [isCombConicalAt_iff_over _ _ _ (A.tower.proj_dual x)]
  exact isCubeFacet_dnf_undualP_ccs_iff (A.dualBrace x)

/-- **Duality of combinatorial manifold and cell diagrams** (MD Obs. 2.4.12): a stratified tower is
a combinatorial cell diagram iff its dual is a combinatorial manifold diagram.  Here the cell side
is normalized with degeneracies (`IsDNormal`, `dnf`); with MD's literal coarsening normal form the
statement fails, since `NF((T, g)†) ≠ NF(T, g)†` (`not_nf_dual_rsrConst`). -/
theorem isCombCellDiag_iff_isCombMDiag_dualP (A : LSTower B n P) :
    A.IsCombCellDiag ↔ A.dualP.IsCombMDiag := by
  refine and_congr (A.isStrat_dualP_iff).symm (and_congr (A.isFibOpen_dualP_iff).symm
    (and_congr (A.isDNormal_iff_isNormal_dualP) ?_))
  exact ⟨fun h y => (A.isCombFacetalAt_iff (ofDual y)).1 (h _),
    fun h x => (A.isCombFacetalAt_iff x).2 (h _)⟩

end LSTower

end FCT.Truss
