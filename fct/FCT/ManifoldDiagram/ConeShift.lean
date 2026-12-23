module

public import FCT.ManifoldDiagram.CellCoarsening

/-!
# The model `𝕀ᵏ × cone` for a `k`-fold shift of a stratified open cone

MD arXiv:2208.13758, Thm. 2.3.3, "combinatorially conical ⇒ framed conical", at cells of positive
dimension: the normal form of the local brace at a combinatorially conical cell is a `k`-fold
shift `O𝕋ᵏ × U` of a stratified open cone `U` (`LSTower.isCubeCone_iff`).  This file realizes
that model and transfers framed conicality from it.

* `Tower.unitsCons t k`: `k` unit bundles underneath a truss tower (the cons form of
  `STower.shift`, **`STower.toTower_shift`**); `Tower.Iso.unitsCons`.
* `Tower.Iso.proj_toSnoc`, **`Tower.Iso.dimSig_toSnoc`**: isomorphisms of towers keep projections
  and dimension signatures.
* `NMesh.coneMesh U β`: the classifying mesh of the tower of a stratified open cone `U` (rebased
  along `β` to the point), labelled by the labels of `U` (`coneStrat`).  Its apex cell is a single
  point (`NMesh.eq_of_fpos_eq_of_dimSig`) alone in its stratum, so it is framed conical there
  (`framedConicalAt_of_pointCell`), and so is `𝕀ᵏ × coneMesh` along `𝕀ᵏ × apex`
  (`framedConicalAt_cubeIter_of_pointCell`).  **`NMesh.exists_apex_coneMesh`** names the apex,
  and **`NMesh.exists_starRegion_coneMesh`** gives the star-shaped open star of the apex in flat
  coordinates (radiality at the apex, from `exists_starRegion_of_linModel`).
* **`NMesh.exists_framedHomeo_of_hom_cone`**: an endpoint-preserving coarsening `d` of the entrance
  path truss of an open mesh `N` onto the `k`-fold shift of the rebased tower of a stratified open
  cone `U` gives a framed homeomorphism of the supports of `N` onto those of `𝕀ᵏ × coneMesh U`,
  along which the labels of `U` read through `d` are the model stratification.
* **`NMesh.framedConicalAt_of_hom_cone`**: let `d` be an endpoint-preserving coarsening of the
  entrance path truss of an open mesh `N` onto the `k`-fold shift of the rebased tower of a
  stratified open cone `U`, and let the strata of `g` be read off the labels of `U` through `d`.
  Then `g` is framed conical at every point whose cell goes to the apex.  The proof compares `N`
  with `𝕀ᵏ × coneMesh U` through `exists_framedHomeo_of_homs`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace FCT.Truss

universe u

namespace Bundle

/-- Unit bundles over isomorphic bases are isomorphic. -/
def unitIsoOver {B B' : PartOrd.{u}} (α : B ≃o B') :
    (Bundle.unit B).IsoOver (Bundle.unit B') α where
  toOrderIso := α
  proj_apply _ := rfl
  frame_iff _ _ := ⟨fun _ => unitFibre_fLE _ _ _ _, fun _ => unitFibre_fLE _ _ _ _⟩
  dim_eq _ := rfl

end Bundle

namespace Tower

variable {n : ℕ} {B B' : PartOrd.{u}}

/-- **`k` unit bundles underneath** a truss tower (the cons form of `STower.shift`). -/
def unitsCons (t : Tower (n + 1) B) : (k : ℕ) → Tower (n + k + 1) B
  | 0 => t
  | k + 1 => ⟨B, Bundle.unit B, unitsCons t k⟩

lemma top_unitsCons (t : Tower (n + 1) B) : (k : ℕ) → (t.unitsCons k).top = t.top
  | 0 => rfl
  | k + 1 => top_unitsCons t k

/-- Isomorphisms of towers extend to unit bundles underneath. -/
def Iso.unitsCons {t : Tower (n + 1) B} {t' : Tower (n + 1) B'} {α : B ≃o B'}
    (I : Tower.Iso t t' α) : (k : ℕ) → Tower.Iso (t.unitsCons k) (t'.unitsCons k) α
  | 0 => I
  | k + 1 => ⟨Bundle.unitIsoOver α, Iso.unitsCons I k⟩

lemma Iso.topIso_unitsCons {t : Tower (n + 1) B} {t' : Tower (n + 1) B'} {α : B ≃o B'}
    (I : Tower.Iso t t' α) : (k : ℕ) → ∀ e, _root_.cast (congrArg (fun X : PartOrd.{u} => (X : Type u))
      (top_unitsCons t' k)) ((I.unitsCons k).topIso e) =
        I.topIso (_root_.cast (congrArg (fun X : PartOrd.{u} => (X : Type u)) (top_unitsCons t k)) e)
  | 0, _ => rfl
  | k + 1, e => Iso.topIso_unitsCons I k e

lemma isOpen_of_unitsCons {B : PartOrd.{0}} {t : Tower (n + 1) B} :
    (k : ℕ) → (t.unitsCons k).IsOpen → t.IsOpen
  | 0, h => h
  | k + 1, h => isOpen_of_unitsCons k h.2

/-- **Isomorphisms of towers keep projections.** -/
theorem Iso.proj_toSnoc : {n : ℕ} → {B B' : PartOrd.{u}} → {t : Tower n B} → {t' : Tower n B'} →
    {α : B ≃o B'} → (I : Tower.Iso t t' α) → ∀ e, t'.toSnoc.proj (I.topIso e) = α (t.toSnoc.proj e)
  | 0, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, _, ⟨_, p, t⟩, ⟨_, p', t'⟩, α, ⟨c, J⟩ => fun (e : t.top) => by
    change (STower.cons p' t'.toSnoc).proj (J.topIso e) = α ((STower.cons p t.toSnoc).proj e)
    rw [STower.proj_cons, STower.proj_cons, OrderHom.comp_coe, OrderHom.comp_coe,
      Function.comp_apply, Function.comp_apply, Iso.proj_toSnoc J e, c.proj_apply]

/-- **Isomorphisms of towers keep dimension signatures.** -/
theorem Iso.dimSig_toSnoc : {n : ℕ} → {B B' : PartOrd.{u}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → (I : Tower.Iso t t' α) →
    ∀ e, t'.toSnoc.dimSig (I.topIso e) = t.toSnoc.dimSig e
  | 0, _, _, _, _, _, _ => fun _ => funext fun i => i.elim0
  | _ + 1, _, _, ⟨_, p, t⟩, ⟨_, p', t'⟩, _, ⟨c, J⟩ => fun (e : t.top) => by
    change (STower.cons p' t'.toSnoc).dimSig (J.topIso e) = (STower.cons p t.toSnoc).dimSig e
    rw [STower.dimSig_cons, STower.dimSig_cons, Iso.dimSig_toSnoc J e, Iso.proj_toSnoc J e,
      c.dim_eq]

lemma top_reBase {B B' : PartOrd.{u}} (t : Tower (n + 1) B) (α : B' ≃o B) :
    (t.reBase α).top = t.top := by
  obtain ⟨E, p, t⟩ := t
  rfl

lemma heq_topIso_reBaseIso {B B' : PartOrd.{u}} (t : Tower (n + 1) B) (α : B' ≃o B)
    (e : (t.reBase α).top) : HEq ((reBaseIso t α).topIso e) e := by
  obtain ⟨E, p, t⟩ := t
  exact heq_of_eq (Iso.topIso_refl t e)

end Tower

namespace STower

variable {B : PartOrd.{u}} {n : ℕ} {F : PartOrd.{u}}

/-- **The shift is the unit tower underneath**, read top-down. -/
theorem toTower_shift (T : STower B (n + 1) F) : (k : ℕ) →
    (T.shift k).toTower = T.toTower.unitsCons k
  | 0 => rfl
  | k + 1 => by
    change (STower.cons (Bundle.unit B) (T.shift k)).toTower = _
    rw [toTower_cons, toTower_shift T k]
    rfl

/-- Dimension signatures along an equality of snoc towers with their tops. -/
lemma dimSig_eq_of_sigma {F₁ F₂ : PartOrd.{u}} {T₁ : STower B n F₁} {T₂ : STower B n F₂}
    (h : (⟨F₁, T₁⟩ : Σ F, STower B n F) = ⟨F₂, T₂⟩) {e₁ : F₁} {e₂ : F₂} (he : HEq e₁ e₂) :
    T₁.dimSig e₁ = T₂.dimSig e₂ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h'
  cases eq_of_heq he
  rfl

end STower

end FCT.Truss

/-! ### The cell of a point of `𝕀 × M` -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ}

/-- **`ETrs (𝕀 × M) ≅ ETrs M` sends the cell of a point to the cell of its projection.** -/
theorem etrsCubeConsIso_cellOf (M : NMesh n) (hM : M.HasEntrBundles)
    (hM' : (cubeCons M).HasEntrBundles) {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hZ' : ∀ (k : Fin (n + 1 + 1)) (v : Fin k → ℝ), (cubeCons M).Mem k ((), v) ↔ v ∈ cubeSupp Z k)
    (v : cubeSupp Z (Fin.last (n + 1))) :
    (etrsCubeConsIso M hM hM').topIso (cellOf (cubeCons M) hM' (((cubeCons M).zHomeo hZ').symm v)) =
      cellOf M hM ((M.zHomeo hZ).symm (cubeTail v)) := by
  set q := ((cubeCons M).zHomeo hZ').symm v with hq
  let p : (M.pull (g := cubeG) continuous_cubeProj cubeProj_strat).TopSp := q
  apply (topIso M hM).injective
  apply Subtype.ext
  rw [etrsCubeConsIso_topIso]
  unfold cellOf
  simp only [OrderIso.apply_symm_apply]
  have h1 := topStrat_pullTop M continuous_cubeProj cubeProj_strat p
  refine h1.symm.trans (congrArg M.topStrat ?_)
  rw [Homeomorph.eq_symm_apply]
  apply Subtype.ext
  have hv : v.1 = ((cubeCons M).topFlat q).1.2 := by
    rw [hq]
    conv_lhs => rw [← ((cubeCons M).zHomeo hZ').apply_symm_apply v]
    rfl
  change (M.topFlat (pullTop M continuous_cubeProj cubeProj_strat p)).1.2 = Fin.tail v.1
  rw [hv, topFlat_pullTop]
  change _ = Fin.tail ((consHomeo _ _ n ((M.pull (g := cubeG) continuous_cubeProj
      cubeProj_strat).topFlat p)).1.2)
  rw [consHomeo_val]
  exact (Fin.tail_cons (α := fun _ : Fin (n + 1) => ℝ) _ _).symm

lemma cubeStratIter_apply {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)} {I : Type*}
    (f : Z (Fin.last (n + 1)) → I) : (k : ℕ) → (w : cubeSuppIter k Z (Fin.last (n + k + 1))) →
    cubeStratIter k f w = f (cubeTailIter k w)
  | 0, _ => rfl
  | k + 1, w => cubeStratIter_apply f k (cubeTail w)

/-! ### The classifying mesh of a stratified open cone -/

section ConeMesh

variable {m : ℕ} {B : PartOrd.{0}} (β : PartOrd.of (FPos pointStrat.{0, 0}) ≃o B) {C : Type*}
  [CategoryTheory.Category C] (U : LSTower B (m + 1) C)

/-- The tower of a labelled snoc tower, rebased to the point. -/
abbrev coneTower : Truss.Tower (m + 1) (PartOrd.of (FPos pointStrat.{0, 0})) :=
  U.tower.toTower.reBase β

lemma top_coneTower : ((coneTower β U).top : Type) = U.top :=
  congrArg (fun X : PartOrd.{0} => (X : Type))
    ((Tower.top_reBase _ _).trans (STower.top_toTower U.tower))

/-- The labels on the top of the rebased tower. -/
def coneLab (e : (coneTower β U).top) : C := U.label.obj (cast (top_coneTower β U) e)

/-- **The classifying mesh of the tower of `U`.** -/
abbrev coneMesh : NMesh (m + 1) := CMshGenAux (coneTower β U) ptI ptR ptR_ptI ptPCell

/-- Its supports. -/
def coneSupp : ∀ k : Fin (m + 1 + 1), Set (Fin k → ℝ) := fun k => {v | (coneMesh β U).Mem k ((), v)}

lemma coneSupp_iff (k : Fin (m + 1 + 1)) (v : Fin k → ℝ) :
    (coneMesh β U).Mem k ((), v) ↔ v ∈ coneSupp β U k := Iff.rfl

lemma hasEntrBundles_coneMesh : (coneMesh β U).HasEntrBundles :=
  hasEntrBundles_CMshGenAux _ _ _ _ _

/-- `ETrs (coneMesh) ≅ coneTower`. -/
def coneIso : Tower.Iso (ETrsGen (coneMesh β U) (hasEntrBundles_coneMesh β U)) (coneTower β U)
    (OrderIso.refl _) :=
  (etrsCMshGenAuxIso (coneTower β U) ptI ptR ptR_ptI ptPCell).cast
    (DFunLike.ext _ _ fun _ => MeshFamily.fpos_pointStrat_subsingleton _ _)

/-- **The stratification of the supports of `coneMesh` by the labels of `U`.** -/
def coneStrat (v : coneSupp β U (Fin.last (m + 1))) : C :=
  coneLab β U ((coneIso β U).topIso (cellOf (coneMesh β U) (hasEntrBundles_coneMesh β U)
    (((coneMesh β U).zHomeo (coneSupp_iff β U)).symm v)))

theorem refines_coneMesh : (coneMesh β U).Refines (coneSupp β U) (coneStrat β U) where
  supp := coneSupp_iff β U
  le x y h := by
    have h' := ((coneMesh β U).refines_cellStrat (coneSupp_iff β U)).le h
    have e : cellOf (coneMesh β U) (hasEntrBundles_coneMesh β U)
        (((coneMesh β U).zHomeo (coneSupp_iff β U)).symm x) =
        cellOf (coneMesh β U) (hasEntrBundles_coneMesh β U)
          (((coneMesh β U).zHomeo (coneSupp_iff β U)).symm y) :=
      congrArg (topIso _ _).symm (Subtype.ext h')
    show coneStrat β U x = coneStrat β U y
    unfold coneStrat
    rw [e]

variable {β U}

/-- **The apex of `coneMesh U`.**  Let `U` have a top cell `u`, singular at every level and alone in
its stratum.  Then `coneMesh U` has a point `z₀` with the label of `u`, the only point with that
label, and alone in its cell. -/
theorem exists_apex_coneMesh (u : U.top) (hu0 : ∀ i, U.tower.dimSig u i = 0)
    (huo : U.IsOwnStratum u) : ∃ z₀ : (coneMesh β U).TopSp,
      coneStrat β U ((coneMesh β U).zHomeo (coneSupp_iff β U) z₀) = U.label.obj u ∧
      (∀ p, coneStrat β U ((coneMesh β U).zHomeo (coneSupp_iff β U) p) = U.label.obj u →
        p = z₀) ∧
      ∀ p, FPos.of (coneMesh β U).topStrat p = FPos.of (coneMesh β U).topStrat z₀ → p = z₀ := by
  set M := coneMesh β U
  have hΦ := hasEntrBundles_coneMesh β U
  set u' : (coneTower β U).top := cast (top_coneTower β U).symm u with hu'
  have hcast : ∀ e : (coneTower β U).top, coneLab β U e = U.label.obj u → e = u' := by
    intro e he
    have h1 := huo _ he
    rw [hu', ← h1, cast_cast, cast_eq]
  set cell₀ := (coneIso β U).topIso.symm u'
  set z₀ : M.TopSp := (topIso M hΦ cell₀).rep
  have hz₀ : cellOf M hΦ z₀ = cell₀ := by
    unfold cellOf
    rw [FPos.of_rep, OrderIso.symm_apply_apply]
  -- the apex cell is a point
  have hsig : ∀ i, (ETrsGen M hΦ).toSnoc.dimSig cell₀ i = 0 := by
    intro i
    have h1 := Tower.Iso.dimSig_toSnoc (coneIso β U) cell₀
    rw [OrderIso.apply_symm_apply] at h1
    rw [← h1]
    have h2 := Tower.Iso.dimSig_toSnoc (Tower.reBaseIso U.tower.toTower β) u'
    rw [← h2, STower.dimSig_eq_of_sigma (Tower.toTower_toSnoc U.tower)
      ((Tower.heq_topIso_reBaseIso _ _ u').trans (cast_heq _ _))]
    exact hu0 i
  have hpt : ∀ p : M.TopSp, FPos.of M.topStrat p = FPos.of M.topStrat z₀ → p = z₀ := by
    intro p hp
    refine eq_of_fpos_eq_of_dimSig M hΦ hp ?_
    have : cellOf M hΦ p = cellOf M hΦ z₀ := congrArg (topIso M hΦ).symm hp
    rw [this, hz₀]
    exact hsig
  have hstrat : ∀ p : M.TopSp, coneStrat β U (M.zHomeo (coneSupp_iff β U) p) =
      coneLab β U ((coneIso β U).topIso (cellOf M hΦ p)) := fun p => by
    unfold coneStrat
    rw [Homeomorph.symm_apply_apply]
  refine ⟨z₀, ?_, fun p hp => ?_, hpt⟩
  · rw [hstrat, hz₀]
    simp only [cell₀, OrderIso.apply_symm_apply, coneLab, hu', cast_cast, cast_eq]
  · rw [hstrat] at hp
    have h1 := hcast _ hp
    have h2 : cellOf M hΦ p = cell₀ := by
      change _ = (coneIso β U).topIso.symm u'
      rw [← h1, OrderIso.symm_apply_apply]
    refine hpt p ?_
    have h3 : cellOf M hΦ p = cellOf M hΦ z₀ := h2.trans hz₀.symm
    simpa [cellOf] using h3

/-- **The model is framed conical along `𝕀ᵏ × apex`.**  Let `U` have a top cell `u`, singular at
every level and alone in its stratum, and let the rebased tower of `U` be open.  Then every point
of `𝕀ᵏ × coneMesh U` whose projection carries the label of `u` is framed conical. -/
theorem framedConicalAt_coneMesh_cubeIter (hT : (coneTower β U).IsOpen) (u : U.top)
    (hu0 : ∀ i, U.tower.dimSig u i = 0) (huo : U.IsOwnStratum u) (k : ℕ)
    (w : cubeSuppIter k (coneSupp β U) (Fin.last (m + k + 1)))
    (hw : coneStrat β U (cubeTailIter k w) = U.label.obj u) :
    FramedConicalAt (cubeSuppIter k (coneSupp β U)) (cubeStratIter k (coneStrat β U)) w := by
  set M := coneMesh β U
  have hO : M.IsOpenTower := isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI ptPCell
  obtain ⟨z₀, hz₀l, hcellEq, hpt⟩ := exists_apex_coneMesh u hu0 huo (β := β)
  refine framedConicalAt_cubeIter_of_pointCell M hO (refines_coneMesh β U) z₀ hpt
    (fun p _ hp => ?_) k w ?_
  · rw [hz₀l] at hp
    exact congrArg _ (hcellEq p hp)
  · have h := hcellEq ((M.zHomeo (coneSupp_iff β U)).symm (cubeTailIter k w))
      (by rw [Homeomorph.apply_symm_apply]; exact hw)
    rw [← h, Homeomorph.apply_symm_apply]

/-- **The open star of the apex of `coneMesh U` is star-shaped** (radiality at the apex).  Let `U`
have a top cell `u`, singular at every level and alone in its stratum, and let the rebased tower of
`U` be open.  Then the flat coordinates `c` of the apex have an open neighbourhood `V` inside the
support, on which the stratification `coneStrat` is constant along the half-open segments
`c + l • (v - c)`, `0 < l ≤ 1`, and on which `c` is the only point with the label of `u`. -/
theorem exists_starRegion_coneMesh (hT : (coneTower β U).IsOpen) (u : U.top)
    (hu0 : ∀ i, U.tower.dimSig u i = 0) (huo : U.IsOwnStratum u) :
    ∃ (c : coneSupp β U (Fin.last (m + 1))) (V : Set (Fin (m + 1) → ℝ)), IsOpen V ∧ c.1 ∈ V ∧
      coneStrat β U c = U.label.obj u ∧
      (∀ v : coneSupp β U (Fin.last (m + 1)), v.1 ∈ V → coneStrat β U v = U.label.obj u →
        v = c) ∧
      ∀ v : coneSupp β U (Fin.last (m + 1)), v.1 ∈ V → ∀ l : ℝ, 0 < l → l ≤ 1 →
        ∃ v' : coneSupp β U (Fin.last (m + 1)), v'.1 = c.1 + l • (v.1 - c.1) ∧ v'.1 ∈ V ∧
          coneStrat β U v' = coneStrat β U v := by
  set M := coneMesh β U
  have hO : M.IsOpenTower := isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI ptPCell
  have hΦ := hasEntrBundles_coneMesh β U
  obtain ⟨z₀, hz₀l, hcellEq, hpt⟩ := exists_apex_coneMesh u hu0 huo (β := β)
  obtain ⟨D, _, _, _, A, Φ, _π, H, hlin⟩ := exists_linModel (coneTower β U) ptI ptR ptR_ptI ptPCell
  obtain ⟨V, hVo, hcV, hVw, hray⟩ :=
    exists_starRegion_of_linModel M hO Φ H (fun w => (hlin w).2) (coneSupp_iff β U) z₀ hpt
  have hcell : ∀ p q : M.TopSp, FPos.of M.topStrat p = FPos.of M.topStrat q →
      coneStrat β U (M.zHomeo (coneSupp_iff β U) p) =
        coneStrat β U (M.zHomeo (coneSupp_iff β U) q) := fun p q h =>
    (refines_coneMesh β U).strat _ _ (congrArg Subtype.val h)
  refine ⟨M.zHomeo (coneSupp_iff β U) z₀, V, hVo, hcV, hz₀l, fun v hv hl => ?_,
    fun v hv l hl0 hl1 => ?_⟩
  · rw [← (M.zHomeo (coneSupp_iff β U)).apply_symm_apply v] at hl ⊢
    rw [hcellEq _ hl]
  · rw [← (M.zHomeo (coneSupp_iff β U)).apply_symm_apply v] at hv ⊢
    obtain ⟨w', hw', hw'V, hlab⟩ := hray _ hv l hl0 hl1
    exact ⟨_, hw', hw'V, hcell _ _ hlab⟩

variable (β U) in
lemma hasEntrBundles_cubeIter (hT : (coneTower β U).IsOpen) (k : ℕ) :
    (cubeMeshIter k (coneMesh β U)).HasEntrBundles :=
  hasEntrBundlesOpen _ (isOpenTower_cubeMeshIter
    (isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI ptPCell) k)

variable (β U) in
/-- `ETrs (𝕀ᵏ × coneMesh) ≅ O𝕋ᵏ × coneTower`. -/
def coneIsoIter (hT : (coneTower β U).IsOpen) : (k : ℕ) →
    Tower.Iso (ETrsGen (cubeMeshIter k (coneMesh β U)) (hasEntrBundles_cubeIter β U hT k))
      ((coneTower β U).unitsCons k) (OrderIso.refl _)
  | 0 => coneIso β U
  | k + 1 => by
    refine ((etrsCubeConsIso (cubeMeshIter k (coneMesh β U)) (hasEntrBundles_cubeIter β U hT k)
      (hasEntrBundlesOpen _ (isOpenTower_cubeCons (isOpenTower_cubeMeshIter
        (isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI ptPCell) k)))).trans
      ?_).cast (OrderIso.refl_trans _)
    exact ⟨Bundle.IsoOver.refl _, coneIsoIter hT k⟩

theorem coneIsoIter_succ_topIso (hT : (coneTower β U).IsOpen) (k : ℕ) (e) :
    (coneIsoIter β U hT (k + 1)).topIso e = (coneIsoIter β U hT k).topIso
      ((etrsCubeConsIso (cubeMeshIter k (coneMesh β U)) (hasEntrBundles_cubeIter β U hT k)
        (hasEntrBundles_cubeIter β U hT (k + 1))).topIso e) := by
  change ((Tower.Iso.trans _ _).cast _).topIso e = _
  rw [Tower.Iso.topIso_cast]
  exact Tower.Iso.topIso_trans _ _ e

/-- **`ETrs (𝕀ᵏ × coneMesh) ≅ O𝕋ᵏ × coneTower` sends the cell of a point to the cell of its
projection.** -/
theorem coneIsoIter_cellOf (hT : (coneTower β U).IsOpen) : (k : ℕ) →
    (v : cubeSuppIter k (coneSupp β U) (Fin.last (m + k + 1))) →
    cast (congrArg (fun X : PartOrd.{0} => (X : Type)) (Tower.top_unitsCons _ k))
      ((coneIsoIter β U hT k).topIso (cellOf _ (hasEntrBundles_cubeIter β U hT k)
        (((cubeMeshIter k (coneMesh β U)).zHomeo
          (refines_cubeMeshIter (refines_coneMesh β U) k).supp).symm v))) =
      (coneIso β U).topIso (cellOf (coneMesh β U) (hasEntrBundles_coneMesh β U)
        (((coneMesh β U).zHomeo (coneSupp_iff β U)).symm (cubeTailIter k v)))
  | 0, _ => rfl
  | k + 1, v => by
    refine Eq.trans ?_ (coneIsoIter_cellOf hT k (cubeTail v))
    rw [coneIsoIter_succ_topIso]
    have h := etrsCubeConsIso_cellOf (cubeMeshIter k (coneMesh β U))
      (hasEntrBundles_cubeIter β U hT k) (hasEntrBundlesOpen _ (isOpenTower_cubeCons
        (isOpenTower_cubeMeshIter (isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI
          ptPCell) k))) (refines_cubeMeshIter (refines_coneMesh β U) k).supp
      (refines_cubeMeshIter (refines_coneMesh β U) (k + 1)).supp v
    exact congrArg (fun e => _root_.cast (congrArg (fun X : PartOrd.{0} => (X : Type))
      (Tower.top_unitsCons _ k)) ((coneIsoIter β U hT k).topIso e)) h

/-- The labels of `U` on the top of `O𝕋ᵏ × coneTower`. -/
def coneLabIter (k : ℕ) (e : ((coneTower β U).unitsCons k).top) : C :=
  coneLab β U (cast (congrArg (fun X : PartOrd.{0} => (X : Type)) (Tower.top_unitsCons _ k)) e)

/-- **A coarsening onto `O𝕋ᵏ × cone` gives a framed chart onto `𝕀ᵏ × coneMesh`**, reading the
labels of `U` (MD arXiv:2208.13758, Thm. 2.3.3, "combinatorially conical ⇒ framed conical", the
chart of the proof).  Let `d` be an endpoint-preserving coarsening of the entrance path truss of an
open `(m + k + 1)`-mesh `N` onto `O𝕋ᵏ × U` (rebased to the point).  Then the rebased tower of `U`
is open, and there is a framed homeomorphism `E` of the supports of `N` onto those of
`𝕀ᵏ × coneMesh U` along which the labels of `U` read through `d` become the stratification
`cubeStratIter k (coneStrat β U)` of the model.

The mesh `N` and the model coarsen onto the same truss tower, so their supports are framed
homeomorphic matching cells (`exists_framedHomeo_of_homs`). -/
theorem exists_framedHomeo_of_hom_cone (k : ℕ) (N : NMesh (m + k + 1)) (hO : N.IsOpenTower)
    {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (d : (ETrsGen N (N.hasEntrBundlesOpen hO)).Hom ((coneTower β U).unitsCons k) OrderHom.id)
    (hdc : d.IsCoarsening) (hde : d.IsEndPres) :
    ∃ (_ : (coneTower β U).IsOpen) (E : FramedHomeo Z (cubeSuppIter k (coneSupp β U))),
      ∀ v, cubeStratIter k (coneStrat β U) (E.e _ v) =
        coneLabIter k (d.top (cellOf N _ ((N.zHomeo hZ).symm v))) := by
  have hΦ := N.hasEntrBundlesOpen hO
  have hTk : ((coneTower β U).unitsCons k).IsOpen :=
    Tower.Hom.isOpen_of_isCoarsening d hdc Function.surjective_id (isOpen_ETrsGen N hO hΦ)
  have hT : (coneTower β U).IsOpen := Tower.isOpen_of_unitsCons k hTk
  have hO₀ := isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI ptPCell
  set Mk := cubeMeshIter k (coneMesh β U)
  have hOk : Mk.IsOpenTower := isOpenTower_cubeMeshIter hO₀ k
  have hRk := refines_cubeMeshIter (refines_coneMesh β U) k
  set J := coneIsoIter β U hT k
  let d₂ : (ETrsGen Mk (Mk.hasEntrBundlesOpen hOk)).Hom ((coneTower β U).unitsCons k)
      OrderHom.id := J.toHom.cast rfl
  obtain ⟨E, hE⟩ := exists_framedHomeo_of_homs (isBundleTower_of_isOpenTower hO)
    (hasSingularLimits_of_isOpenTower N hO) hΦ hZ
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen N hO hΦ)) (isBundleTower_of_isOpenTower hOk)
    (hasSingularLimits_of_isOpenTower Mk hOk) (Mk.hasEntrBundlesOpen hOk) hRk.supp
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen Mk hOk _))
    (Tower.regEndsMono_of_isOpen _ hTk) d hdc hde d₂
    (Tower.Hom.isCoarsening_cast rfl (Tower.Iso.isCoarsening_toHom J))
    (Tower.Hom.isEndPres_cast rfl (Tower.Iso.isEndPres_toHom J))
  refine ⟨hT, E, fun v => ?_⟩
  rw [cubeStratIter_apply, ← hE v]
  change _ = coneLabIter k ((J.toHom.cast rfl).top _)
  rw [Tower.Hom.top_cast, Tower.Iso.top_toHom]
  unfold coneLabIter
  rw [coneIsoIter_cellOf hT k (E.e _ v)]
  rfl

/-- **Framed conicality from a coarsening onto `O𝕋ᵏ × cone`** (MD arXiv:2208.13758, Thm. 2.3.3,
"combinatorially conical ⇒ framed conical", the geometric half).  Let `U` be a labelled tower with
a top cell `u` singular at every level and alone in its stratum (a stratified open cone), and let
`d` be an endpoint-preserving coarsening of the entrance path truss of an open `(m + k + 1)`-mesh
`N` onto `O𝕋ᵏ × U` (rebased to the point).  If the strata of `g` are read off the labels of `U`
through `d`, then `g` is framed conical at every point whose cell carries the label of `u`.

The chart is `exists_framedHomeo_of_hom_cone`; the model is framed conical along `𝕀ᵏ × apex`
(`framedConicalAt_coneMesh_cubeIter`). -/
theorem framedConicalAt_of_hom_cone (u : U.top) (hu0 : ∀ i, U.tower.dimSig u i = 0)
    (huo : U.IsOwnStratum u) (k : ℕ) (N : NMesh (m + k + 1)) (hO : N.IsOpenTower)
    {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    {I : Type*} (g : Z (Fin.last (m + k + 1)) → I)
    (d : (ETrsGen N (N.hasEntrBundlesOpen hO)).Hom ((coneTower β U).unitsCons k) OrderHom.id)
    (hdc : d.IsCoarsening) (hde : d.IsEndPres)
    (hg : ∀ v v', g v = g v' ↔
      coneLabIter k (d.top (cellOf N _ ((N.zHomeo hZ).symm v))) =
        coneLabIter k (d.top (cellOf N _ ((N.zHomeo hZ).symm v'))))
    (v₀ : Z (Fin.last (m + k + 1)))
    (hv₀ : coneLabIter k (d.top (cellOf N _ ((N.zHomeo hZ).symm v₀))) = U.label.obj u) :
    FramedConicalAt Z g v₀ := by
  obtain ⟨hT, E, hlab⟩ := exists_framedHomeo_of_hom_cone k N hO hZ d hdc hde
  have hfg : ∀ v v', g v = g v' ↔ cubeStratIter k (coneStrat β U) (E.e _ v) =
      cubeStratIter k (coneStrat β U) (E.e _ v') := fun v v' => by
    rw [hlab, hlab]
    exact hg v v'
  refine (framedConicalAt_iff (projClosed_of_mem hZ) E hfg v₀).1 ?_
  refine framedConicalAt_coneMesh_cubeIter hT u hu0 huo k _ ?_
  rw [← cubeStratIter_apply (coneStrat β U) k, hlab]
  exact hv₀

end ConeMesh

end NMesh

end FCT.Mesh
