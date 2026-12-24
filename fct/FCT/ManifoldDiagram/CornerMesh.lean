module

public import FCT.ManifoldDiagram.StarTower
public import FCT.ManifoldDiagram.ConeShift
public import FCT.ManifoldDiagram.CornerPull
public import FCT.ManifoldDiagram.CornerFramed
public import FCT.Realization.Interval

/-!
# Corner model meshes (MD arXiv:2208.13758, Thm. 2.3.8)

The direction "compact combinatorially conical ⇒ compact framed conical" of MD Thm. 2.3.8 compares
a mesh with the model `𝕀^σ × M` through their entrance path trusses.  Nothing here assumes that
meshes are open: bundle towers with monotone open ends below the top (closed meshes, for instance)
suffice.

* **`NMesh.exists_framedHomeo_of_etrsIso_of_regEndsMono`**, `exists_framedHomeo_of_etrsIso_closed`:
  the mixed and closed versions of `exists_framedHomeo_of_etrsIso`.
* `MeshFamily.fibStrIsoCoord`: a fibre of an entrance path 1-truss bundle with heights
  `1 - d, …, 1 - d + (n - 1)` is `𝕋(n, d)`.  `MeshFamily.halfFam d`: `[-1, 1)` or `(-1, 1]`;
  **`isHalfOpen_entrBundleGen_halfFam`**.  `MeshFamily.cornerFam c` and
  **`isCorner_entrBundleGen_cornerFam`**: its entrance path bundle is the corner bundle of type `c`.
* `NMesh.famCons F M`: a family `F` over the point underneath `M` (`cubeCons` for the unit
  family), `NMesh.cornerCons c M = 𝕀^c × M`; bundle towers, singular limits and monotone open ends
  are kept.  `famCellMap`, **`famCellMap_cellOf`**: the cell map `ETrs (F × M) → ETrs M` sends cells
  to cells of projections.  **`exists_isIso_etrsCornerCons`**: `ETrs (𝕀^c × M) ≅ 𝕋^c × ETrs M`.
* `NMesh.cornerMeshIter M k σ = 𝕀^σ × M`, `cornerCellMap`, `cornerLab`, `cornerTop`;
  **`exists_isIso_etrsCornerMeshIter`**: `ETrs (𝕀^σ × M) ≅ 𝕋^σ × ETrs M`;
  **`cornerCellMap_cellOf`**, `topFlat_cornerTop`, `zHomeo_cornerTop`, `mem_cornerMeshIter_iff`.
* **`NMesh.exists_framedHomeo_of_coarsening_cornerShift`**: an endpoint-preserving coarsening of
  `ETrs N` onto `𝕋^σ × U`, with `U ≅ ETrs M`, gives a framed homeomorphism of the supports of `N`
  onto those of `𝕀^σ × M`, matching labels of cells.
* **`NMesh.compactFramedConicalAt_of_coarsening_cornerShift`**: if moreover the base model is
  compact framed conical at a point alone with its label, then the stratification read off the
  labels of `N` is compact framed conical at every point over that label.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss

namespace FCT.Mesh

namespace MeshTower

/-- Closed towers are bundle towers. -/
theorem IsClosedTower.isBundleTower : {n : ℕ} → {B : Type*} →
    [TopologicalSpace B] → {S : Type*} → {σ : B → S} → {T : MeshTower n σ} → T.IsClosedTower →
    T.IsBundleTower
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ => ⟨hF.1, IsClosedTower.isBundleTower hT⟩

end MeshTower

namespace NMesh

open MeshTower MeshFamily Truss

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Mesh bundle towers with monotone open ends and isomorphic entrance path trusses have framed
homeomorphic supports**, carrying cells to cells along the isomorphism (DD arXiv:2112.14700,
Prop 4.83 and Thm 5.4, mixed ends).  This is `exists_framedHomeo_of_etrsIso` without openness:
singular limits follow from monotone open ends (`hasSingularLimits_of_regEndsMono`), and an
isomorphism is an endpoint-preserving coarsening. -/
theorem exists_framedHomeo_of_etrsIso_of_regEndsMono (N₁ N₂ : NMesh n) (hB₁ : N₁.IsBundleTower)
    (hE₁ : N₁.RegEndsMono) (hB₂ : N₂.IsBundleTower) (hE₂ : N₂.RegEndsMono)
    (hZ₁ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N₁.Mem k ((), v) ↔ v ∈ Z k)
    (hZ₂ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N₂.Mem k ((), v) ↔ v ∈ W k)
    (hΦ₁ : N₁.HasEntrBundles) (hΦ₂ : N₂.HasEntrBundles)
    (J : Tower.Iso (ETrsGen N₁ hΦ₁) (ETrsGen N₂ hΦ₂) (OrderIso.refl _)) :
    ∃ E : FramedHomeo Z W, ∀ v, FPos.of N₂.topStrat ((N₂.zHomeo hZ₂).symm (E.e _ v)) =
      topIso N₂ hΦ₂ (J.topIso ((topIso N₁ hΦ₁).symm
        (FPos.of N₁.topStrat ((N₁.zHomeo hZ₁).symm v)))) := by
  let ψ : FPos (N₁.cellStrat hZ₁) ≃o FPos (N₂.cellStrat hZ₂) :=
    (N₁.cellFPosIso hZ₁).trans ((topIso N₁ hΦ₁).symm.trans
      (J.topIso.trans ((topIso N₂ hΦ₂).trans (N₂.cellFPosIso hZ₂).symm)))
  have key : ∀ e : (ETrsGen N₁ hΦ₁).top,
      N₂.strLabel hΦ₂ (N₂.refines_cellStrat hZ₂) (J.topIso e) =
        ψ (N₁.strLabel hΦ₁ (N₁.refines_cellStrat hZ₁) e) := fun e => by
    rw [strLabel_cellStrat, strLabel_cellStrat]
    simp only [ψ, OrderIso.trans_apply, OrderIso.apply_symm_apply, OrderIso.symm_apply_apply]
  have hJ := Tower.Hom.isEPCoarsening_toSnoc J.toHom (Tower.Iso.isCoarsening_toHom _)
    (Tower.Iso.isEndPres_toHom _)
  let c₁ : LSTower.Coarsening ((N₁.strTruss hΦ₁ (N₁.refines_cellStrat hZ₁)).mapLabel
      ψ.monotone.functor) (N₂.strTruss hΦ₂ (N₂.refines_cellStrat hZ₂)) :=
    { toFun := J.toHom.top
      isCoarsening := hJ.isCoarsening
      label := CategoryTheory.Functor.ext (fun e => by
        change N₂.strLabel hΦ₂ (N₂.refines_cellStrat hZ₂) (J.toHom.top e) =
          ψ (N₁.strLabel hΦ₁ (N₁.refines_cellStrat hZ₁) e)
        rw [show J.toHom.top e = J.topIso e from Tower.Iso.top_toHom J e]
        exact key e)
        fun _ _ _ => Subsingleton.elim _ _ }
  have hN : (N₂.strTruss hΦ₂ (N₂.refines_cellStrat hZ₂)).tower.toTower.RegEndsMono := by
    change (ETrsGen N₂ hΦ₂).toSnoc.toTower.RegEndsMono
    rw [Tower.toSnoc_toTower]
    exact regEndsMono_ETrsGen N₂ hE₂ hΦ₂
  obtain ⟨E, hE⟩ := exists_framedHomeo_of_coarsenings hB₁
    (hasSingularLimits_of_regEndsMono N₁ hB₁ hE₁) hΦ₁ (N₁.refines_cellStrat hZ₁)
    (regEndsMono_ETrsGen N₁ hE₁ hΦ₁) hB₂ (hasSingularLimits_of_regEndsMono N₂ hB₂ hE₂) hΦ₂
    (N₂.refines_cellStrat hZ₂) (regEndsMono_ETrsGen N₂ hE₂ hΦ₂) hN ψ c₁ hJ
    (LSTower.Coarsening.id _) (LSTower.Coarsening.isEP_id _)
  refine ⟨E, fun v => ?_⟩
  have h := congrArg (N₂.cellFPosIso hZ₂) (hE v)
  simp only [ψ, OrderIso.trans_apply, OrderIso.apply_symm_apply] at h
  exact h

/-- **Closed meshes with isomorphic entrance path trusses have framed homeomorphic supports**,
carrying cells to cells along the isomorphism. -/
theorem exists_framedHomeo_of_etrsIso_closed (N₁ N₂ : NMesh n) (hC₁ : N₁.IsClosedTower)
    (hC₂ : N₂.IsClosedTower)
    (hZ₁ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N₁.Mem k ((), v) ↔ v ∈ Z k)
    (hZ₂ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N₂.Mem k ((), v) ↔ v ∈ W k)
    (hΦ₁ : N₁.HasEntrBundles) (hΦ₂ : N₂.HasEntrBundles)
    (J : Tower.Iso (ETrsGen N₁ hΦ₁) (ETrsGen N₂ hΦ₂) (OrderIso.refl _)) :
    ∃ E : FramedHomeo Z W, ∀ v, FPos.of N₂.topStrat ((N₂.zHomeo hZ₂).symm (E.e _ v)) =
      topIso N₂ hΦ₂ (J.topIso ((topIso N₁ hΦ₁).symm
        (FPos.of N₁.topStrat ((N₁.zHomeo hZ₁).symm v)))) :=
  exists_framedHomeo_of_etrsIso_of_regEndsMono N₁ N₂ hC₁.isBundleTower hC₁.regEndsMono
    hC₂.isBundleTower hC₂.regEndsMono hZ₁ hZ₂ hΦ₁ hΦ₂ J

end NMesh

/-! ### Fibres of entrance path 1-truss bundles with two sheets -/

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} [Fact (IsEntrAntisymm σ)]

/-- **The entrance path 1-truss of a fibre is the coordinate 1-truss with the same heights**:
heights `1 - d, …, 1 - d + (n - 1)` give `𝕋(n, d)` (as `realizeCoord_iso`, for any family). -/
def fibStrIsoCoord (F : MeshFamily σ) (x : FPos σ) (n : ℕ) [NeZero n] (d : Fin 2)
    (hmin : F.minH x.1 = 1 - d.val) (hmax : F.maxH x.1 = 1 - d.val + (n - 1)) :
    (F.fibStr x).Iso (Coord.str n d) where
  toOrderIso :=
    { toFun e := ⟨⟨ht e - (1 - d.val), by
        have := ht_mem e
        rw [hmin, hmax] at this
        have := NeZero.pos n
        omega⟩⟩
      invFun c := Fib.mk x (k := c.idx.val + (1 - d.val))
        (by rw [hmin]; omega)
        (by rw [hmax]; have := c.idx.isLt; omega)
      left_inv e := by
        apply ht_injective
        have := ht_mem e
        rw [hmin] at this
        simp only [ht_mk]
        omega
      right_inv c := by
        ext
        simp only [ht_mk]
        omega
      map_rel_iff' := by
        intro a b
        have ha := ht_mem a
        have hb := ht_mem b
        rw [hmin] at ha hb
        have := d.isLt
        simp only [Equiv.coe_fn_mk, Coord.le_def, Coord.IsReg, Coord.Adj, Fib.le_iff,
          FibRel, Coord.ext_iff, Fin.ext_iff]
        omega }
  frame_iff a b := by
    have ha := ht_mem a
    have hb := ht_mem b
    rw [hmin] at ha hb
    rw [Coord.str_fLE]
    change _ ↔ ht a ≤ ht b
    simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    omega
  dim_eq a := by
    have ha := ht_mem a
    rw [hmin] at ha
    have := d.isLt
    simp only [Coord.str_dim, Coord.dim, fibStr_dim, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    split_ifs with h <;> ext <;> simp <;> omega

end MeshFamily

end FCT.Mesh

namespace FCT.Truss

/-- The half-open corner of type `d`: `lo` for `d = 0`, `hi` for `d = 1`. -/
def Corner.ofHalf (d : Fin 2) : Corner := if d = 0 then .lo else .hi

/-- The coordinate 1-truss `𝕋(2, d)` is the half-open 1-truss. -/
def halfTrussIso.{u} (d : Fin 2) : (Coord.str 2 d).Iso (halfTruss.{u} d) where
  toOrderIso := (uliftOrderIso (Coord 2 d)).symm
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

end FCT.Truss

namespace FCT.Mesh

/-! ### The half-open family -/

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*}

/-- **The half-open family** over every point: `[-1, 1)` with its lower end a cut (`d = 0`), or
`(-1, 1]` with its upper end a cut (`d = 1`). -/
def halfFam (d : Fin 2) (σ : B → S) : MeshFamily σ where
  lo _ := -1
  hi _ := 1
  loClosed _ := d = 0
  hiClosed _ := d = 1
  ncut _ := 1
  cut _ _ _ := if d = 0 then -1 else 1
  lo_le_hi _ := by norm_num
  closed_of_eq _ h := by norm_num at h
  cut_lt _ _ _ hij hj := by omega
  cut_mem _ _ _ := by
    fin_cases d
    · exact ⟨Or.inr ⟨rfl, by simp⟩, Or.inl (by norm_num)⟩
    · exact ⟨Or.inl (by norm_num), Or.inr ⟨rfl, by simp⟩⟩
  lo_cut _ h := ⟨Nat.one_pos, by simp [h]⟩
  hi_cut _ h := ⟨Nat.one_pos, by subst h; simp⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

variable {σ : B → S}

/-- The support of a fibre of the half-open family is the corner interval. -/
lemma mem_supp_halfFam (d : Fin 2) {b : B} {y : ℝ} :
    y ∈ (halfFam d σ).supp b ↔ y ∈ (Corner.ofHalf d).interval := by
  fin_cases d
  · simp only [supp, halfFam, Corner.ofHalf, Corner.interval]
    constructor
    · rintro ⟨h₁ | ⟨-, rfl⟩, h₂ | ⟨h, -⟩⟩
      · exact ⟨h₁.le, h₂⟩
      · exact absurd h (by decide)
      · norm_num
      · exact absurd h (by decide)
    · rintro ⟨h₁, h₂⟩
      rcases h₁.lt_or_eq with h₁ | h₁
      · exact ⟨Or.inl h₁, Or.inl h₂⟩
      · exact ⟨Or.inr ⟨rfl, h₁.symm⟩, Or.inl h₂⟩
  · simp only [supp, halfFam, Corner.ofHalf, Corner.interval]
    constructor
    · rintro ⟨h₁ | ⟨h, -⟩, h₂ | ⟨-, rfl⟩⟩
      · exact ⟨h₁, h₂.le⟩
      · exact ⟨h₁, le_rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rintro ⟨h₁, h₂⟩
      rcases h₂.lt_or_eq with h₂ | h₂
      · exact ⟨Or.inl h₁, Or.inl h₂⟩
      · exact ⟨Or.inl h₁, Or.inr ⟨rfl, h₂⟩⟩

lemma minH_halfFam (d : Fin 2) (s : S) : (halfFam d σ).minH s = 1 - d.val := by
  fin_cases d <;> simp [minH, halfFam]

lemma maxH_halfFam (d : Fin 2) (s : S) : (halfFam d σ).maxH s = 1 - d.val + (2 - 1) := by
  fin_cases d <;> simp [maxH, halfFam]

variable [Fact (IsEntrAntisymm σ)]

/-- **The fibres of the entrance path 1-truss bundle of the half-open family are half-open.** -/
theorem isHalfOpen_entrBundleGen_halfFam (d : Fin 2) (h : (halfFam d σ).IsEntrBundle) :
    ((halfFam d σ).entrBundleGen h).IsHalfOpen d := fun x =>
  ⟨((halfFam d σ).fibStrIsoCoord x 2 d (minH_halfFam d _) (maxH_halfFam d _)).trans
    (halfTrussIso d)⟩

end MeshFamily

/-! ### Relabelled towers along isomorphisms -/

end FCT.Mesh

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-- **Isomorphisms of truss towers over the identity are isomorphisms of labelled snoc towers**,
with the labels transported along the top isomorphism. -/
theorem Tower.Iso.exists_isIso_toLS {C : Type u₁} [Category.{v₁} C] {n : ℕ} {B : PartOrd.{u}}
    {t t' : Tower n B} (J : Tower.Iso t t' (OrderIso.refl B)) (L : t'.top ⥤ C) :
    ∃ c : LSTower.Coarsening (t.toLS (J.topIso.monotone.functor ⋙ L)) (t'.toLS L), c.IsIso := by
  refine LSTower.exists_isIso_of_nonempty ⟨⟨J.toHom.top, (Tower.Hom.isEPCoarsening_toSnoc J.toHom
    (Tower.Iso.isCoarsening_toHom _) (Tower.Iso.isEndPres_toHom _)).isCoarsening,
    LSTower.comp_label_eq (fun e => Tower.Iso.top_toHom J e) L⟩⟩ ⟨⟨J.symm.toHom.top,
    (Tower.Hom.isEPCoarsening_toSnoc J.symm.toHom (Tower.Iso.isCoarsening_toHom _)
      (Tower.Iso.isEndPres_toHom _)).isCoarsening, ?_⟩⟩
  have hF : J.symm.toHom.top.monotone.functor ⋙ J.topIso.monotone.functor = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun e => by
      change J.topIso (J.symm.toHom.top e) = e
      rw [Tower.Iso.top_toHom, Tower.Iso.topIso_symm, OrderIso.apply_symm_apply])
      fun _ _ _ => Subsingleton.elim _ _
  change J.symm.toHom.top.monotone.functor ⋙ J.topIso.monotone.functor ⋙ L = L
  rw [← Functor.assoc, hF, Functor.id_comp]

end FCT.Truss

namespace FCT.Mesh

open MeshTower Truss CategoryTheory

/-! ### A family underneath a mesh -/

namespace NMesh

variable {n : ℕ}

/-- The map of strata of the projection of a family over the point to the point. -/
lemma famProj_strat (F : MeshFamily pointStrat.{0, 0}) (b : F.total) :
    pointStrat.{0, 0} ((fun _ : F.total => PUnit.unit) b) = cubeG (F.tot b) := rfl

/-- **A family over the point underneath an `n`-mesh**: the product `F × M`, with `M` pulled back
along the projection of `F` to the point.  For the unit family this is `cubeCons M`. -/
def famCons (F : MeshFamily pointStrat.{0, 0}) (M : NMesh n) : NMesh (n + 1) :=
  ⟨F, M.pull (g := cubeG) (G := fun _ : F.total => PUnit.unit) continuous_const
    (famProj_strat F)⟩

/-- The pulled-back mesh above `F`. -/
abbrev famPull (F : MeshFamily pointStrat.{0, 0}) (M : NMesh n) :=
  M.pull (g := cubeG) (G := fun _ : F.total => PUnit.unit) continuous_const (famProj_strat F)

theorem mem_famCons_succ (F : MeshFamily pointStrat.{0, 0}) (M : NMesh n) (k : ℕ)
    (v : Fin (k + 1) → ℝ) :
    (famCons F M).Mem (k + 1) (PUnit.unit, v) ↔
      v 0 ∈ F.supp PUnit.unit ∧ M.Mem k (PUnit.unit, Fin.tail v) := by
  change (∃ h : (PUnit.unit, v 0) ∈ F.total, (famPull F M).Mem k (⟨(PUnit.unit, v 0), h⟩,
    Fin.tail v)) ↔ _
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨h, (mem_pull M _ _ k _).1 hm⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, (mem_pull M _ _ k _).2 hm⟩

variable {F : MeshFamily pointStrat.{0, 0}} {M : NMesh n}

theorem isBundleTower_famCons (hB : M.IsBundleTower) (hL : M.HasSingularLimits) :
    (famCons F M).IsBundleTower ∧ (famCons F M).HasSingularLimits :=
  have h := isBundleTower_pull M hB hL (g := cubeG) (G := fun _ : F.total => PUnit.unit)
    continuous_const (famProj_strat F)
  ⟨⟨F.isBundle_pointStrat, h.1⟩, ⟨F.hasSingularLimits_point, h.2⟩⟩

theorem regEndsMono_famCons (hE : M.RegEndsMono) : (famCons F M).RegEndsMono :=
  ⟨fun _ x y _ => by
    obtain rfl := MeshFamily.fpos_pointStrat_subsingleton x y
    exact ⟨id, id⟩,
    regEndsMono_pull M hE (g := cubeG) (G := fun _ : F.total => PUnit.unit) continuous_const
      (famProj_strat F)⟩

theorem hasEntrBundles_famCons (hB : M.IsBundleTower) (hL : M.HasSingularLimits) :
    (famCons F M).HasEntrBundles :=
  hasEntrBundles_of_isBundleTower _ (isBundleTower_famCons hB hL).1
    (isBundleTower_famCons hB hL).2

variable (F M)

/-- The projection of the entrance path bundle of `F`, between bundled posets. -/
abbrev famProjP (h : F.IsEntrBundle) :
    PartOrd.of (FPos F.tot) →o PartOrd.of (FPos pointStrat.{0, 0}) := (F.entrBundleGen h).proj

/-- **`ETrs (F × M)` above the bottom bundle is the pullback of `ETrs M`** along the projection
of the entrance path bundle of `F` (DD arXiv:2112.14700, Rmk 4.79). -/
def etrsFamPullIso (hM : M.HasEntrBundles) (hM' : (famCons F M).HasEntrBundles) :
    Tower.Iso (ETrsGen (famPull F M) hM'.2)
      (Tower.pull (famProjP F hM'.1) (ETrsGen M hM)) (OrderIso.refl _) :=
  etrsPullIsoGenAux M hM continuous_const (famProj_strat F) hM'.2
    (B₂ := PartOrd.of (FPos F.tot)) (famProjP F hM'.1) (OrderIso.refl _)
    fun _ => MeshFamily.fpos_pointStrat_subsingleton _ _

/-- **The cell map `ETrs (F × M) → ETrs M`** on top cells: the top isomorphism of
`etrsFamPullIso`, followed by the projection of the pullback. -/
def famCellMap (hM : M.HasEntrBundles) (hM' : (famCons F M).HasEntrBundles) :
    (ETrsGen (famPull F M) hM'.2).top →o (ETrsGen M hM).top :=
  (Tower.pullTop (famProjP F hM'.1) (ETrsGen M hM)).comp
    (etrsFamPullIso F M hM hM').topIso.toOrderEmbedding.toOrderHom

/-- **`ETrs (F × M)` is `ETrs M` pulled back over the entrance path bundle of `F`**, as labelled
snoc towers, for any labels `L` of `ETrs M` read through the cell map. -/
theorem exists_isIso_etrsFamCons {C : Type*} [CategoryTheory.Category C]
    (hM : M.HasEntrBundles) (hM' : (famCons F M).HasEntrBundles) (L : (ETrsGen M hM).top ⥤ C) :
    ∃ g : LSTower.Coarsening ((ETrsGen (famPull F M) hM'.2).toLS
        ((famCellMap F M hM hM').monotone.functor ⋙ L))
      (((ETrsGen M hM).toLS L).pull (famProjP F hM'.1)), g.IsIso := by
  obtain ⟨c₁, hc₁⟩ := (etrsFamPullIso F M hM hM').exists_isIso_toLS
    ((Tower.pullTop (famProjP F hM'.1) (ETrsGen M hM)).monotone.functor ⋙ L)
  obtain ⟨c₂, hc₂⟩ := Tower.exists_isIso_toLS_pull (famProjP F hM'.1) (ETrsGen M hM) L
  exact ⟨c₁.comp c₂, hc₁.comp hc₂⟩

end NMesh

namespace NMesh

variable {n : ℕ} (F : MeshFamily pointStrat.{0, 0}) (M : NMesh n)

/-- The projection `F × M → M` of top total spaces. -/
abbrev famTop (p : (famCons F M).TopSp) : M.TopSp :=
  pullTop M (g := cubeG) (G := fun _ : F.total => PUnit.unit) continuous_const
    (famProj_strat F) p

/-- **The cell map sends the cell of a point of `F × M` to the cell of its projection.** -/
theorem famCellMap_cellOf (hM : M.HasEntrBundles) (hM' : (famCons F M).HasEntrBundles)
    (p : (famCons F M).TopSp) :
    famCellMap F M hM hM' (cellOf (famCons F M) hM' p) = cellOf M hM (famTop F M p) := by
  apply (topIso M hM).injective
  apply Subtype.ext
  have h := pullTop_topIso_etrsPullIsoGenAux M hM continuous_const (famProj_strat F) hM'.2
    (B₂ := PartOrd.of (FPos F.tot)) (famProjP F hM'.1) (OrderIso.refl _)
    (fun _ => MeshFamily.fpos_pointStrat_subsingleton _ _) (cellOf (famCons F M) hM' p)
  refine h.trans ?_
  unfold cellOf
  rw [OrderIso.apply_symm_apply]
  change pullLab M continuous_const (famProj_strat F) ((topIso (famPull F M) hM'.2)
    ((topIso (famPull F M) hM'.2).symm (FPos.of _ p))).1 = M.topStrat (famTop F M p)
  rw [OrderIso.apply_symm_apply]
  exact (topStrat_pullTop M continuous_const (famProj_strat F) p).symm

/-- **Flat coordinates of the projection `F × M → M`**: the last `n` coordinates. -/
theorem topFlat_famTop (p : (famCons F M).TopSp) :
    (M.topFlat (famTop F M p)).1.2 = Fin.tail ((famCons F M).topFlat p).1.2 := by
  have hf := topFlat_pullTop M (g := cubeG) (G := fun _ : F.total => PUnit.unit) continuous_const
    (famProj_strat F) p
  change (M.topFlat (famTop F M p)).1.2 =
    Fin.tail ((consHomeo _ _ n ((famPull F M).topFlat p)).1.2)
  rw [hf, consHomeo_val]
  exact (Fin.tail_cons (α := fun _ : Fin (n + 1) => ℝ) _ _).symm

end NMesh

/-! ### Corner levels -/

namespace MeshFamily

/-- **The corner family** of a corner type: the corner interval `(-1, 1)`, `[-1, 1)` or `(-1, 1]`
over the point (MD Term. 2.1.10). -/
def cornerFam : Corner → MeshFamily pointStrat.{0, 0}
  | .mid => unitFam pointStrat.{0, 0}
  | .lo => halfFam 0 pointStrat.{0, 0}
  | .hi => halfFam 1 pointStrat.{0, 0}

lemma mem_supp_cornerFam (c : Corner) {b : PUnit.{1}} {y : ℝ} :
    y ∈ (cornerFam c).supp b ↔ y ∈ c.interval := by
  cases c with
  | mid => exact mem_supp_unitFam
  | lo => exact mem_supp_halfFam (σ := pointStrat.{0, 0}) 0
  | hi => exact mem_supp_halfFam (σ := pointStrat.{0, 0}) 1

/-- **The entrance path bundle of the corner family is the corner bundle** of its type. -/
theorem isCorner_entrBundleGen_cornerFam (c : Corner) (h : (cornerFam c).IsEntrBundle) :
    Bundle.IsCorner (B := PartOrd.of (FPos pointStrat.{0, 0})) ((cornerFam c).entrBundleGen h) c := by
  cases c with
  | mid =>
    exact ⟨fun _ => ⟨fun _ _ => Subtype.ext (NMesh.fpos_unitFam_subsingleton _ _)⟩,
      fun e => ((NMesh.unitIsoOver h).dim_eq e).symm⟩
  | lo => exact isHalfOpen_entrBundleGen_halfFam (σ := pointStrat.{0, 0}) 0 h
  | hi => exact isHalfOpen_entrBundleGen_halfFam (σ := pointStrat.{0, 0}) 1 h

end MeshFamily

namespace NMesh

variable {n : ℕ}

/-- **The corner product `𝕀^c × M`** of a corner interval with an `n`-mesh. -/
abbrev cornerCons (c : Corner) (M : NMesh n) : NMesh (n + 1) :=
  famCons (MeshFamily.cornerFam c) M

theorem mem_cornerCons_succ (c : Corner) (M : NMesh n) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    (cornerCons c M).Mem (k + 1) (PUnit.unit, v) ↔ v 0 ∈ c.interval ∧
      M.Mem k (PUnit.unit, Fin.tail v) :=
  (mem_famCons_succ _ M k v).trans (and_congr (MeshFamily.mem_supp_cornerFam c) Iff.rfl)

/-- **`ETrs (𝕀^c × M) ≅ 𝕋^c × ETrs M`** as labelled snoc towers (MD Term. 2.2.14, Lemma 2.3.1(1)
with corners), for any labels `L` of `ETrs M` read through the cell map. -/
theorem exists_isIso_etrsCornerCons {C : Type*} [Category C] (c : Corner) (M : NMesh n)
    (hM : M.HasEntrBundles) (hM' : (cornerCons c M).HasEntrBundles)
    (L : (ETrsGen M hM).top ⥤ C) :
    ∃ g : LSTower.Coarsening ((ETrsGen (cornerCons c M) hM').toLS
        ((famCellMap _ M hM hM').monotone.functor ⋙ L))
      (LSTower.cornerCons c ((ETrsGen M hM).toLS L)), g.IsIso :=
  LSTower.exists_isIso_cornerCons
    (MeshFamily.isCorner_entrBundleGen_cornerFam c hM'.1)
    (exists_isIso_etrsFamCons _ M hM hM' L)

/-! ### Iterated corner products -/

variable {m : ℕ}

/-- **The corner product `𝕀^σ × M`**, the corner on the bottom `k` coordinates. -/
def cornerMeshIter (M : NMesh (m + 1)) : (k : ℕ) → (Fin k → Corner) → NMesh (m + k + 1)
  | 0, _ => M
  | k + 1, σ => cornerCons (σ 0) (cornerMeshIter M k (Fin.tail σ))

theorem isBundleTower_cornerMeshIter {M : NMesh (m + 1)} (hB : M.IsBundleTower)
    (hL : M.HasSingularLimits) : (k : ℕ) → (σ : Fin k → Corner) →
    (cornerMeshIter M k σ).IsBundleTower ∧ (cornerMeshIter M k σ).HasSingularLimits
  | 0, _ => ⟨hB, hL⟩
  | k + 1, σ =>
    isBundleTower_famCons (isBundleTower_cornerMeshIter hB hL k (Fin.tail σ)).1
      (isBundleTower_cornerMeshIter hB hL k (Fin.tail σ)).2

theorem regEndsMono_cornerMeshIter {M : NMesh (m + 1)} (hE : M.RegEndsMono) :
    (k : ℕ) → (σ : Fin k → Corner) → (cornerMeshIter M k σ).RegEndsMono
  | 0, _ => hE
  | k + 1, σ => regEndsMono_famCons (regEndsMono_cornerMeshIter hE k (Fin.tail σ))

theorem hasEntrBundles_cornerMeshIter {M : NMesh (m + 1)} (hB : M.IsBundleTower)
    (hL : M.HasSingularLimits) (k : ℕ) (σ : Fin k → Corner) :
    (cornerMeshIter M k σ).HasEntrBundles :=
  hasEntrBundles_of_isBundleTower _ (isBundleTower_cornerMeshIter hB hL k σ).1
    (isBundleTower_cornerMeshIter hB hL k σ).2

variable {M : NMesh (m + 1)} (hB : M.IsBundleTower) (hL : M.HasSingularLimits)

/-- **The cell map `ETrs (𝕀^σ × M) → ETrs M`**, composed level by level. -/
def cornerCellMap : (k : ℕ) → (σ : Fin k → Corner) →
    (ETrsGen (cornerMeshIter M k σ) (hasEntrBundles_cornerMeshIter hB hL k σ)).top →o
      (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)).top
  | 0, _ => OrderHom.id
  | k + 1, σ => (cornerCellMap k (Fin.tail σ)).comp
      (famCellMap _ _ (hasEntrBundles_cornerMeshIter hB hL k (Fin.tail σ))
        (hasEntrBundles_cornerMeshIter hB hL (k + 1) σ))

/-- The labels of `ETrs M` read on `ETrs (𝕀^σ × M)` through the cell maps. -/
def cornerLab {C : Type*} [Category C]
    (L : (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)).top ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) →
    (ETrsGen (cornerMeshIter M k σ) (hasEntrBundles_cornerMeshIter hB hL k σ)).top ⥤ C
  | 0, _ => L
  | k + 1, σ => (famCellMap _ _ (hasEntrBundles_cornerMeshIter hB hL k (Fin.tail σ))
      (hasEntrBundles_cornerMeshIter hB hL (k + 1) σ)).monotone.functor ⋙ cornerLab L k (Fin.tail σ)

/-- The labels read through the composite cell map. -/
lemma cornerLab_obj {C : Type*} [Category C]
    (L : (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)).top ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) → ∀ e, (cornerLab hB hL L k σ).obj e =
      L.obj (cornerCellMap hB hL k σ e)
  | 0, _, _ => rfl
  | k + 1, σ, _ => cornerLab_obj L k (Fin.tail σ) _

/-- **`ETrs (𝕀^σ × M) ≅ 𝕋^σ × ETrs M`** (MD Term. 2.2.14, Lemma 2.3.1(1) with corners): the
entrance path truss of the iterated corner product is the corner shift of that of `M`, as
labelled snoc towers, for any labels `L` of `ETrs M` read through the cell maps. -/
theorem exists_isIso_etrsCornerMeshIter {C : Type*} [Category C]
    (L : (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)).top ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) →
    ∃ g : LSTower.Coarsening ((ETrsGen (cornerMeshIter M k σ)
        (hasEntrBundles_cornerMeshIter hB hL k σ)).toLS (cornerLab hB hL L k σ))
      ((Tower.toLS (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)) L).cornerShift k σ),
      g.IsIso
  | 0, _ => ⟨LSTower.Coarsening.id _, LSTower.Coarsening.id _, LSTower.Coarsening.eq_id _,
      LSTower.Coarsening.eq_id _⟩
  | k + 1, σ => by
    obtain ⟨g₁, hg₁⟩ := exists_isIso_etrsCornerCons (σ 0) (cornerMeshIter M k (Fin.tail σ))
      (hasEntrBundles_cornerMeshIter hB hL k (Fin.tail σ))
      (hasEntrBundles_cornerMeshIter hB hL (k + 1) σ) (cornerLab hB hL L k (Fin.tail σ))
    obtain ⟨g, hg⟩ := exists_isIso_etrsCornerMeshIter L k (Fin.tail σ)
    obtain ⟨g₂, hg₂⟩ := LSTower.exists_isIso_cornerCons_of_isIso (σ 0) hg
    exact ⟨g₁.comp g₂, hg₁.comp hg₂⟩

/-- **The supports of `𝕀^c × M` are `𝕀^c × Z`.** -/
theorem mem_cornerCons_iff (c : Corner) {n : ℕ} {M : NMesh n} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    ∀ (k : Fin (n + 1 + 1)) (v : Fin k → ℝ),
      (cornerCons c M).Mem k ((), v) ↔ v ∈ cornerSuppCons c Z k := by
  intro k
  cases k using Fin.cases with
  | zero => intro v; exact ⟨fun _ => mem_univ _, fun _ => (cornerCons c M).mem_zero _⟩
  | succ j =>
    intro v
    exact (mem_cornerCons_succ c M j v).trans (and_congr Iff.rfl (hZ j _))

/-- **The supports of `𝕀^σ × M` are `𝕀^σ × Z`.** -/
theorem mem_cornerMeshIter_iff {Z : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (m + 1 + 1)) (v : Fin j → ℝ), M.Mem j ((), v) ↔ v ∈ Z j) :
    (k : ℕ) → (σ : Fin k → Corner) → ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ),
      (cornerMeshIter M k σ).Mem j ((), v) ↔ v ∈ cornerSuppIter Z k σ j
  | 0, _ => hZ
  | k + 1, σ => mem_cornerCons_iff (σ 0) (mem_cornerMeshIter_iff hZ k (Fin.tail σ))

/-- The projection `𝕀^σ × M → M` of top total spaces. -/
def cornerTop : (k : ℕ) → (σ : Fin k → Corner) → (cornerMeshIter M k σ).TopSp → M.TopSp
  | 0, _, p => p
  | k + 1, σ, p => cornerTop k (Fin.tail σ) (famTop _ _ p)

/-- **The cell map sends the cell of a point of `𝕀^σ × M` to the cell of its projection.** -/
theorem cornerCellMap_cellOf : (k : ℕ) → (σ : Fin k → Corner) →
    (p : (cornerMeshIter M k σ).TopSp) →
    cornerCellMap hB hL k σ (cellOf _ (hasEntrBundles_cornerMeshIter hB hL k σ) p) =
      cellOf M (hasEntrBundles_of_isBundleTower M hB hL) (cornerTop k σ p)
  | 0, _, _ => rfl
  | k + 1, σ, p => by
    exact (congrArg (cornerCellMap hB hL k (Fin.tail σ)) (famCellMap_cellOf _ _ _ _ p)).trans
      (cornerCellMap_cellOf k (Fin.tail σ) _)

/-- **Flat coordinates of the projection `𝕀^σ × M → M`**: the last `m + 1` coordinates. -/
theorem topFlat_cornerTop : (k : ℕ) → (σ : Fin k → Corner) →
    (p : (cornerMeshIter M k σ).TopSp) → ∀ i : Fin (m + 1),
    (M.topFlat (cornerTop k σ p)).1.2 i =
      ((cornerMeshIter M k σ).topFlat p).1.2 ⟨k + i, by omega⟩
  | 0, _, p, i => by
    change (M.topFlat p).1.2 i = (M.topFlat p).1.2 _
    exact congrArg _ (Fin.ext (by simp))
  | k + 1, σ, p, i => by
    refine (topFlat_cornerTop k (Fin.tail σ) _ i).trans ?_
    refine (congrFun (topFlat_famTop (MeshFamily.cornerFam (σ 0))
      (cornerMeshIter M k (Fin.tail σ)) p) _).trans ?_
    simp only [Fin.tail]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_succ]; omega))

end NMesh

end FCT.Mesh

namespace FCT.Truss.LSTower

open CategoryTheory

universe u u₁ v₁

/-- **Corner shifts keep isomorphisms.** -/
theorem exists_isIso_cornerShift_of_isIso {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]
    {m : ℕ} {U U' : LSTower B (m + 1) C} (hU : ∃ g : Coarsening U U', g.IsIso) :
    (k : ℕ) → (σ : Fin k → Corner) →
      ∃ g : Coarsening (U.cornerShift k σ) (U'.cornerShift k σ), g.IsIso
  | 0, _ => hU
  | k + 1, σ => by
    obtain ⟨_, hg⟩ := exists_isIso_cornerShift_of_isIso hU k (Fin.tail σ)
    exact exists_isIso_cornerCons_of_isIso (σ 0) hg

end FCT.Truss.LSTower

namespace FCT.Mesh

namespace NMesh

open MeshTower Truss CategoryTheory

variable {m : ℕ}

/-! ### The chart onto a corner product -/

/-- **A coarsening onto `𝕋^σ × U` gives a framed chart onto `𝕀^σ × M`** (MD arXiv:2208.13758,
Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical", the chart of the proof,
for mixed meshes).  Let `M` be an `(m + 1)`-mesh bundle tower with monotone open ends whose
entrance path truss, labelled by `L`, is isomorphic to a labelled tower `U` over the point, and let
`c` be an endpoint-preserving coarsening of the entrance path truss of an `(m + k + 1)`-mesh `N`
with monotone open ends, labelled by `L'`, onto the corner shift `𝕋^σ × U`.  Then there is a
framed homeomorphism `E` of the supports of `N` onto those of `𝕀^σ × M` along which the label of
the cell of a point is the label of the cell of the projection of its image to `M`.

The model `𝕀^σ × M` realizes `𝕋^σ × U` (`exists_isIso_etrsCornerMeshIter`), so `N` and the model
coarsen onto the same truss tower (`exists_framedHomeo_of_homs`).  Neither mesh needs to be open. -/
theorem exists_framedHomeo_of_coarsening_cornerShift {C : Type*} [Category C]
    {U : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) (m + 1) C} {M : NMesh (m + 1)}
    (hB : M.IsBundleTower) (hL : M.HasSingularLimits) (hE : M.RegEndsMono)
    {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)}
    (hY : ∀ (j : Fin (m + 1 + 1)) (v : Fin j → ℝ), M.Mem j ((), v) ↔ v ∈ Y j)
    (L : (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)).top ⥤ C)
    (hU : ∃ g : LSTower.Coarsening (Tower.toLS (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)) L) U,
      g.IsIso) (k : ℕ) (σ : Fin k → Corner)
    {N : NMesh (m + k + 1)} (hBN : N.IsBundleTower) (hEN : N.RegEndsMono) (hΦN : N.HasEntrBundles)
    {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (L' : (ETrsGen N hΦN).top ⥤ C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N hΦN) L') (U.cornerShift k σ)) (hc : c.IsEP) :
    ∃ E : FramedHomeo Z (cornerSuppIter Y k σ), ∀ v,
      L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
        L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL) (cornerTop k σ
          (((cornerMeshIter M k σ).zHomeo (mem_cornerMeshIter_iff hY k σ)).symm (E.e _ v)))) := by
  set Mσ := cornerMeshIter M k σ
  have hΦσ := hasEntrBundles_cornerMeshIter hB hL k σ
  have hBσ := isBundleTower_cornerMeshIter hB hL k σ
  have hEσ := regEndsMono_cornerMeshIter hE k σ
  have hWσ := mem_cornerMeshIter_iff hY k σ
  obtain ⟨g₁, hg₁⟩ := exists_isIso_etrsCornerMeshIter hB hL L k σ
  obtain ⟨g₂, hg₂⟩ := LSTower.exists_isIso_cornerShift_of_isIso hU k σ
  obtain ⟨gi, -, -⟩ := hg₁.comp hg₂
  have hgi : gi.IsIso :=
    ⟨g₁.comp g₂, LSTower.Coarsening.eq_id _, LSTower.Coarsening.eq_id _⟩
  set f := c.comp gi
  have hf : f.IsEP := hc.comp hgi.isEP
  obtain ⟨d₁, hd₁c, hd₁e, hd₁t⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen N hΦN) (ETrsGen Mσ hΦσ).toSnoc f.toFun hf
  obtain ⟨d₂, hd₂c, hd₂e, hd₂t⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen Mσ hΦσ) (ETrsGen Mσ hΦσ).toSnoc OrderHom.id
      (LSTower.Coarsening.isEP_id ((ETrsGen Mσ hΦσ).toLS (cornerLab hB hL L k σ)))
  have hT : (ETrsGen Mσ hΦσ).toSnoc.toTower.RegEndsMono := by
    rw [Tower.toSnoc_toTower]
    exact regEndsMono_ETrsGen Mσ hEσ hΦσ
  obtain ⟨E, hE'⟩ := exists_framedHomeo_of_homs hBN (hasSingularLimits_of_regEndsMono N hBN hEN)
    hΦN hZ (regEndsMono_ETrsGen N hEN hΦN) hBσ.1 hBσ.2 hΦσ hWσ (regEndsMono_ETrsGen Mσ hEσ hΦσ)
    hT d₁ hd₁c hd₁e d₂ hd₂c hd₂e
  refine ⟨E, fun v => ?_⟩
  have h₁ : cellOf Mσ hΦσ ((Mσ.zHomeo hWσ).symm (E.e _ v)) =
      f.toFun (cellOf N hΦN ((N.zHomeo hZ).symm v)) :=
    eq_of_heq (((hd₂t _).symm.trans (heq_of_eq (hE' v))).trans (hd₁t _))
  have h₂ := CategoryTheory.Functor.congr_obj f.label (cellOf N hΦN ((N.zHomeo hZ).symm v))
  change (cornerLab hB hL L k σ).obj (f.toFun _) = L'.obj _ at h₂
  rw [← h₂, ← h₁, cornerLab_obj, cornerCellMap_cellOf]

/-- **The projection `𝕀^σ × M → M` in coordinates** is the projection `𝕀^σ × Y → Y`. -/
theorem zHomeo_cornerTop {M : NMesh (m + 1)} {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)}
    (hY : ∀ (j : Fin (m + 1 + 1)) (v : Fin j → ℝ), M.Mem j ((), v) ↔ v ∈ Y j) (k : ℕ)
    (σ : Fin k → Corner) (w : cornerSuppIter Y k σ (Fin.last (m + k + 1))) :
    M.zHomeo hY (cornerTop k σ (((cornerMeshIter M k σ).zHomeo
      (mem_cornerMeshIter_iff hY k σ)).symm w)) = cornerTailIter k σ w := by
  apply Subtype.ext
  funext i
  change (M.topFlat (cornerTop k σ _)).1.2 i = _
  rw [topFlat_cornerTop, cornerTailIter_val, topFlat_zHomeo_symm]

/-- **Compact framed conicality from a coarsening onto `𝕋^σ × U`** (MD arXiv:2208.13758,
Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical", for mixed meshes, with the
base model as a hypothesis).  In the setting of `exists_framedHomeo_of_coarsening_cornerShift`,
let the strata of `g` on the supports `Z` of `N` be read off the labels `L'` of cells, and those of
`fY` on the supports `Y` of the base model `M` off the labels `L`.  If `fY` is compact framed
conical at a point `y` alone with its label, then `g` is compact framed conical at every point
whose cell carries the label of `y`. -/
theorem compactFramedConicalAt_of_coarsening_cornerShift {C : Type*} [Category C]
    {U : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) (m + 1) C} {M : NMesh (m + 1)}
    (hB : M.IsBundleTower) (hL : M.HasSingularLimits) (hE : M.RegEndsMono)
    {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)}
    (hY : ∀ (j : Fin (m + 1 + 1)) (v : Fin j → ℝ), M.Mem j ((), v) ↔ v ∈ Y j)
    (L : (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)).top ⥤ C)
    (hU : ∃ g : LSTower.Coarsening (Tower.toLS (ETrsGen M (hasEntrBundles_of_isBundleTower M hB hL)) L) U,
      g.IsIso) (k : ℕ) (σ : Fin k → Corner)
    {N : NMesh (m + k + 1)} (hBN : N.IsBundleTower) (hEN : N.RegEndsMono) (hΦN : N.HasEntrBundles)
    {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (L' : (ETrsGen N hΦN).top ⥤ C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N hΦN) L') (U.cornerShift k σ)) (hc : c.IsEP)
    {I : Type*} (g : Z (Fin.last (m + k + 1)) → I)
    (hg : ∀ v v', g v = g v' ↔ L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
      L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v')))
    {J : Type*} (fY : Y (Fin.last (m + 1)) → J)
    (hfY : ∀ y y', fY y = fY y' ↔
      L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL) ((M.zHomeo hY).symm y)) =
        L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL) ((M.zHomeo hY).symm y')))
    (y : Y (Fin.last (m + 1))) (hy : CompactFramedConicalAt Y fY y)
    (hyo : ∀ y', L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL) ((M.zHomeo hY).symm y')) =
      L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL) ((M.zHomeo hY).symm y)) → y' = y)
    (v : Z (Fin.last (m + k + 1)))
    (hv : L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
      L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL) ((M.zHomeo hY).symm y))) :
    CompactFramedConicalAt Z g v := by
  obtain ⟨E, hE'⟩ := exists_framedHomeo_of_coarsening_cornerShift hB hL hE hY L hU k σ hBN hEN hΦN
    hZ L' c hc
  have hlab : ∀ v, L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
      L.obj (cellOf M (hasEntrBundles_of_isBundleTower M hB hL)
        ((M.zHomeo hY).symm (cornerTailIter k σ (E.e _ v)))) := fun v => by
    rw [hE' v, ← zHomeo_cornerTop hY k σ, Homeomorph.symm_apply_apply]
  have hfg : ∀ v v', g v = g v' ↔
      cornerStratIter fY k σ (E.e _ v) = cornerStratIter fY k σ (E.e _ v') := fun v v' => by
    rw [hg, hlab, hlab]
    exact (hfY _ _).symm
  refine (compactFramedConicalAt_iff (projClosed_of_mem hZ) E hfg v).1 ?_
  refine hy.cornerIter k σ _ (hyo _ ?_)
  rw [← hlab]
  exact hv

end NMesh

end FCT.Mesh
