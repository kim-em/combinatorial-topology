module

public import FCT.ManifoldDiagram.ConeModel

/-!
# Classifying meshes are conical at their point cells (MD arXiv:2208.13758, Thm. 2.3.3)

The classifying mesh of a truss tower (DD arXiv:2112.14700, Def 4.115, `CMshGenAux`) is piecewise
linear: its top total space has a partial cellular model `Φ` in the realization `|Δ D|` of a
finite poset, and its flat coordinates are linear in barycentric coordinates,
`z ↦ Σ_d Φ(z)_d • H d` (**`exists_linModel`**, by induction on the levels: the new coordinate of a
level is the height `Σ_e x_e h(e)` of the realization of the completed stage).

So near the vertex `t` of a point cell, the open star of `t` in `|Δ D|` is star-shaped in flat
coordinates, and the straight-line contraction towards `t` keeps least vertices, hence cells
(`exists_contract`).  With the star-shaped criterion `framedConicalAt_of_star` this gives framed
conicality at point cells that are alone in their stratum among the cells below them
(**`framedConicalAt_CMsh_vertex`**).

Transporting along the framed homeomorphism between an open mesh and the classifying mesh of its
entrance path truss (`exists_framedHomeo_of_etrsIso`, DD Thm 5.4) gives the comparison for all
open meshes:

* **`NMesh.framedConicalAt_of_pointCell`**: let `M` be an open `n`-mesh refining `f`, and `z` a
  point whose cell is the single point `z`.  If no cell below the cell of `z` (in its open star)
  carries the stratum of `z`, then `f` is framed conical at `z`.  This is MD Thm. 2.3.3,
  "combinatorially conical ⇒ framed conical", at point cells, for all `n` (the cell is singular
  at every level, so the cube factor is trivial, and the apex is its own stratum in the labelled
  local brace).
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Geometry FCT.Truss FCT.Truss.Bundle TauCeti.AbstractSimplicialComplex

namespace FCT.Mesh

universe u v w

/-! ### Barycentric arithmetic -/

section Bary

variable {D : Type*} [PartialOrder D]

lemma coords_vertex' [DecidableEq D] (t d : D) :
    coords (AbstractSimplicialComplex.vertex (orderComplex D) t) d = if d = t then 1 else 0 := by
  change (AbstractSimplicialComplex.vertex (orderComplex D) t).val d = _
  rw [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]

lemma coords_eq_zero_of_notMem {x : OrdReal D} {d : D} (h : d ∉ x.val.support) : coords x d = 0 :=
  Finsupp.notMem_support_iff.1 h

/-- **The straight-line contraction towards a vertex of the support** keeps the support. -/
lemma exists_contract [DecidableEq D] (x : OrdReal D) {t : D} (ht : t ∈ x.val.support) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∃ y : OrdReal D, (∀ d, coords y d = l * coords x d + (1 - l) * (if d = t then 1 else 0)) ∧
      y.val.support = x.val.support := by
  classical
  set K := orderComplex D
  let yv : D →₀ ℝ := l • x.val + (1 - l) • Finsupp.single t 1
  have hval : ∀ d, yv d = l * coords x d + (1 - l) * (if d = t then 1 else 0) := fun d => by
    simp only [yv, add_apply, smul_apply, smul_eq_mul, Finsupp.single_apply, coords]
  have hmem : yv ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space := by
    refine AbstractSimplicialComplex.mem_realization_iff.2
      ⟨x.val.support, AbstractSimplicialComplex.support_mem K x, ?_⟩
    have hx := AbstractSimplicialComplex.mem_convexHull_carrier K x
    simp only [AbstractSimplicialComplex.carrier_val, Finset.coe_image] at hx ⊢
    exact convex_convexHull ℝ _ hx (subset_convexHull ℝ _ ⟨t, ht, rfl⟩) hl0.le (by linarith)
      (by ring)
  refine ⟨⟨yv, hmem⟩, fun d => hval d, ?_⟩
  ext d
  change d ∈ yv.support ↔ _
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  change yv d ≠ 0 ↔ coords x d ≠ 0
  rw [hval]
  have hnn : 0 ≤ coords x d := AbstractSimplicialComplex.Realization.nonneg K x d
  by_cases hd : d = t
  · subst hd
    have hpos : 0 < coords x d := lt_of_le_of_ne hnn (Ne.symm (Finsupp.mem_support_iff.1 ht))
    simp only [↓reduceIte, mul_one]
    constructor
    · intro _; exact hpos.ne'
    · intro _
      have : 0 ≤ 1 - l := by linarith
      positivity
  · simp only [hd, ↓reduceIte, mul_zero, add_zero, ne_eq, mul_eq_zero, hl0.ne', false_or]

lemma leastVertex_eq_of_support_eq {x y : OrdReal D} (h : y.val.support = x.val.support) :
    OrdReal.leastVertex y = OrdReal.leastVertex x := by
  refine OrdReal.eq_leastVertex x ?_ fun q hq => ?_
  · rw [← h]; exact OrdReal.leastVertex_mem y
  · rw [← h] at hq; exact OrdReal.leastVertex_le y hq

/-- Heights of images, as a sum over all elements. -/
lemma height_map_eq_sum {E : Type*} [PartialOrder E] [Fintype D] [DecidableEq E] (π : D →o E)
    (h : E → ℝ) (x : OrdReal D) :
    Bundle.height h (OrdReal.map π x) = ∑ d, coords x d * h (π d) := by
  classical
  unfold Bundle.height
  rw [OrdReal.support_map]
  simp_rw [OrdReal.coords_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.subset_univ x.val.support) fun d _ hd => by
    rw [coords_eq_zero_of_notMem hd, zero_mul]]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single (π d)]
  · simp only [↓reduceIte]
  · intro e _ he
    simp only [Ne.symm he, ↓reduceIte, zero_mul]
  · intro he
    exact absurd (Finset.mem_image_of_mem _ hd) he

end Bary

/-! ### Classifying meshes are linear in barycentric coordinates -/

open MeshTower MeshFamily

/-- **The flat coordinates of a classifying mesh are linear in barycentric coordinates**: its
top total space has a partial cellular model `Φ` in some `|Δ D|`, over a monotone map `π` to the
cellular model of the base, and the flat coordinates of `z` are `Σ_d Φ(z)_d • H d`. -/
theorem exists_linModel : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) → {C : Type w} →
    [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) → (r : C →o B) →
    (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] → {S : Type v} →
    {τ : X → S} → (M : PCellModel τ C (range i)) →
    ∃ (D : Type w) (_ : PartialOrder D) (_ : Fintype D) (_ : DecidableEq D) (A : Set D)
      (Φ : PCellModel (CMshGenAux T i r hri M).topStrat D A) (π : D →o C) (H : D → Fin n → ℝ),
      ∀ z, M.φ ((CMshGenAux T i r hri M).topFlat z).1.1 = OrdReal.map π (Φ.φ z) ∧
        ((CMshGenAux T i r hri M).topFlat z).1.2 = ∑ d, coords (Φ.φ z) d • H d
  | 0, _, _, C, _, _, _, i, _, _, _, _, _, _, M =>
    ⟨C, inferInstance, inferInstance, inferInstance, range i, M, OrderHom.id, 0, fun _ =>
      ⟨by rw [OrdReal.map_id]; rfl, funext fun j => j.elim0⟩⟩
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    obtain ⟨D, _, _, _, A, Φ, π, H, hΦ⟩ := exists_linModel t (p.stageIncl r i hri) (p.stageRetr r)
      (stageRetr_stageIncl p hri) (stageModel p r hri M)
    refine ⟨D, inferInstance, inferInstance, inferInstance, A, Φ, (p.stage r).proj.comp π,
      fun d => Fin.cons ((p.stage r).fh (π d)) (H d), fun z => ?_⟩
    obtain ⟨h₁, h₂⟩ := hΦ z
    have hx : (stageModel p r hri M).φ = genPt (p.stage r) M (range (p.stageIncl r i hri))
        (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri) := rfl
    rw [hx] at h₁
    set x₁ := ((CMshGenAux t (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
      (stageModel p r hri M)).topFlat z).1.1 with hx₁
    have e : ((CMshGenAux (n := _ + 1) ⟨_, p, t⟩ i r hri M).topFlat z).1 =
        (x₁.1.1, Fin.cons x₁.1.2 ((CMshGenAux t (p.stageIncl r i hri) (p.stageRetr r)
          (stageRetr_stageIncl p hri) (stageModel p r hri M)).topFlat z).1.2) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · change M.φ x₁.1.1 = _
      rw [φ_eq_map x₁, h₁, OrdReal.map_comp]
      rfl
    · rw [snd_eq_height x₁, h₁, height_map_eq_sum, h₂]
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · simp only [Fin.cons_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Conicality at a point cell of a linear mesh -/

namespace NMesh

variable {n : ℕ}

/-- **The open star of a point cell of a linear mesh is star-shaped, with cells kept by the
contraction** (the conical structure of a classifying mesh at a vertex).  Let the top total space
of an open `n`-mesh `N` have a partial cellular model `Φ` in `|Δ D|` with flat coordinates
`Σ_d Φ(z)_d • H d`, and let the cell of `w₀` be the single point `w₀`.  Then there is an open
neighbourhood `V` of the flat coordinates `c` of `w₀` (the open star of the vertex of `w₀`), made of
points of cells below the cell of `w₀`, such that the contraction `c + l • (v - c)`, `0 < l ≤ 1`,
stays in `V` and keeps the cell. -/
theorem exists_starRegion_of_linModel (N : NMesh n) (hO : N.IsOpenTower) {D : Type*}
    [PartialOrder D] [Fintype D] [DecidableEq D] {A : Set D} (Φ : PCellModel N.topStrat D A)
    (H : D → Fin n → ℝ) (hlin : ∀ z, (N.topFlat z).1.2 = ∑ d, coords (Φ.φ z) d • H d)
    {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k)
    (w₀ : N.TopSp) (hpt : ∀ w, FPos.of N.topStrat w = FPos.of N.topStrat w₀ → w = w₀) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ (N.zHomeo hW w₀).1 ∈ V ∧
      (∀ v ∈ V, ∃ w, (N.zHomeo hW w).1 = v ∧ FPos.of N.topStrat w ≤ FPos.of N.topStrat w₀) ∧
      ∀ w, (N.zHomeo hW w).1 ∈ V → ∀ l : ℝ, 0 < l → l ≤ 1 →
        ∃ w', (N.zHomeo hW w').1 =
            (N.zHomeo hW w₀).1 + l • ((N.zHomeo hW w).1 - (N.zHomeo hW w₀).1) ∧
          (N.zHomeo hW w').1 ∈ V ∧ FPos.of N.topStrat w' = FPos.of N.topStrat w := by
  classical
  set t := OrdReal.leastVertex (Φ.φ w₀) with ht
  have htA : t ∈ A := Φ.leastVertex_mem w₀
  -- the point cell is the vertex `t`
  have hφ₀ : Φ.φ w₀ = AbstractSimplicialComplex.vertex (orderComplex D) t := by
    have h₁ : FPos.of N.topStrat (Φ.pt htA) = FPos.of N.topStrat w₀ :=
      Subtype.ext ((Φ.label_pt htA).trans ((congrArg Φ.ι ht).trans (Φ.label w₀).symm))
    rw [← hpt _ h₁, Φ.φ_pt htA]
  let fl : N.TopSp → Fin n → ℝ := fun w => (N.zHomeo hW w).1
  have hfl : ∀ w, fl w = ∑ d, coords (Φ.φ w) d • H d := hlin
  have hc : fl w₀ = H t := by
    rw [hfl, hφ₀]
    simp only [coords_vertex', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  -- the open star of `t`
  let O : Set N.TopSp := Φ.φ ⁻¹' {x | 0 < coords x t}
  have hOo : IsOpen O := (isOpen_lt continuous_const
    ((continuous_apply t).comp OrdReal.continuous_coords)).preimage Φ.isEmbedding.continuous
  have hsupp : ∀ w ∈ O, t ∈ (Φ.φ w).val.support := fun w hw =>
    Finsupp.mem_support_iff.2 (ne_of_gt hw)
  have hw₀O : w₀ ∈ O := by
    change 0 < coords (Φ.φ w₀) t
    rw [hφ₀, coords_vertex']
    simp only [↓reduceIte, zero_lt_one]
  let V : Set (Fin n → ℝ) := Subtype.val '' ((N.zHomeo hW).symm ⁻¹' O)
  have hV : ∀ v, v ∈ V ↔ ∃ w ∈ O, fl w = v := by
    intro v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, congrArg Subtype.val ((N.zHomeo hW).apply_symm_apply u)⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨N.zHomeo hW w, ?_, rfl⟩
      change (N.zHomeo hW).symm (N.zHomeo hW w) ∈ O
      rwa [Homeomorph.symm_apply_apply]
  have hVO : ∀ w, fl w ∈ V → w ∈ O := fun w hw => by
    obtain ⟨w', hw', he⟩ := (hV _).1 hw
    rwa [← (N.zHomeo hW).injective (Subtype.ext he)]
  have hVo : IsOpen V := (isOpen_supp_last N hO hW).isOpenMap_subtypeVal _
    (hOo.preimage (N.zHomeo hW).symm.continuous)
  have hcell : ∀ w, (Φ.fposIso (FPos.of N.topStrat w) : D) = OrdReal.leastVertex (Φ.φ w) :=
    fun w => Φ.cell_eq (Φ.leastVertex_mem w) (Φ.label w).symm
  refine ⟨V, hVo, (hV _).2 ⟨w₀, hw₀O, rfl⟩, fun v hv => ?_, fun w hw l hl0 hl1 => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (hV v).1 hv
    refine ⟨w, rfl, ?_⟩
    rw [← Φ.fposIso.le_iff_le, ← Subtype.coe_le_coe, hcell, hcell, ← ht]
    exact OrdReal.leastVertex_le _ (hsupp w hw)
  · have hwO := hVO w hw
    obtain ⟨y, hy, hys⟩ := exists_contract (Φ.φ w) (hsupp w hwO) hl0 hl1
    have hyA : y ∈ range Φ.φ := by
      rw [Φ.range_eq, mem_cellsOf, leastVertex_eq_of_support_eq hys]
      exact Φ.leastVertex_mem w
    obtain ⟨w', hw'⟩ := hyA
    have hfl' : fl w' = fl w₀ + l • (fl w - fl w₀) := by
      rw [hfl, hw', hc, hfl]
      simp only [hy, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hw'O : w' ∈ O := by
      change 0 < coords (Φ.φ w') t
      rw [hw', hy]
      have hpos : 0 < coords (Φ.φ w) t := hwO
      simp only [↓reduceIte, mul_one]
      nlinarith
    have hlab : FPos.of N.topStrat w' = FPos.of N.topStrat w := Subtype.ext (by
      change N.topStrat w' = N.topStrat w
      rw [Φ.label, Φ.label, hw', leastVertex_eq_of_support_eq hys])
    exact ⟨w', hfl', (hV _).2 ⟨w', hw'O, rfl⟩, hlab⟩

/-- **A mesh that is linear in barycentric coordinates is framed conical at a point cell alone in
its stratum below it.**  Let the top total space of an open `n`-mesh `N` have a partial cellular
model `Φ` in `|Δ D|` with flat coordinates `Σ_d Φ(z)_d • H d`, let `g` be constant on the cells of
`N`, and let the cell of `w₀` be the single point `w₀`, with no cell below it in the stratum of
`w₀`.  Then `g` is framed conical at `w₀`: the open star of the vertex of `w₀` is star-shaped in
flat coordinates, and the contraction towards the vertex keeps cells
(`exists_starRegion_of_linModel`). -/
theorem framedConicalAt_of_linModel (N : NMesh n) (hO : N.IsOpenTower) {D : Type*}
    [PartialOrder D] [Fintype D] [DecidableEq D] {A : Set D} (Φ : PCellModel N.topStrat D A)
    (H : D → Fin n → ℝ) (hlin : ∀ z, (N.topFlat z).1.2 = ∑ d, coords (Φ.φ z) d • H d)
    {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) {I : Type*}
    (g : W (Fin.last n) → I)
    (hg : ∀ w w', FPos.of N.topStrat w = FPos.of N.topStrat w' →
      g (N.zHomeo hW w) = g (N.zHomeo hW w'))
    (w₀ : N.TopSp) (hpt : ∀ w, FPos.of N.topStrat w = FPos.of N.topStrat w₀ → w = w₀)
    (hown : ∀ w, FPos.of N.topStrat w ≤ FPos.of N.topStrat w₀ →
      g (N.zHomeo hW w) = g (N.zHomeo hW w₀) → FPos.of N.topStrat w = FPos.of N.topStrat w₀) :
    FramedConicalAt W g (N.zHomeo hW w₀) := by
  classical
  obtain ⟨V, hVo, hcV, hVw, hray⟩ := exists_starRegion_of_linModel N hO Φ H hlin hW w₀ hpt
  let fl : N.TopSp → Fin n → ℝ := fun w => (N.zHomeo hW w).1
  have hflinj : ∀ w w', fl w = fl w' → w = w' := fun w w' h =>
    (N.zHomeo hW).injective (Subtype.ext h)
  let F : (Fin n → ℝ) → I := fun v => if h : v ∈ W (Fin.last n) then g ⟨v, h⟩ else g (N.zHomeo hW w₀)
  have hFfl : ∀ w, F (fl w) = g (N.zHomeo hW w) := fun w => by
    simp only [F, fl, (N.zHomeo hW w).2, ↓reduceDIte]
  refine framedConicalAt_of_star (projClosed_of_mem hW) (isOpen_supp_last N hO hW) _
    (N.zHomeo hW w₀).2 V hVo hcV ?_ F ?_ ?_ ?_
  · intro v hv
    obtain ⟨w, rfl, -⟩ := hVw v hv
    exact (N.zHomeo hW w).2
  · intro w _
    simp only [F, w.2, ↓reduceDIte]
  · intro v hv l hl0 hl1
    obtain ⟨w, rfl, -⟩ := hVw v hv
    obtain ⟨w', hw', hw'V, hlab⟩ := hray w hv l hl0 hl1
    change fl w' = fl w₀ + l • (fl w - fl w₀) at hw'
    change fl w₀ + l • (fl w - fl w₀) ∈ V ∧ F (fl w₀ + l • (fl w - fl w₀)) = F (fl w)
    rw [← hw']
    exact ⟨hw'V, by rw [hFfl, hFfl, hg _ _ hlab]⟩
  · intro v hv hFv
    obtain ⟨w, rfl, hle⟩ := hVw v hv
    change F (fl w) = F (fl w₀) at hFv
    rw [hFfl, hFfl] at hFv
    change fl w = fl w₀
    rw [hpt w (hown w hle hFv)]

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

open MeshTower in
/-- **Framed conicality at point cells** (MD arXiv:2208.13758, Thm. 2.3.3, "combinatorially
conical ⇒ framed conical", at cells singular at every level).  Let `M` be an open `n`-mesh
refining `f`, and let the cell of `z` be the single point `z`.  If every cell below the cell of `z`
(in its open star) carrying the stratum of `z` is the cell of `z`, then `f` is framed conical at
`z`.

The open mesh `M` and the classifying mesh of its entrance path truss are framed homeomorphic,
carrying cells to cells (`exists_framedHomeo_of_etrsIso`, DD arXiv:2112.14700 Thm 5.4), and the
classifying mesh is linear in barycentric coordinates (`exists_linModel`), so conical at its
vertices (`framedConicalAt_of_linModel`). -/
theorem framedConicalAt_of_pointCell (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (z : M.TopSp) (hpt : ∀ w, FPos.of M.topStrat w = FPos.of M.topStrat z → w = z)
    (hown : ∀ w, FPos.of M.topStrat w ≤ FPos.of M.topStrat z →
      f (M.zHomeo hR.supp w) = f (M.zHomeo hR.supp z) →
        FPos.of M.topStrat w = FPos.of M.topStrat z) :
    FramedConicalAt Z f (M.zHomeo hR.supp z) := by
  set hΦ := M.hasEntrBundlesOpen hO
  set T := ETrsGen M hΦ
  have hT : T.IsOpen := isOpen_ETrsGen M hO hΦ
  set N : NMesh n := CMshGenAux T ptI ptR ptR_ptI ptPCell
  have hON : N.IsOpenTower := isOpenTower_CMshGenAux T hT ptI ptR ptR_ptI ptPCell
  have hΦN : N.HasEntrBundles := hasEntrBundles_CMshGenAux T ptI ptR ptR_ptI ptPCell
  set W : ∀ k : Fin (n + 1), Set (Fin k → ℝ) := fun k => {v | N.Mem k ((), v)}
  have hW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k := fun _ _ => Iff.rfl
  let J : Tower.Iso (ETrsGen M hΦ) (ETrsGen N hΦN) (OrderIso.refl _) :=
    (etrsCMshGenAuxIso T ptI ptR ptR_ptI ptPCell).symm.cast
      (DFunLike.ext _ _ fun _ => fpos_pointStrat_subsingleton _ _)
  obtain ⟨E, hE⟩ := exists_framedHomeo_of_etrsIso M N hO hON hR.supp hW hΦ hΦN J
  let θ : FPos M.topStrat ≃o FPos N.topStrat :=
    (topIso M hΦ).symm.trans (J.topIso.trans (topIso N hΦN))
  let ψ : M.TopSp ≃ₜ N.TopSp := (M.zHomeo hR.supp).trans ((E.e _).trans (N.zHomeo hW).symm)
  have hψ : ∀ u, FPos.of N.topStrat (ψ u) = θ (FPos.of M.topStrat u) := fun u => by
    have h := hE (M.zHomeo hR.supp u)
    rw [Homeomorph.symm_apply_apply] at h
    exact h
  let g : W (Fin.last n) → I := fun u => f ((E.e _).symm u)
  have hzψ : ∀ u, N.zHomeo hW (ψ u) = E.e _ (M.zHomeo hR.supp u) := fun u =>
    (N.zHomeo hW).apply_symm_apply _
  have hgψ : ∀ u, g (N.zHomeo hW (ψ u)) = f (M.zHomeo hR.supp u) := fun u => by
    simp only [g, hzψ, Homeomorph.symm_apply_apply]
  have hcellψ : ∀ u u', FPos.of N.topStrat (ψ u) = FPos.of N.topStrat (ψ u') ↔
      FPos.of M.topStrat u = FPos.of M.topStrat u' := fun u u' => by
    rw [hψ, hψ, θ.injective.eq_iff]
  obtain ⟨D, _, _, _, A, Φ, _π, H, hlin⟩ := exists_linModel T ptI ptR ptR_ptI ptPCell
  have h := framedConicalAt_of_linModel N hON Φ H (fun w => (hlin w).2) hW g
    (fun w w' hww' => by
      rw [← ψ.apply_symm_apply w, ← ψ.apply_symm_apply w'] at hww' ⊢
      rw [hgψ, hgψ]
      exact hR.strat _ _ (congrArg Subtype.val ((hcellψ _ _).1 hww')))
    (ψ z)
    (fun w hw => by
      rw [← ψ.apply_symm_apply w] at hw ⊢
      rw [hpt _ ((hcellψ _ _).1 hw)])
    (fun w hle hg' => by
      rw [← ψ.apply_symm_apply w] at hle hg' ⊢
      rw [hgψ, hgψ] at hg'
      rw [hψ, hψ, θ.le_iff_le] at hle
      exact (hcellψ _ _).2 (hown _ hle hg'))
  rw [hzψ] at h
  refine (framedConicalAt_iff (projClosed_of_mem hR.supp) E (g := g) (fun z z' => ?_) _).1 h
  simp only [g, Homeomorph.symm_apply_apply]

end NMesh

end FCT.Mesh
