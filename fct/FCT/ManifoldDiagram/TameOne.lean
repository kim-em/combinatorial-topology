module

public import FCT.ManifoldDiagram.TameStar
public import FCT.ManifoldDiagram.FramedConicalOne

/-!
# Tame star charts in dimensions zero and one

MD arXiv:2208.13758, Obs. 2.3.2 (the classifying mesh of a local brace is a framed neighbourhood
of the cell), in the tame form `HasTameStarCharts` of `TameStar`, for `n = 1`; with it, Thm. 2.3.3
(open case) for `n = 1`.

* `exists_lowerEmb_of_stageSetoid`: if the stage strata of an open mesh `N` on `W` are the images
  of those of an open mesh `M` on `Z` under a framed homeomorphism `E : Z ≅ W`, then
  `ETrsGen N ↪ ETrsGen M` is a lower embedding (over the identity of the point) tracking cells
  along `E⁻¹`. Used with `exists_pushTower` to move a mesh onto a cube.
* `plFramedHomeo`: the piecewise linear framed homeomorphism of an open interval `(lo, hi)` onto
  `(-1, 1)` sending a chosen point `y₀` to `0`.
* `isEntrAntisymm_of_rank`: an entrance order is antisymmetric if a rank function drops strictly
  along closure relations between distinct strata.
* `tameFramedConicalAt_mk1`: in an open `1`-mesh whose entrance path poset has the stratum of
  `w₀` as top element, framed conicality at `w₀` gives tame framed conicality at `w₀`. If `f` is
  constant the chart is the cube `𝕀¹` (`k = 1`); otherwise `w₀` is a singular point with
  different labels on both sides (by `framedConicalAt_one_iff`), and the chart is the cone
  `cone(S⁰)` on two points, labelled by the sign (`k = 0`, `m = 1`).
* `hasTameStarCharts_one`: `HasTameStarCharts 1`, via the shrunk star at the point.
* `IsNormalizedOf.isCombMDiag_iff_one`: for `n = 1`, combinatorial manifold diagrams are exactly
  the everywhere tame framed conical stratifications.
* `tameFramedConicalAt_zero`, `hasTameStarCharts_zero`, `IsNormalizedOf.isCombMDiag_iff_zero`: the
  same in dimension zero, where every point is tame framed conical with the point chart.
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss

universe u

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Pushing a mesh along a framed homeomorphism keeps its entrance path truss**: if the stage
strata of `N` (support `W`) are the images of those of `M` (support `Z`) under a framed
homeomorphism `E : Z ≅ W`, then `ETrs N` is a lower subtower of `ETrs M` (in fact isomorphic),
carrying the cell of every point `w` to the cell of `E⁻¹ w`. -/
theorem exists_lowerEmb_of_stageSetoid {M N : NMesh n} (hOM : M.IsOpenTower)
    (hON : N.IsOpenTower) (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k)
    (E : FramedHomeo Z W)
    (hs : ∀ k : Fin (n + 1),
      N.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k))) :
    ∃ φ : (ETrsGen N (N.hasEntrBundlesOpen hON)).top →o
        (ETrsGen M (M.hasEntrBundlesOpen hOM)).top,
      (ETrsGen N (N.hasEntrBundlesOpen hON)).toSnoc.IsLowerEmbOver
        (ETrsGen M (M.hasEntrBundlesOpen hOM)).toSnoc OrderHom.id φ ∧
      ∀ w : W (Fin.last n), φ (cellOf N _ ((N.zHomeo hN).symm w)) =
        cellOf M _ ((M.zHomeo hM).symm ((E.e _).symm w)) := by
  have hZ := projClosed_of_mem hM
  have hrel := rel_of_stageSetoid_eq E hM hN hs
  let Φ := E.stageMap hM hN fun k z z' h ↦ by
    rw [hrel]; simpa only [Homeomorph.symm_apply_apply] using h
  let Φ' := (E.symm hZ).stageMap hN hM fun k w w' h ↦ (hrel k w w').1 h
  set hΦM := M.hasEntrBundlesOpen hOM
  set hΦN := N.hasEntrBundlesOpen hON
  have he₁ := NMesh.isEPC_etrsGenMap hΦM hΦN _ (isCoarsening_homOfStage Φ)
  have he₂ := NMesh.isEPC_etrsGenMap hΦN hΦM _ (isCoarsening_homOfStage Φ')
  have hp : ∀ p, (homOfStage Φ).topMap.toFun p = (N.zHomeo hN).symm (E.e _ (M.zHomeo hM p)) :=
    fun p ↦ by
      apply (N.zHomeo hN).injective
      rw [Homeomorph.apply_symm_apply]
      change N.supHomeo hN (N.topFlat _) = _
      rw [topFlat_topMap_homOfStage]
      rfl
  have hq : ∀ q, (homOfStage Φ').topMap.toFun q =
      (M.zHomeo hM).symm ((E.e _).symm (N.zHomeo hN q)) := fun q ↦ by
    apply (M.zHomeo hM).injective
    rw [Homeomorph.apply_symm_apply]
    change M.supHomeo hM (M.topFlat _) = _
    rw [topFlat_topMap_homOfStage]
    rfl
  have hcell : ∀ {m : NMesh n} (hm : m.HasEntrBundles) (x : (ETrsGen m hm).top),
      ∃ p, x = cellOf m hm p := fun hm x ↦
    ⟨(topIso _ hm x).rep, by
      unfold cellOf
      rw [FPos.of_rep, OrderIso.symm_apply_apply]⟩
  set φ := (ETrsGen.map hΦN hΦM (homOfStage Φ')).top
  set ψ := (ETrsGen.map hΦM hΦN (homOfStage Φ)).top
  have hφ : ∀ q, φ (cellOf N hΦN q) = cellOf M hΦM ((M.zHomeo hM).symm ((E.e _).symm
      (N.zHomeo hN q))) := fun q ↦ by
    rw [← hq]
    exact map_top_cellOf hΦN hΦM _ q
  have hψ : ∀ p, ψ (cellOf M hΦM p) = cellOf N hΦN ((N.zHomeo hN).symm (E.e _
      (M.zHomeo hM p))) := fun p ↦ by
    rw [← hp]
    exact map_top_cellOf hΦM hΦN _ p
  refine ⟨φ, STower.IsCoarsening.isLowerEmbOver
    (Tower.Hom.isEPCoarsening_toSnoc _ he₂.1 he₂.2).isCoarsening
    (Tower.Hom.isEPCoarsening_toSnoc _ he₁.1 he₁.2).isCoarsening (fun x ↦ ?_) (fun y ↦ ?_),
    fun w ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := hcell hΦN x
    refine (congrArg ψ (hφ q)).trans ((hψ _).trans ?_)
    simp only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · obtain ⟨p, rfl⟩ := hcell hΦM y
    refine (congrArg φ (hψ p)).trans ((hφ _).trans ?_)
    simp only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · rw [hφ, Homeomorph.apply_symm_apply]


/-! ### Helpers -/

/-- **A rank decreasing along closure adjacencies makes the entrance path order antisymmetric.** -/
theorem isEntrAntisymm_of_rank {X J : Type*} [TopologicalSpace X] {τ : X → J} (ρ : J → ℕ)
    (h : ∀ r s, ClosureMeets τ r s → r = s ∨ ρ s < ρ r) : IsEntrAntisymm τ := by
  have key : ∀ r s, Entr τ r s → r = s ∨ ρ s < ρ r := by
    intro r s hrs
    induction hrs with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | h₁ <;> rcases h _ _ hbc with rfl | h₂
      · exact Or.inl rfl
      · exact Or.inr h₂
      · exact Or.inr h₁
      · exact Or.inr (h₂.trans h₁)
  intro r s h₁ h₂
  rcases key r s h₁ with e | e
  · exact e
  rcases key s r h₂ with e' | e'
  · exact e'.symm
  · exact absurd (e.trans e') (lt_irrefl _)

/-- **A framed homeomorphism from the cube is a framed embedding.** -/
def FramedEmb.ofFramedHomeo (E : FramedHomeo (cubes n) W) : FramedEmb W where
  φ k := E.e k
  framed k hk p := E.framed k hk p (init_mem_openCube p.2)
  isOpenEmbedding := (E.e _).isOpenEmbedding

/-! ### The piecewise linear chart of an interval at a point -/

/-- The piecewise linear map `(lo, hi) → (-1, 1)`, linear on either side of `y₀ ↦ 0`. -/
def plTo (lo y₀ hi y : ℝ) : ℝ := min (y - y₀) 0 / (y₀ - lo) + max (y - y₀) 0 / (hi - y₀)

/-- Its inverse. -/
def plFrom (lo y₀ hi t : ℝ) : ℝ := y₀ + (y₀ - lo) * min t 0 + (hi - y₀) * max t 0

section PL

variable {lo y₀ hi : ℝ} (h₁ : lo < y₀) (h₂ : y₀ < hi)

omit h₁ h₂ in
lemma plTo_of_le {y : ℝ} (hy : y ≤ y₀) : plTo lo y₀ hi y = (y - y₀) / (y₀ - lo) := by
  rw [plTo, min_eq_left (by linarith), max_eq_right (by linarith), zero_div, add_zero]

omit h₁ h₂ in
lemma plTo_of_ge {y : ℝ} (hy : y₀ ≤ y) : plTo lo y₀ hi y = (y - y₀) / (hi - y₀) := by
  rw [plTo, min_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_add]

omit h₁ h₂ in
lemma plFrom_of_le {t : ℝ} (ht : t ≤ 0) : plFrom lo y₀ hi t = y₀ + (y₀ - lo) * t := by
  rw [plFrom, min_eq_left ht, max_eq_right ht, mul_zero, add_zero]

omit h₁ h₂ in
lemma plFrom_of_ge {t : ℝ} (ht : 0 ≤ t) : plFrom lo y₀ hi t = y₀ + (hi - y₀) * t := by
  rw [plFrom, min_eq_right ht, max_eq_left ht, mul_zero, add_zero]

include h₁ h₂

lemma plFrom_plTo (y : ℝ) : plFrom lo y₀ hi (plTo lo y₀ hi y) = y := by
  have a : 0 < y₀ - lo := by linarith
  have b : 0 < hi - y₀ := by linarith
  rcases le_total y y₀ with hy | hy
  · rw [plTo_of_le hy, plFrom_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) a.le)]
    field_simp
    ring
  · rw [plTo_of_ge hy, plFrom_of_ge (div_nonneg (by linarith) b.le)]
    field_simp
    ring

lemma plTo_plFrom (t : ℝ) : plTo lo y₀ hi (plFrom lo y₀ hi t) = t := by
  have a : 0 < y₀ - lo := by linarith
  have b : 0 < hi - y₀ := by linarith
  rcases le_total t 0 with ht | ht
  · rw [plFrom_of_le ht, plTo_of_le (by nlinarith)]
    field_simp
    ring
  · rw [plFrom_of_ge ht, plTo_of_ge (by nlinarith)]
    field_simp
    ring

lemma plTo_strictMono : StrictMono (plTo lo y₀ hi) := by
  have a : 0 < y₀ - lo := by linarith
  have b : 0 < hi - y₀ := by linarith
  intro y y' hyy
  rcases le_total y' y₀ with hy' | hy'
  · rw [plTo_of_le (hyy.le.trans hy'), plTo_of_le hy']
    exact div_lt_div_of_pos_right (by linarith) a
  rcases le_total y y₀ with hy | hy
  · rw [plTo_of_le hy, plTo_of_ge hy']
    rcases lt_or_eq_of_le hy with hlt | rfl
    · exact (div_neg_of_neg_of_pos (by linarith) a).trans_le (div_nonneg (by linarith) b.le)
    · rw [sub_self, zero_div]
      exact div_pos (by linarith) b
  · rw [plTo_of_ge hy, plTo_of_ge hy']
    exact div_lt_div_of_pos_right (by linarith) b

omit h₁ h₂ in
lemma plTo_self : plTo lo y₀ hi y₀ = 0 := by
  rw [plTo_of_le le_rfl, sub_self, zero_div]

lemma mem_Ioo_plTo {y : ℝ} (hy : y ∈ Ioo lo hi) : plTo lo y₀ hi y ∈ Ioo (-1 : ℝ) 1 := by
  have a : 0 < y₀ - lo := by linarith
  have b : 0 < hi - y₀ := by linarith
  rcases le_total y y₀ with h | h
  · rw [plTo_of_le h]
    refine ⟨?_, (div_nonpos_of_nonpos_of_nonneg (by linarith) a.le).trans_lt one_pos⟩
    rw [lt_div_iff₀ a]
    linarith [hy.1]
  · rw [plTo_of_ge h]
    refine ⟨(neg_one_lt_zero).trans_le (div_nonneg (by linarith) b.le), ?_⟩
    rw [div_lt_one b]
    linarith [hy.2]

lemma mem_Ioo_plFrom {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : plFrom lo y₀ hi t ∈ Ioo lo hi := by
  have a : 0 < y₀ - lo := by linarith
  have b : 0 < hi - y₀ := by linarith
  rcases le_total t 0 with h | h
  · rw [plFrom_of_le h]
    constructor <;> nlinarith [ht.1]
  · rw [plFrom_of_ge h]
    constructor <;> nlinarith [ht.2]

lemma plFrom_lt_iff {t : ℝ} : plFrom lo y₀ hi t < y₀ ↔ t < 0 := by
  rw [← plTo_self, ← (plTo_strictMono h₁ h₂).lt_iff_lt, plTo_plFrom h₁ h₂, plTo_self]

lemma lt_plFrom_iff {t : ℝ} : y₀ < plFrom lo y₀ hi t ↔ 0 < t := by
  rw [← plTo_self, ← (plTo_strictMono h₁ h₂).lt_iff_lt, plTo_plFrom h₁ h₂, plTo_self]

lemma plFrom_eq_iff {t : ℝ} : plFrom lo y₀ hi t = y₀ ↔ t = 0 := by
  rw [← plTo_self, ← (plTo_strictMono h₁ h₂).injective.eq_iff, plTo_plFrom h₁ h₂,
    plTo_self]

omit h₁ h₂ in
lemma continuous_plTo : Continuous (plTo lo y₀ hi) := by
  unfold plTo
  fun_prop

omit h₁ h₂ in
lemma continuous_plFrom : Continuous (plFrom lo y₀ hi) := by
  unfold plFrom
  fun_prop

end PL

/-- **The piecewise linear framed chart of a product of intervals in dimension one**: supports
`W` whose stages are `(lo, hi)ᵏ` are framed homeomorphic to the cubes, by `plTo` in every
coordinate. -/
def plFramedHomeo {W : ∀ k : Fin 2, Set (Fin k → ℝ)} {lo y₀ hi : ℝ} (h₁ : lo < y₀) (h₂ : y₀ < hi)
    (hW : ∀ (k : Fin 2) (v : Fin k → ℝ), v ∈ W k ↔ ∀ i, v i ∈ Ioo lo hi) :
    FramedHomeo W (cubes 1) where
  e k :=
    { toFun := fun v => ⟨fun i => plTo lo y₀ hi (v.1 i), fun i =>
        mem_Ioo_plTo h₁ h₂ ((hW k v.1).1 v.2 i)⟩
      invFun := fun t => ⟨fun i => plFrom lo y₀ hi (t.1 i),
        (hW k _).2 fun i => mem_Ioo_plFrom h₁ h₂ (t.2 i)⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => plFrom_plTo h₁ h₂ _)
      right_inv := fun _ => Subtype.ext (funext fun _ => plTo_plFrom h₁ h₂ _)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
        continuous_plTo.comp ((continuous_apply i).comp continuous_subtypeVal)) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
        continuous_plFrom.comp ((continuous_apply i).comp continuous_subtypeVal)) _ }
  framed _ _ _ _ := rfl
  mono _ _ _ _ _ h := plTo_strictMono h₁ h₂ h

/-- **The cubes have bounded fibres with continuous (constant) bounds**: over a point of the open
cube `𝕀ᵏ`, the fibre of `𝕀ᵏ⁺¹` is `(-1, 1)`. -/
lemma fibBdd_cubes (n : ℕ) : FibBdd (cubes n) := by
  intro k hk
  have e : ∀ v : Fin k → ℝ, v ∈ cubes n ⟨k, by omega⟩ → wfib (cubes n) k hk v = Ioo (-1) 1 := by
    intro v hv
    ext a
    simp only [wfib, mem_ofPred_eq, cubes, openCube]
    refine ⟨fun h => by simpa using h (Fin.last k), fun ha i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hv j
  refine ⟨fun v hv => by rw [e v hv]; exact ⟨bddBelow_Ioo, bddAbove_Ioo⟩, ?_, ?_⟩
  · refine (continuousOn_const (c := (-1 : ℝ))).congr fun v hv => ?_
    rw [e v hv, csInf_Ioo (by norm_num : (-1 : ℝ) < 1)]
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    rw [e v hv, csSup_Ioo (by norm_num : (-1 : ℝ) < 1)]

/-! ### Tame charts of stars in dimension one -/

/-- The sign class of a real number: `0` below zero, `1` at zero, `2` above. -/
def signCls (t : ℝ) : ℕ := if t < 0 then 0 else if t = 0 then 1 else 2

lemma signCls_eq_zero_iff {t : ℝ} : signCls t = 0 ↔ t < 0 := by
  unfold signCls; split_ifs <;> simp_all

lemma signCls_eq_one_iff {t : ℝ} : signCls t = 1 ↔ t = 0 := by
  unfold signCls
  split_ifs with h₁ h₂
  · simp [h₁.ne]
  · simp [h₂]
  · simp [h₂]

lemma signCls_eq_two_iff {t : ℝ} : signCls t = 2 ↔ 0 < t := by
  unfold signCls
  split_ifs with h₁ h₂
  · simp [h₁.le]
  · simp [h₂]
  · simp only [true_iff]; push Not at h₁; exact lt_of_le_of_ne h₁ (Ne.symm h₂)

/-- The cone on the two-point link in dimension one: the cone point, and the two sides. -/
def signLabel (v : Fin 1 → ℝ) : Option Bool :=
  if v 0 < 0 then some false else if v 0 = 0 then none else some true

lemma signLabel_eq_iff (v w : Fin 1 → ℝ) :
    signLabel v = signLabel w ↔ signCls (v 0) = signCls (w 0) := by
  unfold signLabel signCls
  split_ifs <;> simp

lemma signLabel_eq_none_iff {v : Fin 1 → ℝ} : signLabel v = none ↔ v 0 = 0 := by
  unfold signLabel
  split_ifs with h₁ h₂
  · simp [h₁.ne]
  · simp [h₂]
  · simp [h₂]

lemma isConeStrat_signLabel : IsConeStrat signLabel := by
  refine ⟨by simp [signLabel], fun v hv => ?_, fun v t ht => ?_⟩
  · have h0 : v 0 ≠ 0 := fun h => hv ((fin_one_eq v).trans (funext fun _ => h))
    simp only [signLabel, h0, ite_false]
    split_ifs <;> simp
  · have h1 : t * v 0 < 0 ↔ v 0 < 0 :=
      ⟨fun h => by by_contra h'; push Not at h'; nlinarith, fun h => mul_neg_of_pos_of_neg ht h⟩
    simp [signLabel, Pi.smul_apply, smul_eq_mul, ht.ne', h1]

variable {W : ∀ k : Fin 2, Set (Fin k → ℝ)} {I : Type*} {f : W (Fin.last 1) → I}

/-- **Stars of open 1-meshes are tame framed conical at their centre** (MD arXiv:2208.13758,
Obs. 2.3.2 in tame form, `n = 1`): let `mk1 F` be an open 1-mesh refining `f`, all of whose cells
lie below the cell of `w₀`.  If `f` is framed conical at `w₀`, then it is tame framed conical
there.  The chart is the piecewise linear map of the support `(lo, hi)` onto `(-1, 1)` with
`w₀ ↦ 0`, and the mesh on `(-1, 1)` is the push of `mk1 F` along it: if `f` is constant this is
a `1`-cube neighbourhood, and otherwise `w₀` is the only cut and the pushed mesh is radial, the
cone on the two-point link. -/
theorem tameFramedConicalAt_mk1 (F : MeshFamily pointStrat.{0, 0}) (hO : (mk1 F).IsOpenTower)
    (hR : (mk1 F).Refines W f) (w₀ : (mk1 F).TopSp)
    (hstar : ∀ w : (mk1 F).TopSp, FPos.of (mk1 F).topStrat w ≤ FPos.of (mk1 F).topStrat w₀)
    (hfc : FramedConicalAt W f ((mk1 F).zHomeo hR.supp w₀)) :
    (mk1 F).TameFramedConicalAt hO hR w₀ := by
  classical
  have hOF : F.IsOpenBundle := hO.1
  have hlo : ¬ F.loClosed () := (hOF.2 ()).1
  have hhi : ¬ F.hiClosed () := (hOF.2 ()).2
  have hsupp : ∀ w, w ∈ F.supp () ↔ F.lo () < w ∧ w < F.hi () := fun w => by
    simp only [MeshFamily.supp, pointStrat]
    constructor
    · rintro ⟨h₁ | h₁, h₂ | h₂⟩
      exacts [⟨h₁, h₂⟩, absurd h₂.1 hhi, absurd h₁.1 hlo, absurd h₁.1 hlo]
    · rintro ⟨h₁, h₂⟩; exact ⟨.inl h₁, .inl h₂⟩
  set Φ : F.total ≃ₜ W (Fin.last 1) := (mk1 F).zHomeo hR.supp
  have hΦ : ∀ q : F.total, (Φ q).1 (0 : Fin 1) = q.1.2 := fun _ => rfl
  have hΦs : ∀ x : W (Fin.last 1), (Φ.symm x).1.2 = x.1 (0 : Fin 1) := fun x => by
    rw [← hΦ, Homeomorph.apply_symm_apply]
  have hmem1 : ∀ v : Fin 1 → ℝ, v ∈ W (Fin.last 1) ↔ ((), v 0) ∈ F.total := fun v =>
    (hR.supp (Fin.last 1) v).symm.trans ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, MeshTower.mem_zero _ _⟩⟩
  have hW : ∀ (k : Fin 2) (v : Fin k → ℝ), v ∈ W k ↔ ∀ i, v i ∈ Ioo (F.lo ()) (F.hi ()) := by
    intro k v
    fin_cases k
    · exact ⟨fun _ i => i.elim0, fun _ => (hR.supp 0 v).1 (MeshTower.mem_zero _ _)⟩
    · refine (hmem1 v).trans ((hsupp _).trans ⟨fun h i => ?_, fun h => h 0⟩)
      rw [Subsingleton.elim i 0]
      exact h
  set y₀ := w₀.1.2
  have hy₀ : F.lo () < y₀ ∧ y₀ < F.hi () := (hsupp _).1 w₀.2
  set E := plFramedHomeo hy₀.1 hy₀.2 hW
  have hE : ∀ v, ((E.e (Fin.last 1)).symm v).1 (0 : Fin 1) = plFrom (F.lo ()) y₀ (F.hi ()) (v.1 (0 : Fin 1)) :=
    fun _ => rfl
  obtain ⟨N, -, hNO, hNW, hNs⟩ := exists_pushTower hO.isBundleTower hR.supp E (fibBdd_cubes 1)
  have hNO := hNO hO
  obtain ⟨φ, hφ, hφc⟩ := exists_lowerEmb_of_stageSetoid hO hNO hR.supp hNW E hNs
  set U : FramedEmb W := FramedEmb.ofFramedHomeo (E.symm (projClosed_of_mem hR.supp))
  have hU : ∀ v, U.φ (Fin.last 1) v = (E.e _).symm v := fun _ => rfl
  have hrelN := rel_of_stageSetoid_eq E hR.supp hNW hNs (Fin.last 1)
  -- heights of the sheets
  let ht : F.total → ℕ := fun p => F.height () p.1.2
  have htot : ∀ p q : F.total, F.tot p = F.tot q ↔ ht p = ht q := fun p q =>
    ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext (Subsingleton.elim _ _) h⟩
  have hrelS : ∀ v v' : W (Fin.last 1), MeshTower.Rel (mk1 F) 1 ((), v.1) ((), v'.1) ↔
      ht (Φ.symm v) = ht (Φ.symm v') := fun v v' => by
    have h := rel_topFlat (mk1 F) (Φ.symm v) (Φ.symm v')
    have e₁ : ((mk1 F).topFlat (Φ.symm v)).1 = ((), v.1) := (mk1 F).topFlat_zHomeo_symm hR.supp v
    have e₂ : ((mk1 F).topFlat (Φ.symm v')).1 = ((), v'.1) :=
      (mk1 F).topFlat_zHomeo_symm hR.supp v'
    rw [e₁, e₂] at h
    exact h.trans (htot _ _)
  have hst : ∀ p : F.total, ht p = ht w₀ ∨
      (ht p % 2 = 0 ∧ (ht w₀ = ht p + 1 ∨ ht w₀ + 1 = ht p)) := fun p => by
    rcases (hstar p).lt_or_eq with h | h
    · exact Or.inr ((F.lt_iff_sheet).1 h)
    · exact Or.inl (congrArg (fun t : FPos F.tot => t.1.2) h)
  have hstrat : ∀ p q : F.total, ht p = ht q → f (Φ p) = f (Φ q) := fun p q h =>
    hR.strat p q ((htot p q).2 h)
  have hpt : (E.e (Fin.last 1) (Φ w₀)).1 (0 : Fin 1) = 0 := plTo_self
  by_cases hA : ∀ p : F.total, f (Φ p) = f (Φ w₀)
  · -- `f` is constant: a `1`-cube neighbourhood
    have hA' : ∀ x : W (Fin.last 1), f x = f (Φ w₀) := fun x => by
      rw [← Φ.apply_symm_apply x]; exact hA _
    refine ⟨1, 0, rfl, Unit, fun _ => none, U,
      ⟨rfl, fun v hv => absurd (Subsingleton.elim v 0) hv, fun _ _ _ => rfl⟩,
      fun p q _ => (hA' _).trans (hA' _).symm, fun _ _ _ _ => rfl,
      ⟨E.e _ (Φ w₀), fun j hj => absurd hj (by omega), (E.e _).symm_apply_apply _⟩, ?_, ?_, N, hNO,
      ⟨hNW, fun _ _ _ => rfl⟩, φ, hφ, hφc⟩
    · refine isEntrAntisymm_of_rank (fun _ => 0) fun r s ⟨p, hp, hps⟩ => Or.inl ?_
      obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
      exact (hx.symm.trans hps : _)
    · refine ⟨PUnit.unit, trivial, ⟨fun k v => ?_, fun _ _ _ => rfl⟩⟩
      fin_cases k
      exact ⟨fun _ i => i.elim0, fun _ => MeshTower.mem_zero _ _⟩
  · -- `w₀` is the cone point of the cone on the two-point link
    have hcut : ht w₀ % 2 = 1 := by
      by_contra hc
      refine hA fun p => hstrat p w₀ ?_
      rcases hst p with h | ⟨h1, h2⟩
      · exact h
      · omega
    obtain ⟨i, hi⟩ : ∃ i, ht w₀ = 2 * i + 1 := ⟨ht w₀ / 2, by omega⟩
    have hcuty : y₀ = F.cut () i () := (F.height_eq_odd_iff.1 hi).2
    have hleft : ∀ p : F.total, p.1.2 < y₀ → ht p + 1 = ht w₀ := fun p hp => by
      have hle : ht p ≤ ht w₀ := F.height_mono hp.le
      have hne : ht p ≠ ht w₀ := fun e => by
        rw [hi] at e
        have := (F.height_eq_odd_iff.1 e).2
        change p.1.2 = F.cut () i () at this
        linarith
      rcases hst p with h | ⟨h1, h2 | h2⟩ <;> omega
    have hright : ∀ p : F.total, y₀ < p.1.2 → ht p = ht w₀ + 1 := fun p hp => by
      have hle : ht w₀ ≤ ht p := F.height_mono hp.le
      have hne : ht p ≠ ht w₀ := fun e => by
        rw [hi] at e
        have := (F.height_eq_odd_iff.1 e).2
        change p.1.2 = F.cut () i () at this
        linarith
      rcases hst p with h | ⟨h1, h2 | h2⟩ <;> omega
    have hmid : ∀ p : F.total, p.1.2 = y₀ → ht p = ht w₀ := fun p hp => by
      change F.height () p.1.2 = F.height () y₀
      rw [hp]
    have hhtc : ∀ p : F.total, ht p + 1 = ht w₀ + signCls (p.1.2 - y₀) := fun p => by
      unfold signCls
      split_ifs with h₁ h₂
      · have := hleft p (by linarith); omega
      · have := hmid p (by linarith); omega
      · have := hright p (by push Not at h₁; exact lt_of_le_of_ne (by linarith) (Ne.symm
          (sub_ne_zero.1 h₂)))
        omega
    -- the values of `f` on the two sides
    have hpL : ((), (F.lo () + y₀) / 2) ∈ F.total := (hsupp _).2 ⟨by linarith, by linarith⟩
    have hpR : ((), (y₀ + F.hi ()) / 2) ∈ F.total := (hsupp _).2 ⟨by linarith, by linarith⟩
    set a := f (Φ ⟨_, hpL⟩)
    set b := f (Φ ⟨_, hpR⟩)
    have hfL : ∀ p : F.total, p.1.2 < y₀ → f (Φ p) = a := fun p hp => hstrat _ _ (by
      have h₁ := hleft p hp
      have h₂ := hleft ⟨_, hpL⟩ (by change (F.lo () + y₀) / 2 < y₀; linarith)
      omega)
    have hfR : ∀ p : F.total, y₀ < p.1.2 → f (Φ p) = b := fun p hp => hstrat _ _ (by
      have h₁ := hright p hp
      have h₂ := hright ⟨_, hpR⟩ (by change y₀ < (y₀ + F.hi ()) / 2; linarith)
      omega)
    have hfv : ∀ p : F.total, f (Φ p) =
        if p.1.2 < y₀ then a else if p.1.2 = y₀ then f (Φ w₀) else b := fun p => by
      split_ifs with h₁ h₂
      · exact hfL p h₁
      · exact hstrat _ _ (hmid p h₂)
      · exact hfR p (lt_of_le_of_ne (not_lt.1 h₁) (Ne.symm h₂))
    have hZ0 : (W 0).Nonempty := ⟨Fin.elim0, (hR.supp 0 _).1 (MeshTower.mem_zero _ _)⟩
    have hZo : IsOpen (W (Fin.last 1)) := by
      have : W (Fin.last 1) = (fun v : Fin 1 → ℝ => v 0) ⁻¹' Ioo (F.lo ()) (F.hi ()) := by
        ext v; rw [hmem1]; exact hsupp _
      rw [this]
      exact isOpen_Ioo.preimage (continuous_apply 0)
    have hpt' : ∀ (t : ℝ) (h : (fun _ : Fin 1 => t) ∈ W (Fin.last 1)),
        (⟨_, h⟩ : W (Fin.last 1)) = Φ ⟨_, (hmem1 _).1 h⟩ := fun t h =>
      Subtype.ext ((fin_one_eq _).trans (by rw [fin_one_eq (Φ _).1]; rfl))
    have ha : ∀ᶠ t in 𝓝[<] ((Φ w₀).1 (0 : Fin 1)),
        ∀ h : (fun _ => t) ∈ W (Fin.last 1), f ⟨_, h⟩ = a := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < y₀) h
      exact (congrArg f (hpt' t h)).trans (hfL _ ht)
    have hb : ∀ᶠ t in 𝓝[>] ((Φ w₀).1 (0 : Fin 1)),
        ∀ h : (fun _ => t) ∈ W (Fin.last 1), f ⟨_, h⟩ = b := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : y₀ < t) h
      exact (congrArg f (hpt' t h)).trans (hfR _ ht)
    have hab := (framedConicalAt_one_iff hZ0 hZo ha hb).1 hfc
    have hall : ∀ p : F.total, f (Φ p) = a ∨ f (Φ p) = f (Φ w₀) ∨ f (Φ p) = b := fun p => by
      rw [hfv p]; split_ifs <;> simp
    have ha' : a ≠ f (Φ w₀) := fun e => hA fun p => by
      rcases hall p with h | h | h
      · rw [h, e]
      · exact h
      · rw [h, ← hab.1 e]
    have hb' : b ≠ f (Φ w₀) := fun e => ha' (hab.2 e)
    -- the chart on the cube
    have hside : ∀ v : cubes 1 (Fin.last 1),
        (Φ.symm ((E.e _).symm v)).1.2 < y₀ ↔ v.1 (0 : Fin 1) < 0 := fun v => by
      rw [hΦs, hE]; exact plFrom_lt_iff hy₀.1 hy₀.2
    have hside0 : ∀ v : cubes 1 (Fin.last 1),
        (Φ.symm ((E.e _).symm v)).1.2 = y₀ ↔ v.1 (0 : Fin 1) = 0 := fun v => by
      rw [hΦs, hE]; exact plFrom_eq_iff hy₀.1 hy₀.2
    have hcls : ∀ v : cubes 1 (Fin.last 1),
        signCls ((Φ.symm ((E.e _).symm v)).1.2 - y₀) = signCls (v.1 (0 : Fin 1)) := fun v => by
      simp only [signCls, sub_neg, sub_eq_zero, hside, hside0]
    have hfU : ∀ v : cubes 1 (Fin.last 1), f (U.φ _ v) =
        if v.1 (0 : Fin 1) < 0 then a else if v.1 (0 : Fin 1) = 0 then f (Φ w₀) else b :=
      fun v => by
        rw [hU, ← Φ.apply_symm_apply ((E.e _).symm v), hfv]
        simp only [hside, hside0]
    have hcl : ∀ q : openCube 1, coneLabel 0 1 rfl signLabel q = signLabel q.1 := fun _ => rfl
    have hNR : N.Refines (cubes 1) (fun v => signLabel v.1) := by
      refine ⟨hNW, fun x y hxy => ?_⟩
      rcases hxy with rfl | hxy
      · rfl
      change signLabel x.1 = signLabel y.1
      have h := (hrelS _ _).1 ((hrelN x y).1 hxy)
      have hx := hhtc (Φ.symm ((E.e _).symm x))
      have hy := hhtc (Φ.symm ((E.e _).symm y))
      rw [hcls] at hx hy
      rw [signLabel_eq_iff]
      omega
    -- closures of the strata of the model
    have hcl_le : ∀ (P : ℝ → Prop) (K : Set ℝ), IsClosed K → (∀ t, P t → t ∈ K) →
        ∀ p ∈ closure {r : openCube 1 | P (r.1 (0 : Fin 1))}, p.1 (0 : Fin 1) ∈ K := fun P K hK hPK p hp =>
      closure_minimal (s := {r : openCube 1 | P (r.1 (0 : Fin 1))}) (t := (fun r : openCube 1 => r.1 (0 : Fin 1)) ⁻¹' K)
        (fun r hr => hPK _ hr) (hK.preimage ((continuous_apply 0).comp continuous_subtypeVal)) hp
    have hstrata : ∀ q r : openCube 1, signLabel r.1 = signLabel q.1 ↔
        signCls (r.1 (0 : Fin 1)) = signCls (q.1 (0 : Fin 1)) := fun q r => signLabel_eq_iff _ _
    have hclosure : ∀ p q : openCube 1,
        p ∈ closure {r : openCube 1 | signLabel r.1 = signLabel q.1} →
        signCls (p.1 (0 : Fin 1)) = signCls (q.1 (0 : Fin 1)) ∨
          (p.1 (0 : Fin 1) = 0 ∧ q.1 (0 : Fin 1) ≠ 0) := fun p q hp => by
      simp only [hstrata] at hp
      rcases lt_trichotomy (q.1 (0 : Fin 1)) 0 with hq | hq | hq
      · have hq' := signCls_eq_zero_iff.2 hq
        rw [hq'] at hp ⊢
        have := hcl_le _ (Iic 0) isClosed_Iic (fun t ht => (signCls_eq_zero_iff.1 ht).le) p hp
        rcases (show p.1 (0 : Fin 1) ≤ 0 from this).lt_or_eq with h | h
        · exact Or.inl (signCls_eq_zero_iff.2 h)
        · exact Or.inr ⟨h, hq.ne⟩
      · have hq' := signCls_eq_one_iff.2 hq
        rw [hq'] at hp ⊢
        have := hcl_le _ {0} isClosed_singleton (fun t ht => signCls_eq_one_iff.1 ht) p hp
        exact Or.inl (signCls_eq_one_iff.2 this)
      · have hq' := signCls_eq_two_iff.2 hq
        rw [hq'] at hp ⊢
        have := hcl_le _ (Ici 0) isClosed_Ici (fun t ht => (signCls_eq_two_iff.1 ht).le) p hp
        rcases (show 0 ≤ p.1 (0 : Fin 1) from this).lt_or_eq with h | h
        · exact Or.inl (signCls_eq_two_iff.2 h)
        · exact Or.inr ⟨h.symm, hq.ne'⟩
    refine ⟨0, 1, rfl, Bool, signLabel, U, isConeStrat_signLabel, fun p q hpq => ?_,
      fun p q hp hpq => ?_, ⟨E.e _ (Φ w₀), fun j _ => ?_, (E.e _).symm_apply_apply _⟩, ?_,
      ⟨N, hNO, hNR⟩, N, hNO, hNR, φ, hφ, hφc⟩
    · rw [hcl, hcl, signLabel_eq_iff] at hpq
      rw [hfU, hfU]
      unfold signCls at hpq
      split_ifs at hpq ⊢ <;> first | rfl | omega
    · rw [hcl, hcl]
      rcases hclosure p q hp with h | ⟨h0, hq⟩
      · exact (signLabel_eq_iff _ _).2 h
      · exfalso
        have hp0 : f (U.φ _ p) = f (Φ w₀) := by rw [hfU]; simp [h0]
        rcases lt_trichotomy (q.1 (0 : Fin 1)) 0 with hq' | hq' | hq'
        · have hq0 : f (U.φ _ q) = a := by rw [hfU]; simp [hq']
          exact ha' (hq0.symm.trans (hpq.symm.trans hp0))
        · exact hq hq'
        · have hq0 : f (U.φ _ q) = b := by rw [hfU]; simp [hq'.ne', not_lt.2 hq'.le]
          exact hb' (hq0.symm.trans (hpq.symm.trans hp0))
    · rw [Subsingleton.elim j 0]
      exact hpt
    · refine isEntrAntisymm_of_rank (fun o => if o = none then 0 else 1) fun r s ⟨p, hp, hps⟩ => ?_
      change signLabel p.1 = s at hps
      have hp' : p ∈ closure {x : openCube 1 | signLabel x.1 = r} := hp
      rcases r with _ | c
      · left
        have h0 := hcl_le (fun t => t = 0) {0} isClosed_singleton (fun t ht => ht) p (by
          refine closure_mono (fun x hx => ?_) hp'
          change signLabel x.1 = none at hx
          exact signLabel_eq_none_iff.1 hx)
        rw [← hps]
        exact (signLabel_eq_none_iff.2 h0).symm
      · rcases s with _ | d
        · right; simp
        · left
          obtain ⟨q, hq⟩ : ∃ q : openCube 1, signLabel q.1 = some c := by
            obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨p, hp'⟩
            exact ⟨q, hq⟩
          have hp'' : p ∈ closure {r : openCube 1 | signLabel r.1 = signLabel q.1} := by
            rw [hq]; exact hp'
          rcases hclosure p q hp'' with h | ⟨h0, -⟩
          · rw [← hq, ← hps]
            exact ((signLabel_eq_iff _ _).2 h).symm
          · exfalso
            rw [signLabel_eq_none_iff.2 h0] at hps
            exact Option.some_ne_none _ hps.symm

/-- Every point of the shrunk star mesh lies in the closure-down set of its centre: the entrance
path poset of `M.starMesh hO z` has top element the stratum of `M.starPoint hO z`. -/
lemma fpos_of_starMesh_le {M : NMesh n} (hO : M.IsOpenTower) (z : M.TopSp)
    (w : (M.starMesh hO z).TopSp) :
    FPos.of (M.starMesh hO z).topStrat w ≤ FPos.of (M.starMesh hO z).topStrat (M.starPoint hO z) := by
  set Q := M.starIncl hO z
  rw [← Q.α.le_iff_le, ← Subtype.coe_le_coe, ← Q.fpos_of, ← Q.fpos_of, starIncl_starPoint]
  exact Q.mem_starSet w

/-- **Tame star charts in dimension one** (MD arXiv:2208.13758, Obs. 2.3.2, tame form, for
`n = 1`): at a cell satisfying the cone criterion, the shrunk-star submesh of an open `1`-mesh is
tamely framed conical at its centre. -/
theorem hasTameStarCharts_one : HasTameStarCharts.{u} 1 := by
  intro Z I f _ M hO hR z hC
  have hfc := M.framedConicalAt_of_coneCrit hO z hR hC
  have hfc' := (M.framedConicalAt_starSupp_iff hO z hR).2 hfc
  exact tameFramedConicalAt_mk1 (M.starMesh hO z).1 (M.isOpenTower_starMesh hO z)
    (M.refines_starMesh hO z hR) (M.starPoint hO z) (M.fpos_of_starMesh_le hO z) hfc'

/-- **Combinatorial manifold diagrams in dimension one are exactly the tame framed conical
stratifications** (MD arXiv:2208.13758, Thm. 2.3.3, open case, `n = 1`): for a normalized
stratified truss `N` of `f` with respect to open meshes,
`N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z`. -/
theorem IsNormalizedOf.isCombMDiag_iff_one {Z : ∀ k : Fin 2, Set (Fin k → ℝ)}
    {I : Type u} {f : Z (Fin.last 1) → I} [Fact (IsEntrAntisymm f)]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 1 (FPos f)} (hN : IsNormalizedOf True Z f N) :
    N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z :=
  hN.isCombMDiag_iff_of_hasTameStarCharts hasTameStarCharts_one

/-- The framed homeomorphism of the open `0`-cube onto any supports `Z` in dimension zero. -/
def framedHomeoZero {Z : ∀ k : Fin 1, Set (Fin k → ℝ)} (hZ : ∀ v : Fin 0 → ℝ, v ∈ Z 0) :
    FramedHomeo (cubes 0) Z where
  e k :=
    { toFun := fun v => ⟨v.1, by obtain rfl : k = 0 := Fin.fin_one_eq_zero k; exact hZ _⟩
      invFun := fun w => ⟨w.1, fun i => absurd i.2 (by have := k.2; omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  framed _ hk := absurd hk (Nat.not_lt_zero _)
  mono _ hk := absurd hk (Nat.not_lt_zero _)

/-- **Every point of an open `0`-mesh is tame framed conical** (MD arXiv:2208.13758, Defn. 2.1.5,
`n = 0`): the chart is the point `𝕀⁰` itself, with `k = m = 0`. -/
theorem tameFramedConicalAt_zero {Z : ∀ k : Fin 1, Set (Fin k → ℝ)} {I : Type*}
    {f : Z (Fin.last 0) → I} (M : NMesh 0) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (z : M.TopSp) : M.TameFramedConicalAt hO hR z := by
  have hZ : ∀ v : Fin 0 → ℝ, v ∈ Z 0 := fun v => (hR.supp 0 v).1 (MeshTower.mem_zero _ _)
  have hsubZ : Subsingleton (Z (Fin.last 0)) :=
    ⟨fun a b => Subtype.ext (funext fun i => absurd i.2 (by simp))⟩
  have hsub : Subsingleton M.TopSp := (M.zHomeo hR.supp).injective.subsingleton
  set U : FramedEmb Z := FramedEmb.ofFramedHomeo (framedHomeoZero hZ)
  have hNR : M.Refines (cubes 0) (coneLabel 0 0 rfl (fun _ : Fin 0 → ℝ => (none : Option Unit))) :=
    ⟨fun k v => by
      obtain rfl : k = 0 := Fin.fin_one_eq_zero k
      exact ⟨fun _ i => i.elim0, fun _ => MeshTower.mem_zero _ _⟩, fun _ _ _ => rfl⟩
  refine ⟨0, 0, rfl, Unit, fun _ => none, U,
    ⟨rfl, fun v hv => absurd (Subsingleton.elim v 0) hv, fun _ _ _ => rfl⟩,
    fun p q _ => congrArg f (Subsingleton.elim _ _), fun _ _ _ _ => rfl,
    ⟨⟨0, fun i => i.elim0⟩, fun j => j.elim0, Subsingleton.elim _ _⟩, ?_,
    ⟨M, hO, hNR⟩, M, hO, hNR, OrderHom.id, STower.IsLowerEmbOver.refl _,
    fun _ => congrArg (cellOf M _) (Subsingleton.elim _ _)⟩
  refine isEntrAntisymm_of_rank (fun _ => 0) fun r s ⟨p, hp, hps⟩ => Or.inl ?_
  obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
  exact (hx.symm.trans hps : _)

/-- **Tame star charts in dimension zero** (MD arXiv:2208.13758, Obs. 2.3.2, tame form, `n = 0`). -/
theorem hasTameStarCharts_zero : HasTameStarCharts.{u} 0 := fun _ _ _ _ _ =>
  tameFramedConicalAt_zero _ _ _ _
/-- **Combinatorial manifold diagrams in dimension zero are exactly the tame framed conical
stratifications** (MD arXiv:2208.13758, Thm. 2.3.3, open case, `n = 0`). -/
theorem IsNormalizedOf.isCombMDiag_iff_zero {Z : ∀ k : Fin 1, Set (Fin k → ℝ)}
    {I : Type u} {f : Z (Fin.last 0) → I} [Fact (IsEntrAntisymm f)]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 0 (FPos f)} (hN : IsNormalizedOf True Z f N) :
    N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z :=
  hN.isCombMDiag_iff_of_hasTameStarCharts hasTameStarCharts_zero

end NMesh

end FCT.Mesh
