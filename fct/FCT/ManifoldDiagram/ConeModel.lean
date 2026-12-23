module

public import FCT.ManifoldDiagram.StarTower

/-!
# Cone models and a star-shaped criterion for framed conicality (MD arXiv:2208.13758, Thm. 2.3.3)

The point-versus-cell gap of `FCT/ManifoldDiagram/StarTower.lean` closes for cone models: the
cone stratum `𝕀ᵏ × 0` of a model `𝕀ᵏ × cone(g)` is one stratum, and every point of it is framed
conical (`framedConicalAt_model`), so every point of every cell of a mesh refining the model in
the cone stratum is framed conical.

* `IsConeStrat.eq_none_iff`, `NMesh.coneLabel_eq_none_iff`: the cone stratum is `𝕀ᵏ × 0`.
* **`NMesh.framedConicalAt_model_of_none`**: the model is framed conical along its whole cone
  stratum.
* **`NMesh.framedConicalAt_of_refines_cone`**: for a mesh refining the model, every point of a cell
  in the cone stratum is framed conical.
* **`NMesh.framedConicalAt_of_braceIso_cone`**: a point whose labelled local brace is that of a
  cone-stratum point of a mesh refining a cone model is framed conical (from
  `framedConicalAt_of_braceIso`, with no homogeneity hypothesis left).
* `MeshTower.isOpen_mem`, **`NMesh.isOpen_supp_last`**: the supports of an open tower are open.
* `NMesh.rayStrat`, **`NMesh.isConeStrat_rayStrat`**, **`NMesh.rayStrat_eq_iff`**: the cone
  stratification read off along rays from `c` in a cube `c + ε • 𝕀ⁿ` inside a star-shaped region,
  and its strata.
* **`NMesh.framedConicalAt_of_star`**: a star-shaped criterion.  If the stratification is
  constant along the half-open segments from `c` inside an open neighbourhood `V` of `c`, and `c`
  is alone in its stratum in `V`, then it is framed conical at `c`, with `k = 0`: the framed
  neighbourhood is a small cube around `c`, and the cone labelling is read off along rays.  This
  is the conical structure of a classifying mesh at a vertex
  (`FCT/ManifoldDiagram/RealVertex.lean`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace FCT.Mesh

lemma IsConeStrat.eq_none_iff {m : ℕ} {J : Type*} {g : (Fin m → ℝ) → Option J}
    (hg : IsConeStrat g) (v : Fin m → ℝ) : g v = none ↔ v = 0 :=
  ⟨fun h => by_contra fun hv => hg.ne_zero v hv h, fun h => h ▸ hg.zero⟩

namespace NMesh

variable {n : ℕ}

/-! ### The cone stratum of a model -/

/-- **The cone stratum of `𝕀ᵏ × cone(g)` is `𝕀ᵏ × 0`.** -/
lemma coneLabel_eq_none_iff {J : Type*} {k m : ℕ} (h : k + m = n) {g : (Fin m → ℝ) → Option J}
    (hg : IsConeStrat g) (p : openCube n) :
    coneLabel k m h g p = none ↔ ∀ j : Fin n, k ≤ j.val → p.1 j = 0 := by
  rw [coneLabel, hg.eq_none_iff]
  constructor
  · intro h0 j hj
    have e := congrFun h0 ⟨j.val - k, by omega⟩
    have hj' : (⟨k + (j.val - k), by omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
    simp only [Pi.zero_apply] at e
    rwa [hj'] at e
  · intro h0
    funext i
    exact h0 _ (by simp only; omega)

/-- **The model is framed conical along its whole cone stratum.** -/
theorem framedConicalAt_model_of_none {J : Type} {k m : ℕ} (h : k + m = n)
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g) (p : openCube n)
    (hp : coneLabel k m h g p = none) : FramedConicalAt (cubes n) (coneLabel k m h g) p :=
  framedConicalAt_model k m h hg p ((coneLabel_eq_none_iff h hg p).1 hp)

/-- **Every point of a cell of a mesh refining a cone model, in the cone stratum, is framed
conical.**  This closes the point-versus-cell gap for cone models: the cone stratum is a single
stratum all of whose points are conical. -/
theorem framedConicalAt_of_refines_cone {J : Type} {k m : ℕ} (h : k + m = n)
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g) (M : NMesh n)
    (hR : M.Refines (cubes n) (coneLabel k m h g)) (z w : M.TopSp)
    (hz : coneLabel k m h g (M.zHomeo hR.supp z) = none)
    (hw : FPos.of M.topStrat w = FPos.of M.topStrat z) :
    FramedConicalAt (cubes n) (coneLabel k m h g) (M.zHomeo hR.supp w) := by
  refine framedConicalAt_model_of_none h hg _ ?_
  rw [hR.strat w z (congrArg Subtype.val hw)]
  exact hz

variable {Z₁ : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I₁ : Type*} {f₁ : Z₁ (Fin.last n) → I₁}

open MeshTower Truss in
/-- **Combinatorial cone data from a cone model give framed conicality** (MD arXiv:2208.13758,
Thm. 2.3.3, "combinatorially conical ⇒ framed conical", reduced to a model): if the labelled local
brace of an open mesh `M₁` at `z₁` is isomorphic to that of an open mesh `M₂` refining a cone model
`𝕀ᵏ × cone(g)` at a point `z₂` of the cone stratum, then `z₁` is framed conical. -/
theorem framedConicalAt_of_braceIso_cone {J : Type} {k m : ℕ} (h : k + m = n)
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g) (M₁ M₂ : NMesh n) (hO₁ : M₁.IsOpenTower)
    (hO₂ : M₂.IsOpenTower) (hR₁ : M₁.Refines Z₁ f₁)
    (hR₂ : M₂.Refines (cubes n) (coneLabel k m h g)) (z₁ : M₁.TopSp) (z₂ : M₂.TopSp)
    (hz₂ : coneLabel k m h g (M₂.zHomeo hR₂.supp z₂) = none) {β : _ ≃o _}
    (I : Tower.Iso (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁)
      (braceAt M₂ (M₂.hasEntrBundlesOpen hO₂) z₂) β)
    (hlab : ∀ c c' : (braceAt M₁ (M₁.hasEntrBundlesOpen hO₁) z₁).top,
      f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c).1.rep) =
          f₁ (M₁.zHomeo hR₁.supp (braceTopIso M₁ _ z₁ c').1.rep) ↔
        coneLabel k m h g (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c)).1.rep) =
          coneLabel k m h g (M₂.zHomeo hR₂.supp (braceTopIso M₂ _ z₂ (I.topIso c')).1.rep)) :
    FramedConicalAt Z₁ f₁ (M₁.zHomeo hR₁.supp z₁) :=
  framedConicalAt_of_braceIso M₁ M₂ hO₁ hO₂ hR₁ hR₂ z₁ z₂ I hlab fun w hw =>
    framedConicalAt_of_refines_cone h hg M₂ hR₂ z₂ w hz₂ hw

end NMesh

/-! ### Open supports -/

namespace MeshTower

universe u v

/-- **The stage spaces of an open tower are open.** -/
theorem isOpen_mem : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → T.IsOpenTower → (k : ℕ) →
    IsOpen {x : B × (Fin k → ℝ) | T.Mem k x}
  | _, _, _, _, _, T, _, 0 => by simp only [mem_zero, ofPred_true, isOpen_univ]
  | 0, _, _, _, _, _, _, _ + 1 => by
    change IsOpen {_x | False}
    simp only [ofPred_false, isOpen_empty]
  | _ + 1, B, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, k + 1 => by
    have hFo : IsOpen F.total := MeshFamily.isOpen_total_of_isOpenBundle hF
    set g : B × (Fin (k + 1) → ℝ) → B × ℝ := fun x => (x.1, x.2 0) with hg
    have hgc : Continuous g := continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
    have hU : IsOpen (g ⁻¹' F.total) := hFo.preimage hgc
    let h : g ⁻¹' F.total → F.total × (Fin k → ℝ) := fun x => (⟨g x.1, x.2⟩, Fin.tail x.1.2)
    have hc : Continuous h := by
      refine Continuous.prodMk ((hgc.comp continuous_subtypeVal).subtype_mk _) ?_
      exact continuous_pi fun j => (continuous_apply j.succ).comp
        (continuous_snd.comp continuous_subtypeVal)
    have e : {x : B × (Fin (k + 1) → ℝ) | Mem (n := _ + 1) ⟨F, T⟩ (k + 1) x} =
        Subtype.val '' (h ⁻¹' {y | T.Mem k y}) := by
      ext x
      constructor
      · rintro ⟨hx, hm⟩
        exact ⟨⟨x, hx⟩, hm, rfl⟩
      · rintro ⟨⟨x, hx⟩, hm, rfl⟩
        exact ⟨hx, hm⟩
    rw [e]
    exact hU.isOpenMap_subtypeVal _ ((isOpen_mem T hT k).preimage hc)

end MeshTower

namespace NMesh

variable {n : ℕ}

/-- **The top support of an open mesh is open.** -/
theorem isOpen_supp_last (M : NMesh n) (hO : M.IsOpenTower) {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    IsOpen (Z (Fin.last n)) := by
  have e : Z (Fin.last n) = (fun v : Fin n → ℝ => ((PUnit.unit : PUnit.{1}), v)) ⁻¹'
      {x | M.Mem n x} := by
    ext v
    exact (hZ (Fin.last n) v).symm
  rw [e]
  exact (MeshTower.isOpen_mem M hO n).preimage (continuous_const.prodMk continuous_id)

/-! ### A star-shaped criterion -/

lemma mem_openCube_iff_norm {k : ℕ} {v : Fin k → ℝ} : v ∈ openCube k ↔ ‖v‖ < 1 := by
  rw [pi_norm_lt_iff one_pos]
  simp only [openCube, mem_ofPred_eq, mem_Ioo, Real.norm_eq_abs, abs_lt]

/-- Restrictions of points of the top support to the first `j` coordinates lie in the `j`-th
support, for projection closed supports. -/
lemma projClosed_restrict {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} (hZ : FramedHomeo.ProjClosed Z)
    (v : Fin n → ℝ) (hv : v ∈ Z (Fin.last n)) :
    ∀ (d j : ℕ) (hj : j + d = n), (fun i : Fin j => v (Fin.castLE (by omega) i)) ∈ Z ⟨j, by omega⟩
  | 0, j, hj => by
    subst hj
    exact hv
  | d + 1, j, hj => by
    have h := hZ j (by omega) _ (projClosed_restrict hZ v hv d (j + 1) (by omega))
    exact h

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- The cone stratification read off along rays from `c`: `none` at `0`, and at `v ≠ 0` the fibre
of `F` through the point `c + ε • (2 ‖v‖)⁻¹ • v` of the ray of `v` in the cube `c + ε • 𝕀ⁿ`. -/
def rayStrat {J : Type*} (c : Fin n → ℝ) (ε : ℝ) (F : (Fin n → ℝ) → J) :
    (Fin n → ℝ) → Option (Set (Fin n → ℝ)) := fun v =>
  if v = 0 then none else some (F ⁻¹' {F (c + ε • (2 * ‖v‖)⁻¹ • v)})

/-- **The ray stratification is a cone stratification.** -/
theorem isConeStrat_rayStrat {J : Type*} (c : Fin n → ℝ) (ε : ℝ) (F : (Fin n → ℝ) → J) :
    IsConeStrat (rayStrat c ε F) := by
  classical
  refine ⟨by simp only [rayStrat, ↓reduceIte], fun v hv => by
    simp only [rayStrat, hv, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true], fun v t ht => ?_⟩
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
    simp only [rayStrat, hv, htv, ↓reduceIte, Option.some.injEq]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have e : (2 * (t * ‖v‖))⁻¹ • t • v = (2 * ‖v‖)⁻¹ • v := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [norm_smul, Real.norm_of_nonneg ht.le, e]

/-- **The ray stratification sees the strata of a star-shaped `F` on the cube `c + ε • 𝕀ⁿ`.**
If the cube `c + ε • 𝕀ⁿ` (`ε > 0`) lies in `V`, `F` is constant along the half-open segments from
`c` in `V`, and `c` is alone in its stratum in `V`, then for `p, q ∈ 𝕀ⁿ` the ray strata of `p` and
`q` agree iff `F (c + ε • p) = F (c + ε • q)`. -/
theorem rayStrat_eq_iff {J : Type*} {c : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) {V : Set (Fin n → ℝ)}
    (hmem : ∀ p : Fin n → ℝ, ‖p‖ < 1 → c + ε • p ∈ V) {F : (Fin n → ℝ) → J}
    (hray : ∀ v ∈ V, ∀ l : ℝ, 0 < l → l ≤ 1 → c + l • (v - c) ∈ V ∧ F (c + l • (v - c)) = F v)
    (hown : ∀ v ∈ V, F v = F c → v = c) {p q : Fin n → ℝ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    rayStrat c ε F p = rayStrat c ε F q ↔ F (c + ε • p) = F (c + ε • q) := by
  classical
  have hσ : ∀ w w' : Fin n → ℝ, F ⁻¹' {F w} = F ⁻¹' {F w'} ↔ F w = F w' := fun w w' => by
    constructor
    · intro h
      have : w ∈ F ⁻¹' {F w'} := h ▸ (rfl : F w = F w)
      exact this
    · intro h
      simp only [h]
  -- `F` is constant on the open ray of `u` within `V`
  have hray' : ∀ (u : Fin n → ℝ) (a b : ℝ), 0 < a → 0 < b → c + a • u ∈ V → c + b • u ∈ V →
      F (c + a • u) = F (c + b • u) := by
    intro u a b ha hb hau hbu
    have key : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → c + b • u ∈ V →
        F (c + a • u) = F (c + b • u) := by
      intro a b ha hb hab hbu
      have h := (hray _ hbu (a / b) (div_pos ha hb) ((div_le_one hb).2 hab)).2
      rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hb.ne'] at h
    rcases le_total a b with hab | hab
    · exact key a b ha hb hab hbu
    · exact (key b a hb ha hab hau).symm
  have hne : ∀ v : Fin n → ℝ, ‖v‖ < 1 → v ≠ 0 →
      rayStrat c ε F v = some (F ⁻¹' {F (c + ε • v)}) := by
    intro v hv hv0
    simp only [rayStrat, hv0, ↓reduceIte, Option.some.injEq]
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hh : ‖(2 * ‖v‖)⁻¹ • v‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        div_lt_one (by positivity)]
      linarith
    refine (hσ _ _).2 ?_
    rw [smul_smul]
    exact hray' v _ _ (mul_pos hε (by positivity)) hε (by rw [← smul_smul]; exact hmem _ hh)
      (hmem _ hv)
  have h0 : rayStrat c ε F 0 = none := by simp only [rayStrat, ↓reduceIte]
  have hzero : ∀ v : Fin n → ℝ, ‖v‖ < 1 → v ≠ 0 → F c ≠ F (c + ε • v) := by
    intro v hv hv0 h
    have := hown _ (hmem _ hv) h.symm
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim (fun h => hε.ne' h) hv0
  by_cases hp0 : p = 0
  · by_cases hq0 : q = 0
    · simp only [hp0, hq0]
    · rw [hp0, h0, hne q hq hq0, smul_zero, add_zero]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h (hzero q hq hq0)⟩
  · by_cases hq0 : q = 0
    · rw [hq0, h0, hne p hp hp0, smul_zero, add_zero]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.symm (hzero p hp hp0)⟩
    · rw [hne p hp hp0, hne q hq hq0, Option.some.injEq, hσ]

/-- **A star-shaped criterion for framed conicality** (the conical structure at a vertex).  Let
`V ⊆ Z n` be an open neighbourhood of `c` on which `f` is read off a function `F`, constant along
the half-open segments from `c` (`c + λ (v - c)`, `0 < λ ≤ 1`), with `c` alone in its stratum.
Then `f` is framed conical at `c`, with no cube factor: a small cube around `c` is a framed
neighbourhood, and the cone labelling is the stratum along each ray. -/
theorem framedConicalAt_of_star (hZ : FramedHomeo.ProjClosed Z) (hZo : IsOpen (Z (Fin.last n)))
    (c : Fin n → ℝ) (hc : c ∈ Z (Fin.last n)) (V : Set (Fin n → ℝ)) (hV : IsOpen V) (hcV : c ∈ V)
    (hVZ : ∀ v ∈ V, v ∈ Z (Fin.last n)) (F : (Fin n → ℝ) → I)
    (hF : ∀ w : Z (Fin.last n), (w.1 : Fin n → ℝ) ∈ V → f w = F w.1)
    (hray : ∀ v ∈ V, ∀ l : ℝ, 0 < l → l ≤ 1 → c + l • (v - c) ∈ V ∧ F (c + l • (v - c)) = F v)
    (hown : ∀ v ∈ V, F v = F c → v = c) : FramedConicalAt Z f ⟨c, hc⟩ := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV c hcV
  set ε := r / 2 with hεdef
  have hε : 0 < ε := half_pos hr
  have hmemV : ∀ u : Fin n → ℝ, ‖u‖ < r → c + u ∈ V := fun u hu =>
    hball (by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hu)
  have hmem : ∀ p : Fin n → ℝ, ‖p‖ < 1 → c + ε • p ∈ V := fun p hp => hmemV _ (by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖p‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hp.le hε.le
      _ < r := by rw [mul_one, hεdef]; linarith)
  -- the extension of a point of a lower cube by zeros
  let ext : (k : ℕ) → (Fin k → ℝ) → Fin n → ℝ := fun k p i => if h : i.val < k then p ⟨i, h⟩ else 0
  have hext : ∀ (k : ℕ) (p : Fin k → ℝ), p ∈ openCube k → ‖ext k p‖ < 1 := by
    intro k p hp
    refine mem_openCube_iff_norm.1 fun i => ?_
    simp only [ext]
    split_ifs
    · exact hp _
    · exact ⟨by norm_num, by norm_num⟩
  -- the framed embedding: a small cube around `c`
  let φ : ∀ k : Fin (n + 1), openCube k → Z k := fun k p =>
    ⟨fun i => c (Fin.castLE (Nat.lt_succ_iff.1 k.isLt) i) + ε * p.1 i, by
      have h := projClosed_restrict hZ _ (hVZ _ (hmem _ (hext k p.1 p.2))) (n - k) k
        (Nat.add_sub_cancel' (Nat.lt_succ_iff.1 k.isLt))
      convert h using 1
      funext i
      simp only [ext, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_castLE, i.isLt,
        ↓reduceDIte]⟩
  have hφl : ∀ p : openCube n, (φ (Fin.last n) p).1 = c + ε • p.1 := fun p => rfl
  let A : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero ε hε.ne').trans (Homeomorph.addLeft c)
  have hA : ∀ v, A v = c + ε • v := fun _ => rfl
  let U : FramedEmb Z :=
    { φ := φ
      framed := fun _ _ _ => rfl
      isOpenEmbedding := by
        refine IsOpenEmbedding.of_comp _ hZo.isOpenEmbedding_subtypeVal ?_
        have e : Subtype.val ∘ φ (Fin.last n) = A ∘ (Subtype.val : openCube n → Fin n → ℝ) :=
          funext fun p => (hφl p).trans (hA p.1).symm
        rw [e]
        exact A.isOpenEmbedding.comp (isOpen_openCube n).isOpenEmbedding_subtypeVal }
  have hUφ : ∀ p : openCube n, (U.φ (Fin.last n) p).1 = c + ε • p.1 := hφl
  -- the labels along rays
  let g := rayStrat c ε F
  have hgc : IsConeStrat g := isConeStrat_rayStrat c ε F
  have hgeq : ∀ p q : openCube n, g p.1 = g q.1 ↔ F (c + ε • p.1) = F (c + ε • q.1) :=
    fun p q => rayStrat_eq_iff hε hmem hray hown (mem_openCube_iff_norm.1 p.2)
      (mem_openCube_iff_norm.1 q.2)
  have hcl : ∀ p : openCube n, coneLabel 0 n (Nat.zero_add n) g p = g p.1 := fun p => by
    rw [coneLabel]
    congr 1
    funext i
    exact congrArg p.1 (Fin.ext (Nat.zero_add _))
  have hfφ : ∀ p : openCube n, f (U.φ _ p) = F (c + ε • p.1) := fun p => by
    rw [hF _ (by rw [hUφ]; exact hmem _ (mem_openCube_iff_norm.1 p.2)), hUφ]
  have h0 : (0 : Fin n → ℝ) ∈ openCube n := fun _ => ⟨by norm_num, by norm_num⟩
  refine ⟨0, n, Nat.zero_add n, Set (Fin n → ℝ), g, U, hgc, fun p q hpq => ?_,
    fun p q hp hpq => ?_, ⟨0, h0⟩, fun _ _ => rfl, Subtype.ext ?_⟩
  · rw [hcl, hcl, hgeq] at hpq
    rw [hfφ, hfφ, hpq]
  · rw [hcl, hcl]
    by_cases hq : q.1 = 0
    · have hS : {r : openCube n | coneLabel 0 n (Nat.zero_add n) g r =
          coneLabel 0 n (Nat.zero_add n) g q} = {r : openCube n | r.1 = 0} := by
        ext r
        simp only [mem_ofPred_eq, hcl, hq]
        rw [show g 0 = none from hgc.zero]
        exact hgc.eq_none_iff r.1
      rw [hS, (isClosed_eq continuous_subtypeVal continuous_const).closure_eq] at hp
      rw [show p.1 = 0 from hp, hq]
    · rw [hgeq, ← hfφ, ← hfφ]
      exact hpq
  · rw [hUφ]
    simp only [smul_zero, add_zero]

end NMesh

end FCT.Mesh
