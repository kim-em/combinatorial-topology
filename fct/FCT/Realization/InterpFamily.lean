module

public import FCT.Realization.Interp

/-!
# Radial interpolation of cut systems in families

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Obs 4.97 (the bundle
isomorphism for families) and Obs 4.93 (on identical bundles it is the identity), for the radial
interpolation of FCT/Realization/Interp.lean.

A **family of cut pairs** `D : CutFam Z P` is a cut pair `D.slice ζ` for every point `ζ` of a
parameter space `Z`, with the same cells and numbers of cuts, whose cuts are jointly continuous in
the parameter and the point of `|Δ P|`.  The interpolated fibre maps are defined slice by slice;
the radial projection never changes the parameter.

* **`CutFam.continuousOn_Gp`**: the fibre maps `(ζ, x, y) ↦ (D.slice ζ).G x y` are jointly
  continuous over the base.  The proof is that of `CutPair.continuousOn_Gp`, carrying the
  parameter along; the bound on the target cuts is asked near each parameter (`CutFam.bdd_g`;
  for cuts continuous on whole closed dual cells it holds by the tube lemma,
  `exists_bound_of_continuousOn`).
* **`CutPair.G_eq_id`**: when both systems of cuts agree, every fibre map is the identity on its
  fibre.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TauCeti.AbstractSimplicialComplex FCT.Geometry FCT.Geometry.OrdReal

namespace FCT.Mesh.Interp

/-! ### Identical cut systems -/

namespace CutPair

variable {P : Type*} [PartialOrder P] [DecidableEq P] [Fintype P] (D : CutPair P)

/-- **On identical systems of cuts, the fibre maps are the identity** on the fibres (DD Obs
4.93). -/
theorem G_eq_id (hfg : D.f = D.g) {x : OrdReal P} (hxA : x ∈ cellsOf D.A) {y : ℝ}
    (hy : y ∈ Icc (D.f (leastVertex x) 0 x) (D.f (leastVertex x) (D.n (leastVertex x) - 1) x)) :
    D.G x y = y := by
  suffices h : ∀ z, ∀ x : OrdReal P, leastVertex x = z → x ∈ cellsOf D.A →
      ∀ y ∈ Icc (D.f z 0 x) (D.f z (D.n z - 1) x), D.G x y = y from
    h _ x rfl hxA y hy
  intro z
  induction z using WellFoundedGT.induction with
  | _ z ih =>
    intro x hx hxA y hy
    have hz : z ∈ D.A := hx ▸ hxA
    have hxz : x ∈ dualCell z := hx
    rw [D.G_eq hxz, K_eq]
    -- each relative map is the identity on `[0, 1]`
    have hlev : ∀ j, j + 1 < D.n z → ∀ s ∈ Icc (0 : ℝ) 1, D.lev z j x s = s := by
      intro j hj s hs
      unfold lev
      split_ifs with h
      · set w := radProj' z x
        have hwz := mem_spanned_Ici_of_lt h
        by_cases hwA : w ∈ cellsOf D.A
        · have hg := D.g_le hz (Nat.le_succ j) hj hwz hwA
          have ha := D.cw_pos hxz
          have ha1 := D.cw_le_one hxz
          have hden : (1 - D.cw z x) * (D.g z (j + 1) w - D.g z j w) + D.cw z x ≠ 0 := by
            have := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hg); linarith
          have hm : D.f z j w + s * (D.f z (j + 1) w - D.f z j w) ∈
              Icc (D.f (leastVertex w) 0 w)
                (D.f (leastVertex w) (D.n (leastVertex w) - 1) w) := by
            obtain ⟨hf0, -⟩ := D.land_zero z hz w ⟨hwz, hwA⟩
            obtain ⟨hfl, -⟩ := D.land_last z hz w ⟨hwz, hwA⟩
            rw [← hf0, ← hfl]
            have h0 := D.f_le hz (Nat.zero_le j) (by omega) hwz hwA
            have hl := D.f_le hz (show j + 1 ≤ D.n z - 1 by omega) (by omega) hwz hwA
            have hΔ := sub_nonneg.2 (D.f_le hz (Nat.le_succ j) hj hwz hwA)
            constructor <;> nlinarith [mul_nonneg hs.1 hΔ, mul_nonneg (sub_nonneg.2 hs.2) hΔ]
          unfold mix
          rw [ih _ h w rfl hwA _ hm, hfg, div_eq_iff hden]
          ring
        · rw [D.mix_of_cw_eq_one (D.cw_eq_one_of_nu hxz (D.nu_eq_zero hwA))]; rfl
      · rfl
    have hsum : ∀ j ∈ Finset.range (D.n z - 1), (D.g z (j + 1) x - D.g z j x) *
        D.lev z j x (D.sfun z j x y) = D.g z j x + (D.g z (j + 1) x - D.g z j x) *
          D.sfun z j x y - D.g z j x := fun j hj ↦ by
      rw [hlev j (by have := Finset.mem_range.1 hj; omega) (D.sfun z j x y) (clamp01_mem _)]; ring
    rw [Finset.sum_congr rfl hsum]
    -- the clamped relative coordinates telescope to `y`
    have hcl : ∀ j ∈ Finset.range (D.n z - 1), D.g z j x + (D.g z (j + 1) x - D.g z j x) *
        D.sfun z j x y - D.g z j x =
        max (D.f z j x) (min y (D.f z (j + 1) x)) - D.f z j x := fun j hj ↦ by
      have hj : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
      rw [← clamp_affine (D.f_lt_succ hz hj hxz), ← hfg]
      unfold sfun
      ring
    have tel := sum_clamp_telescope (fun j ↦ D.f z j x) id y (D.n z - 1)
        fun i j hij hj ↦ D.f_le_on hz hij (by have := D.n_pos z hz; omega) hxz
    simp only [id] at tel
    rw [Finset.sum_congr rfl hcl, tel, min_eq_left hy.2, max_eq_right hy.1, ← hfg]
    ring

/-- The fibre map at a point of the link, telescoped along the cuts over the dual cell of `z`. -/
lemma G_eq_telescope {z : P} (hz : z ∈ D.A) {x : OrdReal P} (h : x ∈ spanned (Ioi z))
    (hA : x ∈ cellsOf D.A) (y : ℝ) :
    D.G x y = D.g z 0 x + ∑ j ∈ Finset.range (D.n z - 1),
      (D.G x (max (D.f z j x) (min y (D.f z (j + 1) x))) - D.g z j x) := by
  have hq₀ : x ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  have hcut : ∀ j < D.n z, D.g z j x = D.G x (D.f z j x) :=
    fun j hj ↦ (D.G_cut hz hq₀ hA hj).symm
  have hs := sum_clamp_telescope (fun j ↦ D.f z j x) (D.G x) y (D.n z - 1)
    fun i j hij hj ↦ D.f_le hz hij (by have := D.n_pos z hz; omega) hq₀ hA
  rw [Finset.sum_congr rfl fun j hj ↦ by
    rw [hcut j (by have := Finset.mem_range.1 hj; omega)], hs, hcut 0 (D.n_pos z hz)]
  simp only [add_sub_cancel]
  -- the clamp does not change the value
  set c := leastVertex x
  have hc : x ∈ dualCell c := rfl
  have hcA : c ∈ D.A := hA
  obtain ⟨hf0, -⟩ := D.land_zero z hz x ⟨hq₀, hA⟩
  obtain ⟨hfl, -⟩ := D.land_last z hz x ⟨hq₀, hA⟩
  rw [hf0, hfl]
  rcases le_or_gt y (D.f c 0 x) with hy | hy
  · rw [min_eq_left (hy.trans (D.f_le_on hcA (Nat.zero_le _)
      (Nat.sub_lt (D.n_pos c hcA) one_pos) hc)), max_eq_left hy, D.G_of_le hcA hc hy,
      D.G_of_le hcA hc le_rfl]
  rcases le_or_gt (D.f c (D.n c - 1) x) y with hy' | hy'
  · rw [min_eq_right hy', max_eq_right (D.f_le_on hcA (Nat.zero_le _)
      (Nat.sub_lt (D.n_pos c hcA) one_pos) hc), D.G_of_ge hcA hc hy', D.G_of_ge hcA hc le_rfl]
  · rw [min_eq_left hy'.le, max_eq_right hy.le]

end CutPair

/-! ### Families of cut pairs -/

/-- **A bound near a parameter**, by the tube lemma: a function continuous over the parameter
space times a compact set is bounded on it, uniformly for parameters near a given one. -/
lemma exists_bound_of_continuousOn {Z : Type*} [TopologicalSpace Z] {X : Type*}
    [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {φ : Z × X → ℝ}
    (hφ : ContinuousOn φ (Prod.snd ⁻¹' K)) (ζ₀ : Z) :
    ∃ B, ∀ᶠ ζ in 𝓝 ζ₀, ∀ x ∈ K, |φ (ζ, x)| ≤ B := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hφ.comp (Continuous.prodMk_right ζ₀).continuousOn fun _ h ↦ h)
  refine ⟨C + 1, ?_⟩
  have hall := hK.eventually_forall_of_forall_eventually
    (x₀ := ζ₀) (P := fun ζ w ↦ w ∈ K → |φ (ζ, w)| ≤ C + 1) fun w hw ↦ ?_
  · filter_upwards [hall] with ζ hζ w hw using hζ w hw hw
  have hc := ((continuous_abs.comp_continuousOn hφ) (ζ₀, w) hw).eventually
    (gt_mem_nhds (lt_add_one (|φ (ζ₀, w)|)))
  filter_upwards [eventually_nhdsWithin_iff.1 hc] with p hp
  intro hpw
  have e1 := hp hpw
  have e2 := hC w hw
  simp only [Function.comp_apply, Real.norm_eq_abs] at e1 e2
  linarith

/-- A **family of cut pairs** over a parameter space `Z`: two systems of cuts over the dual cells
of a lower set `A ⊆ P` for every parameter, with the same numbers of cuts, jointly continuous in
the parameter and the point. -/
structure CutFam (Z : Type*) [TopologicalSpace Z] (P : Type*) [PartialOrder P] where
  /-- The cells of the base. -/
  A : Set P
  isLowerSet_A : IsLowerSet A
  /-- The number of cuts over the dual cell of `z`. -/
  n : P → ℕ
  /-- The first systems of cuts. -/
  f : Z → P → ℕ → OrdReal P → ℝ
  /-- The second systems of cuts. -/
  g : Z → P → ℕ → OrdReal P → ℝ
  n_pos : ∀ z ∈ A, 0 < n z
  continuousOn_f : ∀ z ∈ A, ∀ j, j < n z → ContinuousOn (fun p : Z × OrdReal P ↦ f p.1 z j p.2)
    (Prod.snd ⁻¹' (spanned (Ici z) ∩ cellsOf A))
  continuousOn_g : ∀ z ∈ A, ∀ j, j < n z → ContinuousOn (fun p : Z × OrdReal P ↦ g p.1 z j p.2)
    (Prod.snd ⁻¹' (spanned (Ici z) ∩ cellsOf A))
  /-- The second systems are bounded over each closed dual cell, within the base, uniformly near
  each parameter. -/
  bdd_g : ∀ z ∈ A, ∀ j, j < n z → ∀ ζ₀ : Z, ∃ B, ∀ᶠ ζ in 𝓝 ζ₀,
    ∀ x ∈ spanned (Ici z) ∩ cellsOf A, |g ζ z j x| ≤ B
  f_lt : ∀ ζ, ∀ z ∈ A, ∀ {i j}, i < j → j < n z → ∀ x ∈ dualCell z, f ζ z i x < f ζ z j x
  g_lt : ∀ ζ, ∀ z ∈ A, ∀ {i j}, i < j → j < n z → ∀ x ∈ dualCell z, g ζ z i x < g ζ z j x
  land : ∀ ζ, ∀ z ∈ A, ∀ j, j < n z → ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    ∃ m < n (leastVertex x), f ζ z j x = f ζ (leastVertex x) m x ∧
      g ζ z j x = g ζ (leastVertex x) m x
  land_zero : ∀ ζ, ∀ z ∈ A, ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    f ζ z 0 x = f ζ (leastVertex x) 0 x ∧ g ζ z 0 x = g ζ (leastVertex x) 0 x
  land_last : ∀ ζ, ∀ z ∈ A, ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    f ζ z (n z - 1) x = f ζ (leastVertex x) (n (leastVertex x) - 1) x ∧
      g ζ z (n z - 1) x = g ζ (leastVertex x) (n (leastVertex x) - 1) x

namespace CutFam

variable {Z : Type*} [TopologicalSpace Z] {P : Type*} [PartialOrder P] (D : CutFam Z P)

/-- The cut pair at a parameter. -/
def slice (ζ : Z) : CutPair P where
  A := D.A
  isLowerSet_A := D.isLowerSet_A
  n := D.n
  f := D.f ζ
  g := D.g ζ
  n_pos := D.n_pos
  continuousOn_f z hz j hj :=
    (D.continuousOn_f z hz j hj).comp (Continuous.prodMk_right ζ).continuousOn fun _ h ↦ h
  continuousOn_g z hz j hj :=
    (D.continuousOn_g z hz j hj).comp (Continuous.prodMk_right ζ).continuousOn fun _ h ↦ h
  bdd_g z hz j hj := by
    obtain ⟨B, hB⟩ := D.bdd_g z hz j hj ζ
    exact ⟨B, hB.self_of_nhds⟩
  f_lt := D.f_lt ζ
  g_mono z hz _ _ hij hj x hx := (D.g_lt ζ z hz hij hj x hx).le
  land := D.land ζ
  land_zero := D.land_zero ζ
  land_last := D.land_last ζ

lemma slice_gStrict (ζ : Z) : (D.slice ζ).GStrict := D.g_lt ζ

/-- The points of the total parameter space over a set of `|Δ P|`. -/
def Ov (Z : Type*) (S : Set (OrdReal P)) : Set ((Z × OrdReal P) × ℝ) := {q | q.1.2 ∈ S}

omit [TopologicalSpace Z] in
lemma ov_mono {S S' : Set (OrdReal P)} (h : S ⊆ S') : Ov Z S ⊆ Ov Z S' := fun _ hq ↦ h hq

/-- The point of `|Δ P| × ℝ` of a point of the total parameter space. -/
def pr (q : (Z × OrdReal P) × ℝ) : OrdReal P × ℝ := (q.1.2, q.2)

lemma continuous_pr : Continuous (pr (Z := Z) (P := P)) :=
  (continuous_snd.comp continuous_fst).prodMk continuous_snd

lemma tendsto_pr {S : Set (OrdReal P)} (q₀ : (Z × OrdReal P) × ℝ) :
    Tendsto pr (𝓝[Ov Z S] q₀) (𝓝[S ×ˢ univ] (pr q₀)) :=
  (continuous_pr.continuousWithinAt).tendsto_nhdsWithin fun _ hq ↦ ⟨hq, trivial⟩

lemma cwa_f {z : P} (hz : z ∈ D.A) {i : ℕ} (hi : i < D.n z) {T : Set ((Z × OrdReal P) × ℝ)}
    (hT : T ⊆ Ov Z (spanned (Ici z) ∩ cellsOf D.A)) {q₀ : (Z × OrdReal P) × ℝ}
    (hq₀ : q₀.1.2 ∈ spanned (Ici z) ∩ cellsOf D.A) :
    ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ D.f q.1.1 z i q.1.2) T q₀ :=
  ContinuousWithinAt.comp (f := Prod.fst) (D.continuousOn_f z hz i hi q₀.1 hq₀)
    continuousWithinAt_fst fun _ hq ↦ hT hq

lemma cwa_g {z : P} (hz : z ∈ D.A) {i : ℕ} (hi : i < D.n z) {T : Set ((Z × OrdReal P) × ℝ)}
    (hT : T ⊆ Ov Z (spanned (Ici z) ∩ cellsOf D.A)) {q₀ : (Z × OrdReal P) × ℝ}
    (hq₀ : q₀.1.2 ∈ spanned (Ici z) ∩ cellsOf D.A) :
    ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ D.g q.1.1 z i q.1.2) T q₀ :=
  ContinuousWithinAt.comp (f := Prod.fst) (D.continuousOn_g z hz i hi q₀.1 hq₀)
    continuousWithinAt_fst fun _ hq ↦ hT hq

variable [DecidableEq P] [Fintype P]

/-- The collar weight does not depend on the parameter. -/
lemma cw_slice (ζ ζ' : Z) : (D.slice ζ).cw = (D.slice ζ').cw := rfl

/-- The fibre maps as one function of the parameter, the point and the height. -/
def Gp (q : (Z × OrdReal P) × ℝ) : ℝ := (D.slice q.1.1).G q.1.2 q.2

/-- The `j`-th term of the fibre map. -/
def termF (z : P) (j : ℕ) (q : (Z × OrdReal P) × ℝ) : ℝ := (D.slice q.1.1).termF z j (pr q)

/-- The mix along the radial projection. -/
def mixF (z : P) (j : ℕ) (q : (Z × OrdReal P) × ℝ) : ℝ := (D.slice q.1.1).mixF z j (pr q)

omit [DecidableEq P] [Fintype P] in
/-- **A bound on the target intervals near a parameter.** -/
lemma exists_bound {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) (ζ₀ : Z) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ ζ in 𝓝 ζ₀, ∀ w ∈ spanned (Ici z) ∩ cellsOf D.A,
      D.g ζ z (j + 1) w - D.g ζ z j w ≤ B := by
  obtain ⟨C₁, hC₁⟩ := D.bdd_g z hz (j + 1) hj ζ₀
  obtain ⟨C₀, hC₀⟩ := D.bdd_g z hz j (by omega) ζ₀
  refine ⟨max (C₁ + C₀) 0, le_max_right _ _, ?_⟩
  filter_upwards [hC₁, hC₀] with ζ h₁ h₀ w hw
  have e₁ := (le_abs_self _).trans (h₁ w hw)
  have e₀ := (neg_abs_le _).trans' (neg_le_neg (h₀ w hw))
  exact (by linarith : D.g ζ z (j + 1) w - D.g ζ z j w ≤ C₁ + C₀).trans (le_max_left _ _)

/-- **The mix is continuous** away from the vertex, where the radial projection stays in the
base and the interval and the mixing denominator do not degenerate. -/
lemma continuousWithinAt_mixF {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp (Ov Z (spanned (Ioi z) ∩ cellsOf D.A)))
    {q₀ : (Z × OrdReal P) × ℝ}
    (hq₀ : q₀.1.2 ∈ spanned (Ici z)) (hq₀A : q₀.1.2 ∈ cellsOf D.A) (h1 : coords q₀.1.2 z < 1)
    (hwA : radProj' z q₀.1.2 ∈ cellsOf D.A)
    (hf : D.f q₀.1.1 z (j + 1) q₀.1.2 - D.f q₀.1.1 z j q₀.1.2 ≠ 0)
    (hcd : (D.slice q₀.1.1).nu (radProj' z q₀.1.2) * (1 - coords q₀.1.2 z) +
      coords q₀.1.2 z ≠ 0)
    (hd : (1 - (D.slice q₀.1.1).cw z q₀.1.2) * (D.g q₀.1.1 z (j + 1) (radProj' z q₀.1.2) -
      D.g q₀.1.1 z j (radProj' z q₀.1.2)) + (D.slice q₀.1.1).cw z q₀.1.2 ≠ 0) :
    ContinuousWithinAt (D.mixF z j) (Ov Z (spanned (Ici z) ∩ cellsOf D.A)) q₀ := by
  set ζ₀ := q₀.1.1
  set V := {x | coords x z < 1} ∩ radProj' z ⁻¹' cellsOf D.A
  have hV : IsOpen V :=
    (continuousOn_radProj' z).isOpen_inter_preimage (CutPair.isOpen_coords_lt z)
      (isOpen_cellsOf D.isLowerSet_A)
  set S' := Ov Z (spanned (Ici z) ∩ cellsOf D.A ∩ V)
  have hS' : S' ∈ 𝓝[Ov Z (spanned (Ici z) ∩ cellsOf D.A)] q₀ := by
    refine mem_nhdsWithin.2 ⟨{q | q.1.2 ∈ V}, hV.preimage (continuous_snd.comp continuous_fst),
      ⟨h1, hwA⟩, ?_⟩
    rintro q ⟨hq1, hq2⟩
    exact ⟨hq2, hq1⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS'
  have hS'sub : S' ⊆ Ov Z (spanned (Ici z) ∩ cellsOf D.A) := fun _ hq ↦ hq.1
  have hw : ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ radProj' z q.1.2) S' q₀ :=
    (((continuousOn_radProj' z).continuousAt ((CutPair.isOpen_coords_lt z).mem_nhds h1)).comp
      (f := fun q : (Z × OrdReal P) × ℝ ↦ q.1.2)
      (continuous_snd.comp continuous_fst).continuousAt).continuousWithinAt
  have hpw : ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ (q.1.1, radProj' z q.1.2))
      S' q₀ := continuousWithinAt_fst.fst.prodMk hw
  have hmaps : ∀ q ∈ S', radProj' z q.1.2 ∈ spanned (Ioi z) ∩ cellsOf D.A :=
    fun q hq ↦ ⟨CutPair.radProj'_mem hq.1.1 hq.2.1, hq.2.2⟩
  have hmaps' : ∀ q ∈ S', radProj' z q.1.2 ∈ spanned (Ici z) ∩ cellsOf D.A :=
    fun q hq ↦ ⟨spanned_mono (fun _ h ↦ le_of_lt h) (hmaps q hq).1, (hmaps q hq).2⟩
  have hq₀S : q₀ ∈ S' := ⟨⟨hq₀, hq₀A⟩, h1, hwA⟩
  have hfw : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : (Z × OrdReal P) × ℝ ↦ D.f q.1.1 z i (radProj' z q.1.2)) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp
      (f := fun q : (Z × OrdReal P) × ℝ ↦ (q.1.1, radProj' z q.1.2))
      (g := fun p : Z × OrdReal P ↦ D.f p.1 z i p.2)
      ((D.continuousOn_f z hz i hi) _ (hmaps' q₀ hq₀S)) hpw fun q hq ↦ hmaps' q hq
  have hgw : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : (Z × OrdReal P) × ℝ ↦ D.g q.1.1 z i (radProj' z q.1.2)) S' q₀ :=
    fun i hi ↦ ContinuousWithinAt.comp
      (f := fun q : (Z × OrdReal P) × ℝ ↦ (q.1.1, radProj' z q.1.2))
      (g := fun p : Z × OrdReal P ↦ D.g p.1 z i p.2)
      ((D.continuousOn_g z hz i hi) _ (hmaps' q₀ hq₀S)) hpw fun q hq ↦ hmaps' q hq
  have hfx : ∀ i, i < D.n z → ContinuousWithinAt
      (fun q : (Z × OrdReal P) × ℝ ↦ D.f q.1.1 z i q.1.2) S' q₀ :=
    fun i hi ↦ D.cwa_f hz hi hS'sub ⟨hq₀, hq₀A⟩
  have ha : ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ (D.slice q.1.1).cw z q.1.2)
      S' q₀ := by
    change ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ (D.slice ζ₀).cw z q.1.2) S' q₀
    exact (((D.slice ζ₀).continuousAt_cw h1 hcd).comp
      (f := fun q : (Z × OrdReal P) × ℝ ↦ q.1.2)
      (continuous_snd.comp continuous_fst).continuousAt).continuousWithinAt
  have hs : ContinuousWithinAt
      (fun q : (Z × OrdReal P) × ℝ ↦ (D.slice q.1.1).sfun z j q.1.2 q.2) S' q₀ :=
    continuous_clamp01.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_snd.sub (hfx j (by omega))).div
        ((hfx (j + 1) hj).sub (hfx j (by omega))) hf)
  have harg : ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ ((q.1.1, radProj' z q.1.2),
      D.f q.1.1 z j (radProj' z q.1.2) + (D.slice q.1.1).sfun z j q.1.2 q.2 *
        (D.f q.1.1 z (j + 1) (radProj' z q.1.2) - D.f q.1.1 z j (radProj' z q.1.2))))
      S' q₀ :=
    hpw.prodMk ((hfw j (by omega)).add (hs.mul ((hfw (j + 1) hj).sub (hfw j (by omega)))))
  have hGw : ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦
      (D.slice q.1.1).G (radProj' z q.1.2)
        (D.f q.1.1 z j (radProj' z q.1.2) + (D.slice q.1.1).sfun z j q.1.2 q.2 *
          (D.f q.1.1 z (j + 1) (radProj' z q.1.2) - D.f q.1.1 z j (radProj' z q.1.2))))
      S' q₀ :=
    ContinuousWithinAt.comp (g := D.Gp) (hL _ (hmaps q₀ hq₀S)) harg fun q hq ↦ hmaps q hq
  exact ((hs.mul ha).add ((continuousWithinAt_const.sub ha).mul
    (hGw.sub (hgw j (by omega))))).div
    (((continuousWithinAt_const.sub ha).mul ((hgw (j + 1) hj).sub (hgw j (by omega)))).add ha) hd

lemma Gp_eq_sum {z : P} {q : (Z × OrdReal P) × ℝ} (hq : q.1.2 ∈ dualCell z) :
    D.Gp q = D.g q.1.1 z 0 q.1.2 + ∑ j ∈ Finset.range (D.n z - 1), D.termF z j q :=
  (D.slice q.1.1).Gp_eq_sum (q := pr q) hq

omit [DecidableEq P] [Fintype P] in
lemma continuousWithinAt_sfun [DecidableEq P] [Fintype P] {z : P} (hz : z ∈ D.A) {j : ℕ}
    (hj : j + 1 < D.n z) {T : Set ((Z × OrdReal P) × ℝ)}
    (hT : T ⊆ Ov Z (spanned (Ici z) ∩ cellsOf D.A)) {q₀ : (Z × OrdReal P) × ℝ}
    (hq₀ : q₀.1.2 ∈ spanned (Ici z) ∩ cellsOf D.A)
    (hf : D.f q₀.1.1 z (j + 1) q₀.1.2 - D.f q₀.1.1 z j q₀.1.2 ≠ 0) :
    ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ (D.slice q.1.1).sfun z j q.1.2 q.2)
      T q₀ :=
  continuous_clamp01.continuousAt.comp_continuousWithinAt
    ((continuousWithinAt_snd.sub (D.cwa_f hz (by omega) hT hq₀)).div
      ((D.cwa_f hz hj hT hq₀).sub (D.cwa_f hz (by omega) hT hq₀)) hf)

omit [DecidableEq P] [Fintype P] in
lemma continuousWithinAt_Δg {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    {T : Set ((Z × OrdReal P) × ℝ)} (hT : T ⊆ Ov Z (spanned (Ici z) ∩ cellsOf D.A))
    {q₀ : (Z × OrdReal P) × ℝ} (hq₀ : q₀.1.2 ∈ spanned (Ici z) ∩ cellsOf D.A) :
    ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ D.g q.1.1 z (j + 1) q.1.2 -
      D.g q.1.1 z j q.1.2) T q₀ :=
  (D.cwa_g hz hj hT hq₀).sub (D.cwa_g hz (by omega) hT hq₀)

omit [DecidableEq P] [Fintype P] in
lemma dualCell_ov_subset {z : P} (hz : z ∈ D.A) :
    Ov Z (dualCell z) ⊆ Ov Z (spanned (Ici z) ∩ cellsOf D.A) :=
  fun q h ↦ ⟨CutPair.mem_spanned_of_dualCell h, by
    change leastVertex q.1.2 ∈ D.A
    rw [show leastVertex q.1.2 = z from h]
    exact hz⟩

/-- Continuity of each term over the open dual cell. -/
lemma continuousWithinAt_termF_interior {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp (Ov Z (spanned (Ioi z) ∩ cellsOf D.A))) {q₀ : (Z × OrdReal P) × ℝ}
    (h : q₀.1.2 ∈ dualCell z) : ContinuousWithinAt (D.termF z j) (Ov Z (dualCell z)) q₀ := by
  have hq₀ := CutPair.mem_spanned_of_dualCell h
  have hsub := D.dualCell_ov_subset hz
  have hq₀A : q₀.1.2 ∈ cellsOf D.A := (hsub h).2
  have hf : D.f q₀.1.1 z (j + 1) q₀.1.2 - D.f q₀.1.1 z j q₀.1.2 ≠ 0 :=
    (sub_pos.2 ((D.slice q₀.1.1).f_lt_succ hz hj h)).ne'
  show ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦
    (D.g q.1.1 z (j + 1) q.1.2 - D.g q.1.1 z j q.1.2) *
      (D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2)) _ _
  refine (D.continuousWithinAt_Δg hz hj hsub ⟨hq₀, hq₀A⟩).mul ?_
  have hs := D.continuousWithinAt_sfun hz hj hsub ⟨hq₀, hq₀A⟩ hf
  have hc : Continuous fun q : (Z × OrdReal P) × ℝ ↦ q.1.2 := continuous_snd.comp continuous_fst
  by_cases hA : coords q₀.1.2 z < 1 ∧ radProj' z q₀.1.2 ∈ cellsOf D.A
  · obtain ⟨h1, hwA⟩ := hA
    have hwz := CutPair.lt_leastVertex_radProj' hq₀ h1
    have hg := (D.slice q₀.1.1).g_le hz (Nat.le_succ j) hj (CutPair.mem_spanned_Ici_of_lt hwz)
      hwA
    have hd : (1 - (D.slice q₀.1.1).cw z q₀.1.2) * ((D.slice q₀.1.1).g z (j + 1)
        (radProj' z q₀.1.2) - (D.slice q₀.1.1).g z j (radProj' z q₀.1.2)) +
        (D.slice q₀.1.1).cw z q₀.1.2 ≠ 0 := by
      have := mul_nonneg (sub_nonneg.2 ((D.slice q₀.1.1).cw_le_one h)) (sub_nonneg.2 hg)
      linarith [(D.slice q₀.1.1).cw_pos h]
    have hev : (fun q : (Z × OrdReal P) × ℝ ↦
        (D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2))
        =ᶠ[𝓝[Ov Z (dualCell z)] q₀] D.mixF z j := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (((CutPair.isOpen_coords_lt z).preimage hc).mem_nhds h1), self_mem_nhdsWithin]
        with q hq1 hq2
      exact (D.slice q.1.1).lev_eq_mixF (CutPair.mem_spanned_of_dualCell hq2) hq1 q.2
    exact ((D.continuousWithinAt_mixF hz hj hL hq₀ hq₀A h1 hwA hf
      ((D.slice q₀.1.1).cw_den_pos h).ne' hd).mono hsub).congr_of_eventuallyEq hev
      ((D.slice q₀.1.1).lev_eq_mixF hq₀ h1 q₀.2)
  · -- at the vertex, or where the radial projection leaves the base
    have hcase : coords q₀.1.2 z = 1 ∨ radProj' z q₀.1.2 ∉ cellsOf D.A := by
      by_cases h1 : coords q₀.1.2 z < 1
      · exact Or.inr fun hw ↦ hA ⟨h1, hw⟩
      · exact Or.inl (le_antisymm (CutPair.coords_le_one _ _) (not_lt.1 h1))
    have hval : (D.slice q₀.1.1).lev z j q₀.1.2 ((D.slice q₀.1.1).sfun z j q₀.1.2 q₀.2) =
        (D.slice q₀.1.1).sfun z j q₀.1.2 q₀.2 := (D.slice q₀.1.1).lev_eq_of_cw h hcase _
    obtain ⟨B, hB0, hB⟩ := D.exists_bound hz hj q₀.1.1
    have hcw := ((D.slice q₀.1.1).tendsto_cw_one (q₀ := pr q₀) hz h hcase).comp
      (tendsto_pr (Z := Z) (S := dualCell z) q₀)
    have hbd : Tendsto (fun q : (Z × OrdReal P) × ℝ ↦
        (1 - (D.slice q₀.1.1).cw z q.1.2) * B / (D.slice q₀.1.1).cw z q.1.2)
        (𝓝[Ov Z (dualCell z)] q₀) (𝓝 0) := by
      have := ((hcw.const_sub 1).mul_const B).div hcw one_ne_zero
      simp only [sub_self, zero_mul, div_one] at this
      exact this
    have hB' : ∀ᶠ q in 𝓝[Ov Z (dualCell z)] q₀, ∀ w ∈ spanned (Ici z) ∩ cellsOf D.A,
        D.g q.1.1 z (j + 1) w - D.g q.1.1 z j w ≤ B :=
      (((continuous_fst.comp continuous_fst).tendsto q₀).mono_left nhdsWithin_le_nhds).eventually
        hB
    have hdiff : Tendsto (fun q : (Z × OrdReal P) × ℝ ↦
        (D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2) -
          (D.slice q.1.1).sfun z j q.1.2 q.2) (𝓝[Ov Z (dualCell z)] q₀) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [self_mem_nhdsWithin, hB'] with q hq hqB
      rw [Real.norm_eq_abs]
      exact (D.slice q.1.1).abs_lev_sub_le hz hj hq hB0 hqB (clamp01_mem _)
    have := hs.tendsto.add hdiff
    simp only [add_sub_cancel, add_zero] at this
    show Tendsto _ _ (𝓝 ((D.slice q₀.1.1).lev z j q₀.1.2 ((D.slice q₀.1.1).sfun z j q₀.1.2 q₀.2)))
    rw [hval]
    exact this

lemma continuousWithinAt_interior {z : P} (hz : z ∈ D.A)
    (hL : ContinuousOn D.Gp (Ov Z (spanned (Ioi z) ∩ cellsOf D.A)))
    {q₀ : (Z × OrdReal P) × ℝ} (h : q₀.1.2 ∈ dualCell z) :
    ContinuousWithinAt D.Gp (Ov Z (dualCell z)) q₀ := by
  have hsum : ContinuousWithinAt (fun q : (Z × OrdReal P) × ℝ ↦ D.g q.1.1 z 0 q.1.2 +
      ∑ j ∈ Finset.range (D.n z - 1), D.termF z j q) (Ov Z (dualCell z)) q₀ := by
    refine ContinuousWithinAt.add ?_ ?_
    · exact D.cwa_g hz (D.n_pos z hz) (D.dualCell_ov_subset hz) (D.dualCell_ov_subset hz h)
    · exact tendsto_finsetSum _ fun j hj ↦
        D.continuousWithinAt_termF_interior hz (by have := Finset.mem_range.1 hj; omega) hL h
  exact hsum.congr (fun q hq ↦ D.Gp_eq_sum hq) (D.Gp_eq_sum h)

/-- The limit of each term at a point of the link in the base. -/
lemma tendsto_termF_boundary {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z)
    (hL : ContinuousOn D.Gp (Ov Z (spanned (Ioi z) ∩ cellsOf D.A))) {q₀ : (Z × OrdReal P) × ℝ}
    (h : q₀.1.2 ∈ spanned (Ioi z)) (hA : q₀.1.2 ∈ cellsOf D.A) :
    Tendsto (D.termF z j) (𝓝[Ov Z (dualCell z)] q₀)
      (𝓝 ((D.slice q₀.1.1).G q₀.1.2 (max ((D.slice q₀.1.1).f z j q₀.1.2)
        (min q₀.2 ((D.slice q₀.1.1).f z (j + 1) q₀.1.2))) - (D.slice q₀.1.1).g z j q₀.1.2)) := by
  have hq₀ : q₀.1.2 ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  have hsub := D.dualCell_ov_subset hz
  have hfle := (D.slice q₀.1.1).f_le hz (Nat.le_succ j) hj hq₀ hA
  have hgle := (D.slice q₀.1.1).g_le hz (Nat.le_succ j) hj hq₀ hA
  have h0 := coords_apply_eq_zero_of_mem_spanned_Ioi h
  have hc : Continuous fun q : (Z × OrdReal P) × ℝ ↦ q.1.2 := continuous_snd.comp continuous_fst
  by_cases hdeg : (D.slice q₀.1.1).g z j q₀.1.2 = (D.slice q₀.1.1).g z (j + 1) q₀.1.2
  · -- a collapsing interval: the term tends to `0`
    have hfdeg := ((D.slice q₀.1.1).f_eq_iff_g_eq (D.slice_gStrict _) hz hj hq₀ hA).2 hdeg
    have htgt : (D.slice q₀.1.1).G q₀.1.2 (max ((D.slice q₀.1.1).f z j q₀.1.2)
        (min q₀.2 ((D.slice q₀.1.1).f z (j + 1) q₀.1.2))) - (D.slice q₀.1.1).g z j q₀.1.2 = 0 := by
      rw [← hfdeg, max_eq_left (min_le_right _ _),
        (D.slice q₀.1.1).G_cut hz hq₀ hA (j := j) (by change j < D.n z; omega), sub_self]
    rw [htgt]
    have hΔ : Tendsto (fun q : (Z × OrdReal P) × ℝ ↦ D.g q.1.1 z (j + 1) q.1.2 -
        D.g q.1.1 z j q.1.2) (𝓝[Ov Z (dualCell z)] q₀) (𝓝 0) := by
      have := (D.continuousWithinAt_Δg hz hj hsub ⟨hq₀, hA⟩).tendsto
      have e : D.g q₀.1.1 z (j + 1) q₀.1.2 - D.g q₀.1.1 z j q₀.1.2 = 0 := by
        rw [sub_eq_zero]; exact hdeg.symm
      rw [← e]
      exact this
    refine squeeze_zero_norm' ?_ (hΔ.norm.trans (by rw [norm_zero]))
    filter_upwards [self_mem_nhdsWithin] with q hq
    show ‖((D.slice q.1.1).g z (j + 1) q.1.2 - (D.slice q.1.1).g z j q.1.2) *
      (D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2)‖ ≤
      ‖(D.slice q.1.1).g z (j + 1) q.1.2 - (D.slice q.1.1).g z j q.1.2‖
    rw [norm_mul]
    have hl : (D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2) ∈
        Icc (0 : ℝ) 1 :=
      (D.slice q.1.1).lev_mem hz hj hq ((D.slice q.1.1).hw_of z q.1.2) (clamp01_mem _)
    have : ‖(D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hl.1]; exact hl.2
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  · have hgpos := lt_of_le_of_ne hgle hdeg
    have hfpos : (D.slice q₀.1.1).f z j q₀.1.2 < (D.slice q₀.1.1).f z (j + 1) q₀.1.2 :=
      lt_of_le_of_ne hfle fun he ↦
        hdeg (((D.slice q₀.1.1).f_eq_iff_g_eq (D.slice_gStrict _) hz hj hq₀ hA).1 he)
    have hw₀ := CutPair.radProj'_of_mem_Ioi h
    have h1 : coords q₀.1.2 z < 1 := by rw [h0]; exact zero_lt_one
    have hc0 : (D.slice q₀.1.1).cw z q₀.1.2 = 0 := by rw [CutPair.cw, h0, zero_div]
    have hcd : (D.slice q₀.1.1).nu (radProj' z q₀.1.2) * (1 - coords q₀.1.2 z) +
        coords q₀.1.2 z ≠ 0 := by
      rw [hw₀, h0, sub_zero, mul_one, add_zero]; exact ((D.slice q₀.1.1).nu_pos hA).ne'
    have hd : (1 - (D.slice q₀.1.1).cw z q₀.1.2) * ((D.slice q₀.1.1).g z (j + 1)
        (radProj' z q₀.1.2) - (D.slice q₀.1.1).g z j (radProj' z q₀.1.2)) +
        (D.slice q₀.1.1).cw z q₀.1.2 ≠ 0 := by
      rw [hw₀, hc0]; simp only [sub_zero, one_mul, add_zero]; exact (sub_pos.2 hgpos).ne'
    have hmix := (D.continuousWithinAt_mixF hz hj hL hq₀ hA h1 (hw₀.symm ▸ hA)
      (sub_pos.2 hfpos).ne' hcd hd).mono hsub
    have hev : D.termF z j =ᶠ[𝓝[Ov Z (dualCell z)] q₀]
        fun q ↦ (D.g q.1.1 z (j + 1) q.1.2 - D.g q.1.1 z j q.1.2) * D.mixF z j q := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (((CutPair.isOpen_coords_lt z).preimage hc).mem_nhds h1), self_mem_nhdsWithin]
        with q hq1 hq2
      show ((D.slice q.1.1).g z (j + 1) q.1.2 - (D.slice q.1.1).g z j q.1.2) *
        (D.slice q.1.1).lev z j q.1.2 ((D.slice q.1.1).sfun z j q.1.2 q.2) = _
      rw [(D.slice q.1.1).lev_eq_mixF (CutPair.mem_spanned_of_dualCell hq2) hq1 q.2]
      rfl
    refine Tendsto.congr' hev.symm ?_
    have hval : ((D.slice q₀.1.1).g z (j + 1) q₀.1.2 - (D.slice q₀.1.1).g z j q₀.1.2) *
        (D.slice q₀.1.1).mixF z j (q₀.1.2, q₀.2) =
        (D.slice q₀.1.1).G q₀.1.2 (max ((D.slice q₀.1.1).f z j q₀.1.2)
          (min q₀.2 ((D.slice q₀.1.1).f z (j + 1) q₀.1.2))) - (D.slice q₀.1.1).g z j q₀.1.2 := by
      unfold CutPair.mixF CutPair.mix CutPair.sfun
      simp only
      rw [hc0, hw₀, ← CutPair.clamp_affine hfpos]
      have : (D.slice q₀.1.1).g z (j + 1) q₀.1.2 - (D.slice q₀.1.1).g z j q₀.1.2 ≠ 0 :=
        (sub_pos.2 hgpos).ne'
      field_simp
      ring_nf
    rw [← hval]
    exact (D.continuousWithinAt_Δg hz hj hsub ⟨hq₀, hA⟩).mul hmix

/-- **The fibre maps are continuous at the link**, from inside the dual cell, over the base. -/
lemma continuousWithinAt_boundary {z : P} (hz : z ∈ D.A)
    (hL : ContinuousOn D.Gp (Ov Z (spanned (Ioi z) ∩ cellsOf D.A)))
    {q₀ : (Z × OrdReal P) × ℝ} (h : q₀.1.2 ∈ spanned (Ioi z)) (hA : q₀.1.2 ∈ cellsOf D.A) :
    ContinuousWithinAt D.Gp (Ov Z (dualCell z)) q₀ := by
  have hq₀ : q₀.1.2 ∈ spanned (Ici z) := spanned_mono (fun _ h ↦ le_of_lt h) h
  unfold ContinuousWithinAt
  rw [show D.Gp q₀ = _ from (D.slice q₀.1.1).G_eq_telescope hz h hA q₀.2]
  have hsum := tendsto_finsetSum (Finset.range (D.n z - 1)) fun j hj ↦
    D.tendsto_termF_boundary hz (j := j) (by have := Finset.mem_range.1 hj; omega) hL h hA
  have hg0 : Tendsto (fun q : (Z × OrdReal P) × ℝ ↦ D.g q.1.1 z 0 q.1.2)
      (𝓝[Ov Z (dualCell z)] q₀) (𝓝 (D.g q₀.1.1 z 0 q₀.1.2)) :=
    D.cwa_g hz (D.n_pos z hz) (D.dualCell_ov_subset hz) ⟨hq₀, hA⟩
  refine (hg0.add hsum).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (D.Gp_eq_sum hq).symm

omit [DecidableEq P] [Fintype P] in
/-- Continuity over a finite union of closed pieces, at a point of the base, from continuity over
the parts of the pieces in the base. -/
lemma continuousWithinAt_of_pieces {g : (Z × OrdReal P) × ℝ → ℝ} {ι : Type*} [Finite ι]
    (K : ι → Set (OrdReal P)) (hK : ∀ i, IsClosed (K i)) {q : (Z × OrdReal P) × ℝ}
    (hq : q.1.2 ∈ cellsOf D.A)
    (h : ∀ i, q.1.2 ∈ K i → ContinuousWithinAt g (Ov Z (K i ∩ cellsOf D.A)) q) :
    ContinuousWithinAt g (Ov Z (⋃ i, K i)) q := by
  have hc : Continuous fun q : (Z × OrdReal P) × ℝ ↦ q.1.2 := continuous_snd.comp continuous_fst
  have hO : IsOpen (Ov Z (cellsOf D.A)) := (isOpen_cellsOf D.isLowerSet_A).preimage hc
  have hU : Ov Z (cellsOf D.A) ∈ 𝓝 q := hO.mem_nhds hq
  have hUn : Ov Z (⋃ i, K i) = ⋃ i, Ov Z (K i) := by ext; simp [Ov]
  rw [hUn, ContinuousWithinAt,
    (locallyFinite_of_finite fun i ↦ Ov Z (K i)).nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases hi : q.1.2 ∈ K i
  · have := h i hi
    have hint : Ov Z (K i ∩ cellsOf D.A) = Ov Z (K i) ∩ Ov Z (cellsOf D.A) := rfl
    rwa [hint, continuousWithinAt_inter hU] at this
  · have hC : IsClosed (Ov Z (K i)) := (hK i).preimage hc
    have hcl : q ∉ closure (Ov Z (K i)) := by rw [hC.closure_eq]; exact hi
    exact continuousWithinAt_of_notMem_closure hcl

/-- **Continuity over the closed dual cells**, within the base, by induction from the vertices. -/
theorem continuousOn_Ici (z : P) (hz : z ∈ D.A) :
    ContinuousOn D.Gp (Ov Z (spanned (Ici z) ∩ cellsOf D.A)) := by
  induction z using WellFoundedGT.induction with
  | _ z ih =>
  have hc : Continuous fun q : (Z × OrdReal P) × ℝ ↦ q.1.2 := continuous_snd.comp continuous_fst
  have hL : ContinuousOn D.Gp (Ov Z (spanned (Ioi z) ∩ cellsOf D.A)) := by
    intro q hq
    have hqA : q.1.2 ∈ cellsOf D.A := hq.2
    refine ContinuousWithinAt.mono ?_ (ov_mono inter_subset_left)
    rw [CutPair.spanned_Ioi_eq_iUnion]
    refine D.continuousWithinAt_of_pieces _ (fun _ ↦ isClosed_spanned _) hqA fun c hc ↦ ?_
    have hcA : c.1 ∈ D.A := D.isLowerSet_A (hc (leastVertex_mem q.1.2)) hqA
    exact ih c.1 c.2 hcA q ⟨hc, hqA⟩
  intro q hq
  obtain ⟨hx, hxA⟩ := hq
  rcases (CutPair.spanned_Ici_eq z ▸ hx : q.1.2 ∈ dualCell z ∪ spanned (Ioi z)) with h | h
  · refine ContinuousWithinAt.mono_of_mem_nhdsWithin (D.continuousWithinAt_interior hz hL h) ?_
    have hT : Tendsto (fun q : (Z × OrdReal P) × ℝ ↦ q.1.2)
        (𝓝[Ov Z (spanned (Ici z) ∩ cellsOf D.A)] q) (𝓝[spanned (Ici z)] q.1.2) :=
      hc.continuousWithinAt.tendsto_nhdsWithin fun _ h ↦ h.1
    exact hT (CutPair.dualCell_mem_nhdsWithin h)
  · refine ((D.continuousWithinAt_boundary hz hL h hxA).union (hL _ ⟨h, hxA⟩)).mono ?_
    intro q' hq'
    obtain ⟨hx', hx'A⟩ := hq'
    rcases (CutPair.spanned_Ici_eq z ▸ hx' : q'.1.2 ∈ dualCell z ∪ spanned (Ioi z)) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hx'A⟩

/-- **The fibre maps are jointly continuous in the parameter, the point and the height**, over
the base (DD Obs 4.97). -/
theorem continuousOn_Gp : ContinuousOn D.Gp (Ov Z (cellsOf D.A)) := by
  intro q hqA
  have := D.continuousWithinAt_of_pieces (fun c : P ↦ spanned (Ici c))
    (fun _ ↦ isClosed_spanned _) hqA fun c hc ↦
      D.continuousOn_Ici c (D.isLowerSet_A (hc (leastVertex_mem q.1.2)) hqA) q ⟨hc, hqA⟩
  have hall : Ov Z (⋃ c : P, spanned (Ici c)) = univ :=
    eq_univ_of_forall fun q' ↦ by
      show q'.1.2 ∈ ⋃ c : P, spanned (Ici c)
      exact mem_iUnion.2 ⟨leastVertex q'.1.2, fun c hc ↦ leastVertex_le _ hc⟩
  rw [hall] at this
  exact this.mono (subset_univ _)

/-- **The fibre maps are jointly continuous** when the base is everything. -/
theorem continuous_Gp (hA : D.A = univ) : Continuous D.Gp := by
  have := D.continuousOn_Gp
  have hU : Ov Z (cellsOf D.A) = univ := eq_univ_of_forall fun q ↦ by
    show leastVertex q.1.2 ∈ D.A
    rw [hA]; trivial
  rw [hU] at this
  exact continuousOn_univ.1 this

end CutFam

end FCT.Mesh.Interp
