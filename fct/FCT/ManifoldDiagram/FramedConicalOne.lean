module

public import FCT.ManifoldDiagram.FramedConical
public import FCT.ManifoldDiagram.LinkCrit
public import FCT.Coarsening.ClassifyRealize

/-!
# Framed conicality in dimension one (MD arXiv:2208.13758, Thm. 2.3.3 for `n = 1`)

MD Thm. 2.3.3 says that a stratification is framed conical everywhere (MD Defn. 2.1.3) iff its
normalized stratified truss is a combinatorial manifold diagram (MD Defn. 2.2.10).  This file
proves it for stratifications refined by an open 1-mesh.  Both sides reduce to the same condition
on labels: at each point, the strata on its two sides either both have the label of the point
or both differ from it.

* `NMesh.FramedEmb.ofTop`: a framed embedding of the open interval, given by its top map.
* **`NMesh.framedConicalAt_one_iff`**: if `Z₁ ⊆ ℝ` is open and `f` is `a` just left of `z` and `b`
  just right of `z`, then `f` is framed conical at `z` iff `a = f z ↔ b = f z`.  Either `f` is
  constant near `z` (a `1`-cube neighbourhood), or `z` is the cone point of the cone on the
  two-point link.  Conversely, in a `0`-cube neighbourhood the cone point lies in the closure of
  both sides and is conservative, so both sides differ from it.
* `MeshFamily.eventually_below_left`, `eventually_below_right`, `MeshFamily.lt_iff_sheet`: the
  sheets of a 1-mesh next to a point, and the strict entrance order of the sheets.
  `MeshFamily.fibStr_isOpen`: open 1-mesh bundles have open entrance path 1-trusses.
* **`NMesh.forall_framedConicalAt_iff_linkCrit`**: for a stratification refined by an open
  1-mesh, framed conicality everywhere is the link criterion (`LSTower.LinkCrit`) at every cell
  of the stratified entrance path truss.
* **`NMesh.IsNormalizedOf.framedConical_iff_coneCrit_one`**,
  **`NMesh.IsNormalizedOf.framedConical_iff_isCombMDiag_one`**: Thm. 2.3.3 for `n = 1`.  The
  link criterion passes along the coarsening to the normalized truss
  (`LSTower.Coarsening.forall_linkCrit_iff`), where it is the cone criterion
  (`LSTower.coneCrit_iff_linkCrit`).
* **`NMesh.exists_framedConical_iff_coneCrit_one`**: the same from the truss side, through the
  realization of DD arXiv:2112.14700 Thm 5.4 (`exists_isNormalizedOf_of_isEPNormal`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss

namespace FCT.Mesh

namespace NMesh

variable {Z : ∀ k : Fin 2, Set (Fin k → ℝ)}

/-- A framed embedding of the open interval, given by its top map (the bottom stage is a point). -/
def FramedEmb.ofTop {w : Fin 0 → ℝ} (hw : w ∈ Z 0) (φ : openCube 1 → Z (Fin.last 1))
    (hφ : IsOpenEmbedding φ) : FramedEmb Z where
  φ := Fin.lastCases (motive := fun k : Fin 2 => openCube k → Z k) φ
    (Fin.cases (motive := fun j : Fin 1 => openCube j.castSucc → Z j.castSucc)
      (fun _ => ⟨w, hw⟩) fun j => j.elim0)
  framed k hk _ := by
    obtain rfl : k = 0 := by omega
    exact Subsingleton.elim _ _
  isOpenEmbedding := by rw [Fin.lastCases_last]; exact hφ

lemma FramedEmb.ofTop_last {w : Fin 0 → ℝ} (hw : w ∈ Z 0) (φ : openCube 1 → Z (Fin.last 1))
    (hφ : IsOpenEmbedding φ) : (FramedEmb.ofTop hw φ hφ).φ (Fin.last 1) = φ :=
  Fin.lastCases_last

lemma isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  have : openCube n = Set.univ.pi fun _ => Ioo (-1 : ℝ) 1 := by
    ext v; simp [openCube]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- Points of the line as points of `ℝ¹`. -/
lemma fin_one_eq (v : Fin 1 → ℝ) : v = fun _ => v 0 := funext fun i => by
  rw [Subsingleton.elim i 0]

/-- The radial path `t ↦ t • q` reaches the centre of the cube. -/
lemma zero_mem_closure_smul {m : ℕ} (q : openCube m) (S : Set (openCube m))
    (hS : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ h : t • q.1 ∈ openCube m, (⟨_, h⟩ : openCube m) ∈ S)
    (h0 : (0 : Fin m → ℝ) ∈ openCube m) : (⟨0, h0⟩ : openCube m) ∈ closure S := by
  have hc : ∀ j : ℕ, (1 / ((j : ℝ) + 1)) • q.1 ∈ openCube m := fun j i => by
    have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hj' : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    obtain ⟨h₁, h₂⟩ := q.2 i
    simp only [Pi.smul_apply, smul_eq_mul, mem_Ioo]
    constructor <;> nlinarith
  refine mem_closure_of_tendsto (f := fun j : ℕ => (⟨_, hc j⟩ : openCube m)) (b := atTop) ?_
    (Eventually.of_forall fun j => hS _ (by positivity) ?_ (hc j))
  · rw [tendsto_subtype_rng]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const q.1
    rwa [zero_smul] at this
  · rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

variable {I : Type*} {f : Z (Fin.last 1) → I}

/-- **Framed conicality in dimension one.**  If `Z₁ ⊆ ℝ` is open and `f` takes the constant value
`a` just left of `z` and `b` just right of `z`, then `f` is framed conical at `z` iff
`a = f z ↔ b = f z`. -/
theorem framedConicalAt_one_iff (hZ0 : (Z 0).Nonempty) (hZ : IsOpen (Z (Fin.last 1)))
    {z : Z (Fin.last 1)} {a b : I}
    (ha : ∀ᶠ t in 𝓝[<] (z.1 (0 : Fin 1)), ∀ h : (fun _ => t) ∈ Z (Fin.last 1), f ⟨_, h⟩ = a)
    (hb : ∀ᶠ t in 𝓝[>] (z.1 (0 : Fin 1)), ∀ h : (fun _ => t) ∈ Z (Fin.last 1), f ⟨_, h⟩ = b) :
    FramedConicalAt Z f z ↔ (a = f z ↔ b = f z) := by
  set y := z.1 (0 : Fin 1)
  have hev : Continuous fun t : ℝ => (fun _ : Fin 1 => t) := continuous_pi fun _ => continuous_id
  constructor
  · rintro ⟨k, m, hkm, J, g, U, hg, hs, hcons, p₀, hp₀, hpz⟩
    -- points on either side of `z` in the image of the neighbourhood
    have hV : IsOpen (Subtype.val '' range (U.φ (Fin.last 1))) :=
      hZ.isOpenMap_subtypeVal _ U.isOpenEmbedding.isOpen_range
    have hzV : (fun _ : Fin 1 => y) ∈ Subtype.val '' range (U.φ (Fin.last 1)) :=
      ⟨z, ⟨p₀, hpz⟩, fin_one_eq z.1⟩
    have hnV : ∀ᶠ t in 𝓝 y, (fun _ : Fin 1 => t) ∈ Subtype.val '' range (U.φ (Fin.last 1)) :=
      hev.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV)
    have side : ∀ {c : I} {l : Filter ℝ} [l.NeBot], l ≤ 𝓝 y → (∀ᶠ t in l, t ≠ y) →
        (∀ᶠ t in l, ∀ h : (fun _ => t) ∈ Z (Fin.last 1), f ⟨_, h⟩ = c) →
        ∃ q : openCube 1, U.φ _ q ≠ z ∧ f (U.φ _ q) = c := by
      intro c l _ hl hne hc
      obtain ⟨t, ⟨w, ⟨q, rfl⟩, hw⟩, hty, htc⟩ := ((hnV.filter_mono hl).and (hne.and hc)).exists
      refine ⟨q, fun he => hty ?_, ?_⟩
      · have := congrFun hw (0 : Fin 1)
        rw [he] at this
        exact this.symm
      · rw [← htc (hw ▸ (U.φ _ q).2)]
        congr 1
        exact Subtype.ext hw
    obtain ⟨qa, hqa, hfa⟩ := side nhdsWithin_le_nhds
      (eventually_nhdsWithin_of_forall fun t ht => ne_of_lt ht) ha
    obtain ⟨qb, hqb, hfb⟩ := side nhdsWithin_le_nhds
      (eventually_nhdsWithin_of_forall fun t ht => ne_of_gt ht) hb
    rw [← hfa, ← hfb, ← hpz]
    rcases k with _ | _ | k
    · -- `0`-cube times a cone: both sides differ from the cone point
      obtain rfl : m = 1 := by omega
      have hp0 : p₀.1 = 0 := funext fun j => hp₀ j (Nat.zero_le _)
      have hdiff : ∀ q : openCube 1, U.φ (Fin.last 1) q ≠ U.φ (Fin.last 1) p₀ →
          f (U.φ (Fin.last 1) q) ≠ f (U.φ (Fin.last 1) p₀) := by
        intro q hq he
        have hq0 : (fun i : Fin 1 => q.1 ⟨0 + i, by have := i.isLt; omega⟩) ≠ 0 := by
          intro h0
          apply hq
          congr 1
          refine Subtype.ext (funext fun j => ?_)
          rw [hp0, ← congrFun h0 j]
          exact congrArg q.1 (Fin.ext (by simp))
        have hcl : p₀ ∈ closure {r | coneLabel 0 1 hkm g r = coneLabel 0 1 hkm g q} := by
          have e : p₀ = ⟨0, hp0 ▸ p₀.2⟩ := Subtype.ext hp0
          rw [e]
          refine zero_mem_closure_smul q _ (fun t ht _ _ => ?_) _
          exact hg.smul _ t ht
        have := hcons p₀ q hcl he.symm
        change g (fun i : Fin 1 => p₀.1 ⟨0 + i, by have := i.isLt; omega⟩) = g _ at this
        rw [show (fun i : Fin 1 => p₀.1 ⟨0 + i, by have := i.isLt; omega⟩) = 0 from
          funext fun i => congrFun hp0 _, hg.zero] at this
        exact hg.ne_zero _ hq0 this.symm
      exact iff_of_false (hdiff qa (hpz ▸ hqa)) (hdiff qb (hpz ▸ hqb))
    · -- `1`-cube: `f` is constant on the neighbourhood
      obtain rfl : m = 0 := by omega
      have hconst : ∀ q, f (U.φ _ q) = f (U.φ _ p₀) := fun q =>
        hs q p₀ (congrArg g (Subsingleton.elim _ _))
      exact iff_of_true (hconst qa) (hconst qb)
    · omega
  · intro hab
    -- a radius on which `f` is `a` on the left, `b` on the right, inside `Z₁`
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hZ z.1 z.2
    obtain ⟨l, hl, hla⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ha
    obtain ⟨u, hu, hub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
    have hl : l < y := hl
    have hu : y < u := hu
    set ε := min ε₀ (min (y - l) (u - y)) with hεdef
    have hε : 0 < ε := lt_min hε₀ (lt_min (by linarith) (by linarith))
    have hε₁ : ε ≤ ε₀ := min_le_left _ _
    have hε₂ : ε ≤ y - l := (min_le_right _ _).trans (min_le_left _ _)
    have hε₃ : ε ≤ u - y := (min_le_right _ _).trans (min_le_right _ _)
    have hmem : ∀ p : openCube 1, (fun _ : Fin 1 => y + ε * p.1 0) ∈ Z (Fin.last 1) := by
      intro p
      refine hball ((dist_pi_lt_iff hε₀).2 fun i => ?_)
      have hzi : z.1 i = y := by rw [Subsingleton.elim i 0]
      rw [hzi, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε]
      obtain ⟨h₁, h₂⟩ := p.2 0
      have : |p.1 0| < 1 := abs_lt.2 ⟨h₁, h₂⟩
      nlinarith
    let φ : openCube 1 → Z (Fin.last 1) := fun p => ⟨_, hmem p⟩
    have hφ : IsOpenEmbedding φ := by
      rw [← IsOpenEmbedding.of_comp_iff φ hZ.isOpenEmbedding_subtypeVal]
      let A : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).trans
        (((Homeomorph.mulLeft₀ ε hε.ne').trans (Homeomorph.addLeft y)).trans
          (Homeomorph.funUnique (Fin 1) ℝ).symm)
      have e : Subtype.val ∘ φ = A ∘ Subtype.val := rfl
      rw [e]
      exact A.isOpenEmbedding.comp (isOpen_openCube 1).isOpenEmbedding_subtypeVal
    have h0 : (0 : Fin 1 → ℝ) ∈ openCube 1 := fun _ => by simp
    have hφ0 : φ ⟨0, h0⟩ = z := Subtype.ext (by
      change (fun _ : Fin 1 => y + ε * 0) = z.1
      rw [mul_zero, add_zero, fin_one_eq z.1])
    have hval : ∀ p : openCube 1, f (φ p) =
        if p.1 0 < 0 then a else if 0 < p.1 0 then b else f z := by
      intro p
      obtain ⟨h₁, h₂⟩ := p.2 0
      split_ifs with hn hp
      · exact hla ⟨by nlinarith, by nlinarith⟩ (hmem p)
      · exact hub ⟨by nlinarith, by nlinarith⟩ (hmem p)
      · have : p = ⟨0, h0⟩ := Subtype.ext (by
          rw [fin_one_eq p.1, show p.1 0 = 0 by linarith [not_lt.1 hn, not_lt.1 hp]]; rfl)
        rw [this, hφ0]
    obtain ⟨w, hw⟩ := hZ0
    let U := FramedEmb.ofTop hw φ hφ
    have hU : U.φ (Fin.last 1) = φ := FramedEmb.ofTop_last hw φ hφ
    by_cases hfa : a = f z
    · -- `f` is constant near `z`: a `1`-cube neighbourhood
      have hfb : b = f z := hab.1 hfa
      refine ⟨1, 0, rfl, PUnit, fun _ => none, U, ⟨rfl, fun v hv => absurd
        (Subsingleton.elim v 0) hv, fun _ _ _ => rfl⟩, fun p q _ => ?_, fun _ _ _ _ => rfl,
        ⟨0, h0⟩, fun j hj => absurd j.isLt (by omega), by rw [hU, hφ0]⟩
      rw [hU, hval, hval]
      split_ifs <;> simp_all
    · -- `z` is a cone point on the two-point link
      have hfb : b ≠ f z := fun h => hfa (hab.2 h)
      let G : ℝ → Option Bool := fun s => if s < 0 then some false else if 0 < s then some true
        else none
      have hG0 : ∀ s, G s = none ↔ s = 0 := by
        intro s
        simp only [G]
        split_ifs with h₁ h₂ <;> simp <;> [linarith; linarith; linarith [not_lt.1 h₁, not_lt.1 h₂]]
      have hcone : IsConeStrat fun v : Fin 1 → ℝ => G (v 0) := by
        refine ⟨(hG0 0).2 rfl, fun v hv h => hv ?_, fun v t ht => ?_⟩
        · rw [fin_one_eq v, (hG0 _).1 h]; rfl
        · change G (t * v 0) = G (v 0)
          rcases lt_trichotomy (v 0) 0 with h | h | h
          · have : t * v 0 < 0 := mul_neg_of_pos_of_neg ht h
            simp [G, h, this]
          · simp [G, h]
          · have : 0 < t * v 0 := mul_pos ht h
            simp [G, h, this, not_lt.2 h.le, not_lt.2 this.le]
      have hlab : ∀ p : openCube 1, coneLabel 0 1 rfl (fun v : Fin 1 → ℝ => G (v 0)) p =
          G (p.1 0) := fun _ => rfl
      have hfv : ∀ p : openCube 1, f (U.φ _ p) =
          match G (p.1 0) with | none => f z | some false => a | some true => b := by
        intro p
        rw [hU, hval]
        simp only [G]
        split_ifs <;> rfl
      -- the closure of a cone stratum lies in its closed half
      have hhalf : ∀ (p : openCube 1) (C : Set ℝ), IsClosed C → ∀ c,
          (∀ s, G s = c → s ∈ C) → p ∈ closure {r : openCube 1 | G (r.1 0) = c} → p.1 0 ∈ C := by
        intro p C hC c hc hp
        have hcl : IsClosed ((fun r : openCube 1 => r.1 0) ⁻¹' C) :=
          hC.preimage ((continuous_apply 0).comp continuous_subtypeVal)
        exact (closure_minimal (t := (fun r : openCube 1 => r.1 0) ⁻¹' C) (fun r hr => hc _ hr) hcl) hp
      refine ⟨0, 1, rfl, Bool, fun v => G (v 0), U, hcone, fun p q hpq => ?_, fun p q hp he => ?_,
        ⟨0, h0⟩, fun _ _ => rfl, by rw [hU, hφ0]⟩
      · rw [hfv, hfv]
        change G (p.1 0) = G (q.1 0) at hpq
        rw [hpq]
      · change p ∈ closure {r : openCube 1 | G (r.1 0) = G (q.1 0)} at hp
        change G (p.1 0) = G (q.1 0)
        rw [hfv, hfv] at he
        rcases hq : G (q.1 0) with _ | _ | _
        · rw [hq] at hp
          exact (hG0 _).2 (hhalf p {0} isClosed_singleton none (fun s hs => (hG0 s).1 hs) hp)
        · rw [hq] at hp he
          have hle : p.1 0 ≤ 0 := hhalf p (Iic 0) isClosed_Iic _ (fun s hs => by
            simp only [G] at hs; split_ifs at hs with h₁ <;> simp_all [le_of_lt]) hp
          revert he
          simp only [G]
          split_ifs with h₁ h₂ <;> intro he
          · rfl
          · exact absurd hle (not_le.2 h₂)
          · exact absurd he.symm hfa
        · rw [hq] at hp he
          have hge : 0 ≤ p.1 0 := hhalf p (Ici 0) isClosed_Ici _ (fun s hs => by
            simp only [G] at hs; split_ifs at hs with h₁ h₂ <;> simp_all [le_of_lt]) hp
          revert he
          simp only [G]
          split_ifs with h₁ h₂ <;> intro he
          · exact absurd hge (not_le.2 h₁)
          · rfl
          · exact absurd he.symm hfb

end NMesh

/-! ### Open 1-meshes near a point -/

namespace MeshFamily

variable (F : MeshFamily pointStrat.{0, 0})

/-- Just left of `y`, the number of cuts below is that of `y`, and there is no cut. -/
lemma eventually_below_left (y : ℝ) :
    ∀ᶠ w in 𝓝[<] y, F.below () w = F.below () y ∧ w ∉ F.cutSet () := by
  have h1 : ∀ᶠ w in 𝓝[<] y, ∀ i ∈ Finset.range (F.ncut ()),
      (F.cut () i () < w ↔ F.cut () i () < y) ∧ F.cut () i () ≠ w := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : F.cut () i () < y
    · filter_upwards [Ioo_mem_nhdsLT hi] with w hw
      exact ⟨iff_of_true hw.1 hi, hw.1.ne⟩
    · filter_upwards [self_mem_nhdsWithin] with w (hw : w < y)
      exact ⟨iff_of_false (fun h => hi (h.trans hw)) hi, fun h => hi (h ▸ hw)⟩
  filter_upwards [h1] with w hw
  refine ⟨?_, fun hm => ?_⟩
  · unfold below
    congr 1
    exact Finset.filter_congr fun i hi => (hw i hi).1
  · obtain ⟨i, hi, he⟩ := F.mem_cutSet.1 hm
    exact (hw i (Finset.mem_range.2 hi)).2 he

/-- Just right of `y`, the number of cuts below is that of `y`, plus one if `y` is a cut, and
there is no cut. -/
lemma eventually_below_right (y : ℝ) :
    ∀ᶠ w in 𝓝[>] y, F.below () w = F.below () y + (if y ∈ F.cutSet () then 1 else 0) ∧
      w ∉ F.cutSet () := by
  have h1 : ∀ᶠ w in 𝓝[>] y, ∀ i ∈ Finset.range (F.ncut ()),
      (F.cut () i () < w ↔ F.cut () i () ≤ y) ∧ F.cut () i () ≠ w := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : F.cut () i () ≤ y
    · filter_upwards [self_mem_nhdsWithin] with w (hw : y < w)
      exact ⟨iff_of_true (hi.trans_lt hw) hi, (hi.trans_lt hw).ne⟩
    · push Not at hi
      filter_upwards [Ioo_mem_nhdsGT hi] with w hw
      exact ⟨iff_of_false (fun h => lt_asymm h hw.2) (not_le.2 hi), hw.2.ne'⟩
  filter_upwards [h1] with w hw
  refine ⟨?_, fun hm => ?_⟩
  · have e : F.below () w =
        ((Finset.range (F.ncut ())).filter fun i => F.cut () i () ≤ y).card := by
      unfold below
      congr 1
      exact Finset.filter_congr fun i hi => (hw i hi).1
    rw [e, below]
    have hsplit : ((Finset.range (F.ncut ())).filter fun i => F.cut () i () ≤ y) =
        ((Finset.range (F.ncut ())).filter fun i => F.cut () i () < y) ∪
          ((Finset.range (F.ncut ())).filter fun i => F.cut () i () = y) := by
      rw [← Finset.filter_or]
      exact Finset.filter_congr fun i _ => le_iff_lt_or_eq
    rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun i _ h h' => h.ne h')]
    congr 1
    split_ifs with hy
    · obtain ⟨i, hi, he⟩ := F.mem_cutSet.1 hy
      rw [Finset.card_eq_one]
      refine ⟨i, Finset.ext fun j => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hje⟩
        exact F.cut_injective hj hi (hje.trans he.symm)
      · rintro rfl
        exact ⟨hi, he⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hje
      exact hy (F.mem_cutSet.2 ⟨j, Finset.mem_range.1 hj, hje⟩)
  · obtain ⟨i, hi, he⟩ := F.mem_cutSet.1 hm
    exact (hw i (Finset.mem_range.2 hi)).2 he

/-- **The strict entrance order on the sheets of a 1-mesh**: an interval sheet below an adjacent
cut. -/
lemma lt_iff_sheet {t u : FPos F.tot} :
    t < u ↔ t.1.2 % 2 = 0 ∧ (u.1.2 = t.1.2 + 1 ∨ u.1.2 + 1 = t.1.2) := by
  rw [lt_iff_le_and_ne, FPos.le_def]
  have e := F.entr_same_iff isEntrAntisymm_pointStrat (s := ()) (k := t.1.2) (k' := u.1.2) t.2 u.2
  have hne : t ≠ u ↔ t.1.2 ≠ u.1.2 := not_congr
    ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)⟩
  rw [hne]
  change Entr F.tot ((), t.1.2) ((), u.1.2) ∧ _ ↔ _
  rw [e]
  unfold FibRel
  omega

/-- **The fibres of the entrance path 1-truss bundle of an open 1-mesh bundle are open.** -/
lemma fibStr_isOpen {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}
    [Fact (IsEntrAntisymm σ)] {G : MeshFamily σ} (hO : G.IsOpenBundle) (x : FPos σ) :
    (G.fibStr x).IsOpen := by
  obtain ⟨b, hb⟩ := x.2
  have hb : σ b = x.1 := hb
  have hlo : ¬ G.loClosed x.1 := by rw [← hb]; exact (hO.2 b).1
  have hhi : ¬ G.hiClosed x.1 := by rw [← hb]; exact (hO.2 b).2
  have hmin : G.minH x.1 = 0 := by simp [minH, hlo]
  have hmax : G.maxH x.1 = 2 * G.ncut x.1 := by simp [maxH, hhi]
  intro a ha
  rw [fibStr_dim] at ha
  have hodd : ht a % 2 = 1 := by
    split_ifs at ha with h
    · exact absurd ha (by decide)
    · omega
  have hm := ht_mem a
  rw [hmin, hmax] at hm
  refine ⟨⟨Fib.mk x (k := ht a - 1) (by omega) (by omega), ?_⟩,
    ⟨Fib.mk x (k := ht a + 1) (by omega) (by omega), ?_⟩⟩
  · rw [fibStr_fLT, ht_mk]; omega
  · rw [fibStr_fLT, ht_mk]; omega

end MeshFamily

namespace NMesh

/-- The 1-mesh with a single family over the point. -/
abbrev mk1 (F : MeshFamily pointStrat.{0, 0}) : NMesh 1 := ⟨F, PUnit.unit⟩

variable {Z : ∀ k : Fin 2, Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last 1) → I}
  [Fact (IsEntrAntisymm f)]

/-- **Framed conicality of a stratification refined by an open 1-mesh is the link criterion on
its stratified entrance path truss.** -/
theorem forall_framedConicalAt_iff_linkCrit (F : MeshFamily pointStrat.{0, 0})
    (hM : (mk1 F).HasEntrBundles) (hR : (mk1 F).Refines Z f) (hO : F.IsOpenBundle) :
    (∀ z, FramedConicalAt Z f z) ↔ ∀ e, ((mk1 F).strTruss hM hR).LinkCrit e := by
  set S := (mk1 F).strTruss hM hR
  let Φ : F.total ≃ₜ Z (Fin.last 1) := (mk1 F).zHomeo hR.supp
  have hlo : ¬ F.loClosed () := (hO.2 ()).1
  have hhi : ¬ F.hiClosed () := (hO.2 ()).2
  have hsupp : ∀ w, w ∈ F.supp () ↔ F.lo () < w ∧ w < F.hi () := fun w => by
    simp only [MeshFamily.supp, pointStrat]
    constructor
    · rintro ⟨h₁ | h₁, h₂ | h₂⟩
      exacts [⟨h₁, h₂⟩, absurd h₂.1 hhi, absurd h₁.1 hlo, absurd h₁.1 hlo]
    · rintro ⟨h₁, h₂⟩; exact ⟨.inl h₁, .inl h₂⟩
  have hmemZ : ∀ v : Fin 1 → ℝ, v ∈ Z (Fin.last 1) ↔ ((), v 0) ∈ F.total := fun v =>
    (hR.supp (Fin.last 1) v).symm.trans ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, MeshTower.mem_zero _ _⟩⟩
  have hZ0 : (Z 0).Nonempty := ⟨Fin.elim0, (hR.supp 0 _).1 (MeshTower.mem_zero _ _)⟩
  have hZ : IsOpen (Z (Fin.last 1)) := by
    have : Z (Fin.last 1) = (fun v : Fin 1 → ℝ => v 0) ⁻¹' Ioo (F.lo ()) (F.hi ()) := by
      ext v; rw [hmemZ]; exact hsupp _
    rw [this]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  -- points of the mesh and of `Z₁`
  have hΦ : ∀ (q : F.total), (Φ q).1 (0 : Fin 1) = q.1.2 := fun _ => rfl
  have hΦz : ∀ (z : Z (Fin.last 1)) (hz : ((), z.1 (0 : Fin 1)) ∈ F.total),
      Φ ⟨_, hz⟩ = z := fun z hz => Subtype.ext ((fin_one_eq _).trans (by
    rw [hΦ]; exact (fin_one_eq z.1).symm))
  have hlab : ∀ q : F.total, S.label.obj (FPos.of F.tot q) = FPos.of f (Φ q) := fun q =>
    Subtype.ext (hR.strat _ _ (FPos.strat_rep _))
  have hlab_iff : ∀ q q' : F.total, S.label.obj (FPos.of F.tot q) = S.label.obj (FPos.of F.tot q') ↔
      f (Φ q) = f (Φ q') := fun q q' => by
    rw [hlab, hlab]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hstrat : ∀ q q' : F.total, F.tot q = F.tot q' → f (Φ q) = f (Φ q') := fun q q' h =>
    hR.strat q q' h
  -- the side values of `f` at a point
  have key : ∀ z : Z (Fin.last 1), FramedConicalAt Z f z ↔ S.LinkCrit
      (FPos.of F.tot ⟨_, (hmemZ z.1).1 z.2⟩) := by
    intro z
    set y := z.1 (0 : Fin 1)
    have hyz : ((), y) ∈ F.total := (hmemZ z.1).1 z.2
    set q : F.total := ⟨_, hyz⟩
    have hqz : Φ q = z := hΦz z hyz
    have hy : F.lo () < y ∧ y < F.hi () := (hsupp y).1 hyz
    have hnear : ∀ᶠ w in 𝓝 y, ((), w) ∈ F.total := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw using (hsupp w).2 hw
    set c := if y ∈ F.cutSet () then 1 else 0
    have hhy : F.height () y = 2 * F.below () y + c := rfl
    obtain ⟨wl, ⟨hwl, hwlc⟩, hwlm⟩ :=
      ((F.eventually_below_left y).and (hnear.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨wr, ⟨hwr, hwrc⟩, hwrm⟩ :=
      ((F.eventually_below_right y).and (hnear.filter_mono nhdsWithin_le_nhds)).exists
    set ql : F.total := ⟨_, hwlm⟩
    set qr : F.total := ⟨_, hwrm⟩
    have htl : F.tot ql = ((), 2 * F.below () y) := by
      change ((), F.height () wl) = _
      rw [F.height_even_of_notMem hwlc, hwl]
    have htr : F.tot qr = ((), 2 * F.below () y + 2 * c) := by
      change ((), F.height () wr) = _
      rw [F.height_even_of_notMem hwrc, hwr, mul_add]
    have hside : ∀ (l : Filter ℝ) (q₀ : F.total), (∀ᶠ w in l, ∀ hw : ((), w) ∈ F.total,
        F.tot ⟨_, hw⟩ = F.tot q₀) → (∀ᶠ w in l, ((), w) ∈ F.total) →
        ∀ᶠ w in l, ∀ h : (fun _ : Fin 1 => w) ∈ Z (Fin.last 1), f ⟨_, h⟩ = f (Φ q₀) := by
      intro l q₀ ht _
      filter_upwards [ht] with w hw h
      rw [← hstrat _ _ (hw ((hmemZ _).1 h))]
      exact congrArg f (Subtype.ext (fin_one_eq (Φ ⟨((), w), (hmemZ _).1 h⟩).1).symm)
    rw [framedConicalAt_one_iff hZ0 hZ
      (hside _ ql (by
        filter_upwards [F.eventually_below_left y] with w hw hwm
        rw [htl]
        change ((), F.height () w) = _
        rw [F.height_even_of_notMem hw.2, hw.1]) (hnear.filter_mono nhdsWithin_le_nhds))
      (hside _ qr (by
        filter_upwards [F.eventually_below_right y] with w hw hwm
        rw [htr]
        change ((), F.height () w) = _
        rw [F.height_even_of_notMem hw.2, hw.1, mul_add]) (hnear.filter_mono nhdsWithin_le_nhds))]
    rw [← hqz]
    -- the sheets strictly below the sheet of `y`
    have hbelow : ∀ t : FPos F.tot, t < FPos.of F.tot q ↔ c = 1 ∧
        (t = FPos.of F.tot ql ∨ t = FPos.of F.tot qr) := by
      intro t
      rw [F.lt_iff_sheet]
      change _ ∧ (F.height () y = _ ∨ F.height () y + 1 = _) ↔ _
      have hc : c = 0 ∨ c = 1 := by simp only [c]; split_ifs <;> simp
      have hext : ∀ u : FPos F.tot, t = u ↔ t.1.2 = u.1.2 := fun u =>
        ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)⟩
      rw [hext, hext]
      change _ ↔ _ ∧ (t.1.2 = (F.tot ql).2 ∨ t.1.2 = (F.tot qr).2)
      rw [htl, htr, hhy]
      dsimp only
      omega
    constructor
    · intro h t t' ht ht'
      obtain ⟨hc1, htt⟩ := (hbelow t).1 ht
      obtain ⟨-, htt'⟩ := (hbelow t').1 ht'
      have hl := (hlab_iff ql q).2
      have hr := (hlab_iff qr q).2
      rcases htt with rfl | rfl <;> rcases htt' with rfl | rfl
      · exact Iff.rfl
      · exact ⟨fun e => hr (h.1 ((hlab_iff ql q).1 e)), fun e => hl (h.2 ((hlab_iff qr q).1 e))⟩
      · exact ⟨fun e => hl (h.2 ((hlab_iff qr q).1 e)), fun e => hr (h.1 ((hlab_iff ql q).1 e))⟩
      · exact Iff.rfl
    · intro h
      by_cases hc1 : c = 1
      · have := h _ _ ((hbelow _).2 ⟨hc1, .inl rfl⟩) ((hbelow _).2 ⟨hc1, .inr rfl⟩)
        rw [hlab_iff, hlab_iff] at this
        exact this
      · have hc0 : c = 0 := by simp only [c] at hc1 ⊢; split_ifs at hc1 ⊢ <;> simp_all
        have e₁ : f (Φ ql) = f (Φ q) := hstrat _ _ (by
          rw [htl]; change _ = ((), F.height () y); rw [hhy, hc0, add_zero])
        have e₂ : f (Φ qr) = f (Φ q) := hstrat _ _ (by
          rw [htr]; change _ = ((), F.height () y); rw [hhy, hc0])
        exact iff_of_true e₁ e₂
  constructor
  · intro h e
    obtain ⟨q, rfl⟩ : ∃ q : F.total, FPos.of F.tot q = e := ⟨e.rep, FPos.of_rep e⟩
    exact (key (Φ q)).1 (h _)
  · intro h z
    exact (key z).2 (h _)

/-- **The stratified entrance path truss of an open 1-mesh is fibrewise open.** -/
theorem isFibOpen_strTruss_mk1 (F : MeshFamily pointStrat.{0, 0})
    (hM : (mk1 F).HasEntrBundles) (hR : (mk1 F).Refines Z f) (hO : F.IsOpenBundle) :
    ((mk1 F).strTruss hM hR).tower.IsFibOpen :=
  ⟨trivial, fun x => MeshFamily.fibStr_isOpen hO x⟩

/-- **MD Thm. 2.3.3 in dimension one** (MD arXiv:2208.13758): a stratification of an open subset
of `ℝ`, refined by an open 1-mesh, with a normalized stratified truss `N`, is framed conical
everywhere iff `N` satisfies the cone criterion at every cell. -/
theorem IsNormalizedOf.framedConical_iff_coneCrit_one
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 1 (FPos f)}
    (hN : IsNormalizedOf True Z f N) : (∀ z, FramedConicalAt Z f z) ↔ ∀ x, N.ConeCrit x := by
  obtain ⟨-, -, ⟨F, ⟨⟩⟩, hM, hR, -, hMo, c, -⟩ := hN
  have : Subsingleton (PartOrd.of (FPos pointStrat.{0, 0})) :=
    ⟨MeshFamily.fpos_pointStrat_subsingleton⟩
  exact (forall_framedConicalAt_iff_linkCrit F hM hR (hMo trivial).1).trans
    (c.forall_linkCrit_iff.trans (forall_congr' fun x => (N.coneCrit_iff_linkCrit x).symm))

end NMesh

end FCT.Mesh

namespace FCT.Mesh.NMesh

open FCT.Truss

variable {Z : ∀ k : Fin 2, Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last 1) → I}
  [Fact (IsEntrAntisymm f)]

/-- **MD Thm. 2.3.3 in dimension one, with combinatorial manifold diagrams** (MD
arXiv:2208.13758, Defn. 2.2.10): a stratification of an open subset of `ℝ`, refined by an open
1-mesh, is framed conical everywhere iff its normalized stratified truss is a combinatorial
manifold diagram.  The truss is automatically stratified, fibrewise open and normal; the content
is combinatorial conicality at every cell. -/
theorem IsNormalizedOf.framedConical_iff_isCombMDiag_one
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 1 (FPos f)}
    (hN : IsNormalizedOf True Z f N) : (∀ z, FramedConicalAt Z f z) ↔ N.IsCombMDiag := by
  obtain ⟨hS, hEP, ⟨F, ⟨⟩⟩, hM, hR, -, hMo, c, -⟩ := id hN
  have hO : N.tower.IsFibOpen :=
    c.isCoarsening.isFibOpen (isFibOpen_strTruss_mk1 F hM hR (hMo trivial).1)
  rw [hN.framedConical_iff_coneCrit_one]
  refine ⟨fun h => ⟨hS, hO, LSTower.isNormal_iff_forall_isIso.2 fun R =>
    hEP R (R.map.isEP_of_isFibOpen hO), fun x => (N.isCombConicalAt_iff hO x).2 (h x)⟩,
    fun h x => (N.isCombConicalAt_iff hO x).1 (h.2.2.2 x)⟩

end FCT.Mesh.NMesh

namespace FCT.Mesh.NMesh

open FCT.Truss

/-- The link criterion only sees whether labels agree, so it is invariant under injective
relabellings. -/
lemma linkCrit_mapLabel_iff {B : PartOrd.{0}} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (A : LSTower B 1 P) (θ : P ≃o Q) (x : A.top) :
    (A.mapLabel θ.monotone.functor).LinkCrit x ↔ A.LinkCrit x :=
  forall₄_congr fun _ _ _ _ => iff_congr θ.injective.eq_iff θ.injective.eq_iff

/-- **MD Thm. 2.3.3 in dimension one, from the truss side** (MD arXiv:2208.13758): every
DD-normalized open stratified 1-truss `N` is, after relabelling along `θ`, the normalized truss of
a flat framed stratification `f` (its realization, DD arXiv:2112.14700 Thm 5.4), and `f` is framed
conical everywhere iff `N` satisfies the cone criterion at every cell. -/
theorem exists_framedConical_iff_coneCrit_one {P : Type*} [PartialOrder P]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 1 P} (hS : N.IsStrat) (hN : N.IsEPNormal)
    (ho : N.tower.toTower.IsOpen) :
    ∃ (Z : ∀ k : Fin 2, Set (Fin k → ℝ)) (f : Z (Fin.last 1) → P) (_ : Fact (IsEntrAntisymm f))
      (θ : FPos f ≃o P), IsNormalizedOf True Z f (N.mapLabel θ.symm.monotone.functor) ∧
        ((∀ z, FramedConicalAt Z f z) ↔ ∀ x, N.ConeCrit x) := by
  obtain ⟨Z, f, _, θ, hZ⟩ := exists_isNormalizedOf_of_isEPNormal True hS hN fun _ => ho
  have : Subsingleton (PartOrd.of (FPos pointStrat.{0, 0})) :=
    ⟨MeshFamily.fpos_pointStrat_subsingleton⟩
  refine ⟨Z, f, inferInstance, θ, hZ, (hZ.framedConical_iff_coneCrit_one).trans ?_⟩
  exact forall_congr' fun x => ((LSTower.coneCrit_iff_linkCrit _ x).trans
    (linkCrit_mapLabel_iff N θ.symm x)).trans (N.coneCrit_iff_linkCrit x).symm

end FCT.Mesh.NMesh
