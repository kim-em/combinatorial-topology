module

public import FCT.ManifoldDiagram.TameOne

/-!
# Box stars (MD arXiv:2208.13758, Obs. 2.3.2)

The shrunk-star submesh of an open mesh at a point `z` (`NMesh.starMesh`) has shrinking data chosen
level by level.  This file chooses them so that the supports of the shrunk star are a product box
`∏ (cᵢ - εᵢ, cᵢ + εᵢ)` around the flat coordinates `c` of `z`, with radii as small as wanted.  The
radii are chosen from the top level down: the bounds of a level are constant over the box of the
levels below only if that box is small enough.

* `MeshFamily.bandTop_le_and_le_bandIn`: over the base point of a point `p₀`, the cuts of the open
  star of the sheet of `p₀` all pass through `p₀`.
* **`MeshFamily.exists_shrinkData_const`**: shrinking data equal to given constants `lo < hi` on a
  closed set where the constants are admissible (an Urysohn convex combination with any shrinking
  data).
* `MeshTower.mem_starTower_succ_iff`: membership in the shrunk-star tower, level by level.
* **`MeshTower.exists_boxChoice`**: for every `ρ > 0` there are radii `0 < εᵢ ≤ ρ` and an open
  neighbourhood `W` of the base point of `z` such that, for every closed `K ⊆ W`, some shrinking
  choice makes the stages of the shrunk-star tower over any star base with image in `K` the
  products of the boxes of radii `ε` around the flat coordinates of `z`.
* **`NMesh.exists_boxStar`**: for an open `n`-mesh, a `StarChoice` whose shrunk star has the box
  `∏ (cᵢ - εᵢ, cᵢ + εᵢ)` as supports.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

universe u v

namespace FCT.Mesh

namespace MeshFamily

/-! ### The cuts of the open star over the base point -/

section Center

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {F : MeshFamily σ} (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)

/-- **The cuts of the open star of the sheet of `p₀` over the base point of `p₀` pass through
`p₀`.** -/
theorem cut_eq_of_starBand (p₀ : F.total) {j : ℕ}
    (h₁ : (starBand hO hE (FPos.of F.tot p₀)).a (σ p₀.1.1) ≤ j)
    (h₂ : j < (starBand hO hE (FPos.of F.tot p₀)).a (σ p₀.1.1) +
      (starBand hO hE (FPos.of F.tot p₀)).c (σ p₀.1.1)) :
    F.cut (σ p₀.1.1) j p₀.1.1 = p₀.1.2 := by
  set x' := FPos.of F.tot p₀
  set b := p₀.1.1
  have hle := (starBand hO hE x').le (σ b)
  have hj : j < F.ncut (σ b) := by omega
  have hmem : (b, F.cut (σ b) j b) ∈ F.total := F.cut_mem b hj
  have hht : F.height b (F.cut (σ b) j b) = 2 * j + 1 := F.height_eq_odd_iff.2 ⟨hj, rfl⟩
  have hb : FPos.of σ b ≤ F.fproj x' := le_rfl
  let e : F.Fib (FPos.of σ b) := ⟨FPos.of F.tot ⟨_, hmem⟩, rfl⟩
  have he : ht e = 2 * j + 1 := hht
  rw [starBand_a] at h₁
  rw [starBand_a, starBand_c] at h₂
  have hex : e.1 ≤ x' := (le_iff_starHeights hO hE x' hb e).2 ⟨by omega, by omega⟩
  have hrel : FibRel (ht e) (ht (Fib.self x' : F.Fib (F.fproj x'))) :=
    Fib.le_iff.1 (show e ≤ (Fib.self x' : F.Fib (F.fproj x')) from hex)
  have hx : ht (Fib.self x' : F.Fib (F.fproj x')) = F.height b p₀.1.2 := rfl
  rw [he, hx] at hrel
  have h : F.height b p₀.1.2 = 2 * j + 1 := by
    rcases hrel with h | ⟨h, -⟩
    · exact h
    · omega
  exact (F.height_eq_odd_iff.1 h).2.symm

/-- **Over the base point of `p₀`, the open star of the sheet of `p₀` has its extreme cuts at
`p₀`** (or no cuts): `bandTop ≤ p₀ ≤ bandIn`. -/
theorem bandTop_le_and_le_bandIn (p₀ : F.total) :
    bandTop (starBand hO hE (FPos.of F.tot p₀)) p₀.1.1 ≤ p₀.1.2 ∧
      p₀.1.2 ≤ bandIn (starBand hO hE (FPos.of F.tot p₀)) p₀.1.1 := by
  have hband := ((fpos_le_iff_band hO hE (FPos.of F.tot p₀) p₀).1 le_rfl).2
  by_cases hc : (starBand hO hE (FPos.of F.tot p₀)).c (σ p₀.1.1) = 0
  · simp only [bandTop, bandIn, hc, ↓reduceIte]
    exact ⟨hband.1.le, hband.2.le⟩
  · simp only [bandTop, bandIn, hc, ↓reduceIte]
    exact ⟨(cut_eq_of_starBand hO hE p₀ (by omega) (by omega)).le,
      (cut_eq_of_starBand hO hE p₀ le_rfl (by omega)).ge⟩

end Center

/-! ### Shrinking data constant on a closed set -/

section Const

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {F : MeshFamily σ} (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle) (hL : F.HasSingularLimits) (hfin : (range F.tot).Finite)
  (hfinσ : (range σ).Finite)

/-- The constants `lo < hi` are admissible shrinking bounds at `b`. -/
def ShrinkAdm (lo hi : ℝ) (b : B) : Prop :=
  bandLo (starBand hO hE x') b < lo ∧ lo < bandIn (starBand hO hE x') b ∧
    bandTop (starBand hO hE x') b < hi ∧ hi < bandHi (starBand hO hE x') b

include hB hL hfin hfinσ in
/-- **Admissibility of constant bounds is an open condition on the base star.** -/
theorem isOpen_shrinkAdm (lo hi : ℝ) :
    IsOpen {b | b ∈ starSet (F.fproj x') ∧ ShrinkAdm hO hE x' lo hi b} := by
  rw [isOpen_iff_mem_nhds]
  rintro b ⟨hb, h₁, h₂, h₃, h₄⟩
  have hlo := hB.continuous_lo
  have hhi := hB.continuous_hi
  filter_upwards [(isOpen_starSet hfinσ _).mem_nhds hb,
    eventually_bandLo_lt hO hE x' hfin hlo hhi hb h₁,
    eventually_lt_bandIn hO hE x' hB hL hfin hfinσ hlo hhi hb h₂,
    eventually_bandTop_lt hO hE x' hB hL hfin hfinσ hlo hhi hb h₃,
    eventually_lt_bandHi hO hE x' hfin hlo hhi hb h₄] with b' g₀ g₁ g₂ g₃ g₄
  exact ⟨g₀, g₁, g₂, g₃, g₄⟩

omit [Fact (IsEntrAntisymm σ)] in
lemma convex_lt {a x y t : ℝ} (hx : a < x) (hy : a < y) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    a < t * x + (1 - t) * y := by
  rcases h₀.lt_or_eq with h | h
  · nlinarith [mul_pos h (sub_pos.2 hx), mul_nonneg (sub_nonneg.2 h₁) (sub_pos.2 hy).le]
  · subst h; linarith

omit [Fact (IsEntrAntisymm σ)] in
lemma convex_gt {a x y t : ℝ} (hx : x < a) (hy : y < a) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    t * x + (1 - t) * y < a := by
  rcases h₀.lt_or_eq with h | h
  · nlinarith [mul_pos h (sub_pos.2 hx), mul_nonneg (sub_nonneg.2 h₁) (sub_pos.2 hy).le]
  · subst h; linarith

include hB hL hfin hfinσ in
/-- **Shrinking data equal to given constants on a closed set** where the constants are
admissible: the convex combination, by an Urysohn function, of the constants and any shrinking
data. -/
theorem exists_shrinkData_const [TopologicalSpace.MetrizableSpace B] {K : Set B} (hK : IsClosed K)
    (hKs : K ⊆ starSet (F.fproj x')) {b₀ : B} (hb₀ : b₀ ∈ K) {lo hi : ℝ} (hlh : lo < hi)
    (hadm : ∀ b ∈ K, ShrinkAdm hO hE x' lo hi b) :
    ∃ E : ShrinkData (starBand hO hE x') (starSet (F.fproj x')),
      ∀ b : starSet (F.fproj x'), b.1 ∈ K → E.lo b = lo ∧ E.hi b = hi := by
  classical
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (starSet (F.fproj x'))
  set D := starBand hO hE x'
  have hb₀s : b₀ ∈ starSet (F.fproj x') := hKs hb₀
  have hband : (lo + hi) / 2 ∈ Ioo (bandLo D b₀) (bandHi D b₀) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hadm b₀ hb₀
    exact ⟨by linarith, by linarith⟩
  obtain ⟨E₀, -⟩ := exists_shrinkData hO hE x' hB hL hfin hfinσ ⟨b₀, hb₀s⟩ hband
  set V : Set (starSet (F.fproj x')) := (↑) ⁻¹' {b | b ∈ starSet (F.fproj x') ∧ ShrinkAdm hO hE x' lo hi b}
  have hV : IsOpen V := (isOpen_shrinkAdm hO hE x' hB hL hfin hfinσ lo hi).preimage
    continuous_subtypeVal
  have hKX : IsClosed (((↑) : starSet (F.fproj x') → B) ⁻¹' K) := hK.preimage continuous_subtypeVal
  obtain ⟨φ, hφ₀, hφ₁, hφI⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hKX
    (by
      rw [Set.disjoint_left]
      intro b hb hbK
      exact hb ⟨b.2, hadm b.1 hbK⟩)
  let lo' : C(starSet (F.fproj x'), ℝ) := ⟨fun b => φ b * lo + (1 - φ b) * E₀.lo b, by fun_prop⟩
  let hi' : C(starSet (F.fproj x'), ℝ) := ⟨fun b => φ b * hi + (1 - φ b) * E₀.hi b, by fun_prop⟩
  have key : ∀ b : starSet (F.fproj x'), (φ b = 0 ∨ ShrinkAdm hO hE x' lo hi b.1) := fun b => by
    by_cases hb : b ∈ V
    · exact Or.inr hb.2
    · exact Or.inl (hφ₀ hb)
  refine ⟨⟨lo', hi', fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩,
    fun b hb => ⟨?_, ?_⟩⟩
  · rcases key b with h | h
    · change bandLo D b < φ b * lo + (1 - φ b) * E₀.lo b
      rw [h]; simpa using E₀.bandLo_lt b
    · exact convex_lt h.1 (E₀.bandLo_lt b) (hφI b).1 (hφI b).2
  · rcases key b with h | h
    · change φ b * lo + (1 - φ b) * E₀.lo b < bandIn D b
      rw [h]; simpa using E₀.lt_bandIn b
    · exact convex_gt h.2.1 (E₀.lt_bandIn b) (hφI b).1 (hφI b).2
  · rcases key b with h | h
    · change bandTop D b < φ b * hi + (1 - φ b) * E₀.hi b
      rw [h]; simpa using E₀.bandTop_lt b
    · exact convex_lt h.2.2.1 (E₀.bandTop_lt b) (hφI b).1 (hφI b).2
  · rcases key b with h | h
    · change φ b * hi + (1 - φ b) * E₀.hi b < bandHi D b
      rw [h]; simpa using E₀.lt_bandHi b
    · exact convex_gt h.2.2.2 (E₀.lt_bandHi b) (hφI b).1 (hφI b).2
  · change φ b * lo + (1 - φ b) * E₀.lo b < φ b * hi + (1 - φ b) * E₀.hi b
    have := E₀.lo_lt_hi b
    have h0 := (hφI b).1
    have h1 := (hφI b).2
    have := convex_lt (a := 0) (sub_pos.2 hlh) (sub_pos.2 this) h0 h1
    linarith
  · change φ b * lo + (1 - φ b) * E₀.lo b = lo
    have h : φ b = 1 := hφ₁ hb
    rw [h]; ring
  · change φ b * hi + (1 - φ b) * E₀.hi b = hi
    have h : φ b = 1 := hφ₁ hb
    rw [h]; ring

end Const

end MeshFamily

end FCT.Mesh

namespace FCT.Mesh

namespace MeshTower

open MeshFamily

/-! ### Flat coordinates of the top point -/

/-- The base component of the flattening of a top point is its base point. -/
theorem topFlat_fst : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → (z : T.TopSp) → (T.topFlat z).1.1 = T.baseMap z
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, ⟨_, T⟩, z => by
    change ((T.topFlat z).1.1).1.1 = (T.baseMap z).1.1
    rw [topFlat_fst T z]

/-- The flat coordinates of a top point of `⟨F, T⟩`: the fibre coordinate of its projection
followed by its flat coordinates in `T`. -/
theorem topFlat_snd_cons {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (z : T.TopSp) :
    ((show MeshTower (n + 1) σ from ⟨F, T⟩).topFlat z).1.2 =
      Fin.cons (T.baseMap z).1.2 (T.topFlat z).1.2 := by
  change (consHomeo F T n (T.topFlat z)).1.2 = _
  rw [consHomeo_val, topFlat_fst]

/-! ### Box stars -/

/-- **Box stars**: for every `ρ > 0` there are radii `0 < εᵢ ≤ ρ` and an open neighbourhood `W`
of the base point of `z` such that, for every closed `K ⊆ W` through the base point, some choice of
shrinking data makes the `k`-th stage of the shrunk-star tower, over any star base with image in
`K`, the product of the base with the box `∏ (cᵢ - εᵢ, cᵢ + εᵢ)`, `c` the flat coordinates of
`z`.  The radii are chosen from the top level down: a level's constant bounds are admissible over
a neighbourhood of the base point, and the box of the levels below is chosen inside it. -/
theorem exists_boxChoice : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTO : T.IsOpenTower) →
    (hTL : T.HasSingularLimits) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → (ρ : ℝ) → 0 < ρ →
    ∃ (ε : Fin n → ℝ) (W : Set B), (∀ i, 0 < ε i ∧ ε i ≤ ρ) ∧ IsOpen W ∧ T.baseMap z ∈ W ∧
      ∀ K : Set B, IsClosed K → T.baseMap z ∈ K → K ⊆ W → ∃ C : ShrinkChoice T hTO hT z,
        ∀ {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
          [Fact (IsEntrAntisymm σ')] (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') (b₀ : B')
          (h₀ : Q.ι b₀ = T.baseMap z), range Q.ι ⊆ K →
          ∀ (k : ℕ) (hk : k ≤ n) (b : B') (v : Fin k → ℝ),
            (starTower T hTO hTL hT hfin z Q b₀ h₀ C).Mem k (b, v) ↔
              ∀ i : Fin k, |v i - (T.topFlat z).1.2 (Fin.castLE hk i)| < ε (Fin.castLE hk i)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, univ, fun i => i.elim0, isOpen_univ, trivial, fun _ _ _ _ =>
      ⟨PUnit.unit, fun _ _ _ _ k hk _ _ => by
        obtain rfl : k = 0 := by omega
        exact iff_of_true (mem_zero _ _) fun i => i.elim0⟩⟩
  | n + 1, B, _, _, S, σ, _, ⟨F, T⟩, ⟨hO, hTO⟩, ⟨hL, hTL⟩, ⟨hE, hTE⟩, hfin, z, ρ, hρ => by
    classical
    set p₀ : F.total := T.baseMap z with hp₀
    set x' := FPos.of F.tot p₀
    set D := starBand hO.2 hE x'
    obtain ⟨εT, WT, hεT, hWT, hpWT, hT'⟩ :=
      exists_boxChoice T hTO hTL hTE (F.finite_range_tot hfin) z ρ hρ
    -- a product neighbourhood of `p₀` inside `WT`
    obtain ⟨O, hO', hWO⟩ := isOpen_induced_iff.1 hWT
    have hpO : p₀.1 ∈ O := by
      have : p₀ ∈ Subtype.val ⁻¹' O := by rw [hWO]; exact hpWT
      exact this
    obtain ⟨U₁, U₂, hU₁, hU₂, hbU₁, hcU₂, hUO⟩ := isOpen_prod_iff.1 hO' p₀.1.1 p₀.1.2 hpO
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU₂ _ hcU₂
    -- the radius of the bottom level
    have hband := mem_band_of_le' hO hE x' p₀ le_rfl
    set c₀ := p₀.1.2
    set ε₀ := min (min ρ (η / 2)) (min ((c₀ - bandLo D p₀.1.1) / 2) ((bandHi D p₀.1.1 - c₀) / 2))
    have hε₀ : 0 < ε₀ := lt_min (lt_min hρ (half_pos hη))
      (lt_min (half_pos (sub_pos.2 hband.1)) (half_pos (sub_pos.2 hband.2)))
    have hε₀ρ : ε₀ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have hε₀η : ε₀ < η := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
    have hε₀l : bandLo D p₀.1.1 < c₀ - ε₀ := by
      have : ε₀ ≤ (c₀ - bandLo D p₀.1.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : (c₀ - bandLo D p₀.1.1) / 2 < c₀ - bandLo D p₀.1.1 :=
        half_lt_self (sub_pos.2 hband.1)
      linarith
    have hε₀h : c₀ + ε₀ < bandHi D p₀.1.1 := by
      have : ε₀ ≤ (bandHi D p₀.1.1 - c₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : (bandHi D p₀.1.1 - c₀) / 2 < bandHi D p₀.1.1 - c₀ :=
        half_lt_self (sub_pos.2 hband.2)
      linarith
    have hcen := bandTop_le_and_le_bandIn hO.2 hE p₀
    set V := {b | b ∈ starSet (F.fproj x') ∧ ShrinkAdm hO.2 hE x' (c₀ - ε₀) (c₀ + ε₀) b}
    have hV : IsOpen V := isOpen_shrinkAdm hO.2 hE x' hO.1 hL (F.finite_range_tot hfin) hfin _ _
    have hbV : p₀.1.1 ∈ V := ⟨mem_starSet_fproj hO hE x' p₀ le_rfl, hε₀l,
      by linarith [hcen.2], by linarith [hcen.1], hε₀h⟩
    refine ⟨Fin.cons ε₀ εT, U₁ ∩ V, fun i => ?_, hU₁.inter hV, ⟨hbU₁, hbV⟩,
      fun K hK hbK hKW => ?_⟩
    · refine Fin.cases ⟨hε₀, hε₀ρ⟩ (fun i => ?_) i
      simpa only [Fin.cons_succ] using hεT i
    -- the shrinking data of the bottom level
    obtain ⟨E, hEc⟩ := exists_shrinkData_const hO.2 hE x' hO.1 hL (F.finite_range_tot hfin) hfin hK
      (fun b hb => (hKW hb).2.1) hbK (by linarith) (fun b hb => (hKW hb).2.2)
    have hEp := hEc ⟨p₀.1.1, mem_starSet_fproj hO hE x' p₀ le_rfl⟩ hbK
    let E' : ShrinkAt hO hE x' p₀ le_rfl := ⟨E, by rw [hEp.1, hEp.2]; constructor <;> linarith⟩
    -- the closed set of the next level
    set KT : Set F.total := {p | p.1.1 ∈ K ∧ p.1.2 ∈ Icc (c₀ - ε₀) (c₀ + ε₀)}
    have hKT : IsClosed KT :=
      (hK.preimage (continuous_fst.comp continuous_subtypeVal)).inter
        (isClosed_Icc.preimage (continuous_snd.comp continuous_subtypeVal))
    have hpKT : p₀ ∈ KT := ⟨hbK, by constructor <;> linarith⟩
    have hKTW : KT ⊆ WT := by
      intro p ⟨hp₁, hp₂⟩
      rw [← hWO]
      refine hUO ⟨(hKW hp₁).1, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hp₂.1, hp₂.2]
    obtain ⟨CT, hCT⟩ := hT' KT hKT hpKT hKTW
    refine ⟨(E', CT), fun Q b₀ h₀ hQK k hk b v => ?_⟩
    have hconst : ∀ b' : _, E.lo (StarBase.toStar (x := F.fproj x') Q b') = c₀ - ε₀ ∧
        E.hi (StarBase.toStar (x := F.fproj x') Q b') = c₀ + ε₀ :=
      fun b' => hEc _ (hQK ⟨b', rfl⟩)
    have hmemL : ∀ (b' : _) (y : ℝ), (b', y) ∈ (starLevel hO hE x' Q E).total ↔
        y ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) := fun b' y => by
      refine (mem_starLevel_total hO hE x' Q E (b := b') (y := y)).trans ?_
      rw [(hconst b').1, (hconst b').2]
    -- the star base of the next level has image in `KT`
    have hQ'K : range (starLevelBase hO hE hL hfin x' Q E).ι ⊆ KT := by
      rintro _ ⟨q, rfl⟩
      have hq := (hmemL q.1.1 q.1.2).1 q.2
      exact ⟨hQK ⟨q.1.1, rfl⟩, hq.1.le, hq.2.le⟩
    rcases k with _ | k
    · exact iff_of_true (mem_zero _ _) fun i => i.elim0
    have hIH := fun (h : (b, v 0) ∈ (starLevel hO hE x' Q E).total) =>
      hCT (starLevelBase hO hE hL hfin x' Q E)
        (starLevelPt hO hE x' Q b₀ p₀ E (shrinkAt_spec hO hE x' Q b₀ p₀ le_rfl h₀ E'))
        (starLevelIncl_pt hO hE x' Q b₀ p₀ h₀ E (shrinkAt_spec hO hE x' Q b₀ p₀ le_rfl h₀ E'))
        hQ'K k (by omega) ⟨(b, v 0), h⟩ (Fin.tail v)
    have hflat := topFlat_snd_cons F T z
    change (∃ h : (b, v 0) ∈ (starLevel hO hE x' Q E).total, _) ↔ _
    rw [Fin.forall_fin_succ]
    have hcast0 : (Fin.castLE hk (0 : Fin (k + 1))) = 0 := rfl
    have hcastS : ∀ i : Fin k, Fin.castLE hk i.succ = (Fin.castLE (by omega) i).succ :=
      fun i => rfl
    simp only [hcast0, hcastS, hflat, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨h, hT⟩
      have h' := (hmemL b (v 0)).1 h
      refine ⟨abs_sub_lt_iff.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩, ?_⟩
      exact (hIH h).1 hT
    · rintro ⟨h0, hS⟩
      have h : (b, v 0) ∈ (starLevel hO hE x' Q E).total := by
        rw [hmemL]
        obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.1 h0
        exact ⟨by linarith, by linarith⟩
      exact ⟨h, (hIH h).2 hS⟩

end MeshTower

end FCT.Mesh

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **Box stars of open meshes**: for every `ρ > 0` there are radii `0 < εᵢ ≤ ρ` and a choice of
shrinking data for which the shrunk-star submesh through `z` has as `k`-th support the box
`∏_{i < k} (cᵢ - εᵢ, cᵢ + εᵢ)` around the flat coordinates `c` of `z`. -/
theorem exists_boxStar (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (ε : Fin n → ℝ) (C : StarChoice M hO z), (∀ i, 0 < ε i ∧ ε i ≤ ρ) ∧
      ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), v ∈ @starSupp n M hO z C k ↔
        ∀ i : Fin k, |v i - (M.topFlat z).1.2 (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)| <
          ε (Fin.castLE (Nat.lt_succ_iff.1 k.2) i) := by
  obtain ⟨ε, W, hε, -, hW, hK⟩ := exists_boxChoice M hO (hasSingularLimits_of_isOpenTower M hO)
    (hasEntrBundles_of_isOpenTower hO (hasSingularLimits_of_isOpenTower M hO))
    finite_range_pointStrat z ρ hρ
  obtain ⟨C, hC⟩ := hK univ isClosed_univ trivial (fun b _ => by
    rwa [show b = M.baseMap z from Subsingleton.elim _ _])
  refine ⟨ε, ⟨C⟩, hε, fun k v => ?_⟩
  exact hC (pointStarBase _) PUnit.unit rfl (subset_univ _) k _ PUnit.unit v

end NMesh

end FCT.Mesh
