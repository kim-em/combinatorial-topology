module

public import FCT.ManifoldDiagram.CornerTame

/-!
# Box stars of closed meshes with prescribed bounds

The closed shrunk-star submesh of a closed mesh at a point `z` (`MeshTower.cstarTower`) has its
shrinking data chosen level by level.  This file chooses them so that the open ends of the
supports are given continuous functions, as in `BoxStar` for open meshes, where the bounds are
constants.  The closed ends are those where `z` lies at an end of its fibre, and they stay the ends
of the fibres.

* `MeshFamily.bandTop_le_and_le_bandIn_c`: over the base point of `p₀`, the cuts of the open star
  of the sheet of `p₀` pass through `p₀` (closed families).
* `MeshFamily.exists_cshrinkData_fun`: shrinking data equal to given continuous functions on a
  closed set where they are admissible.
* **`MeshTower.exists_cboxChoice`**: for families of bounds `L i δ < c i < H i δ` at the flat
  coordinates `c` of `z`, tending to `c i` with `δ`, there are radii `δ i` and a neighbourhood
  `W` of the base point such that for every closed `K ⊆ W` some shrinking choice makes the
  stages of the closed shrunk-star tower over star bases with image in `K` the points of the
  stages of `T` strictly between the bounds `L i (δ i)` and `H i (δ i)` at the open ends.
* **`NMesh.exists_cboxStar`**: the same for closed `n`-meshes, in terms of the supports.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

universe u v

namespace FCT.Mesh

/-- **Convex combinations with a function continuous only where the weight is supported** are
continuous. -/
theorem continuous_convex_of_continuousOn {X : Type*} [TopologicalSpace X] {φ g f : X → ℝ}
    {V V' : Set X} (hφ : Continuous φ) (hg : Continuous g) (hV : IsOpen V)
    (hcl : closure V' ⊆ V) (hφ0 : ∀ x ∉ V', φ x = 0) (hf : ContinuousOn f V) :
    Continuous fun x => φ x * f x + (1 - φ x) * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ V
  · exact (hφ.continuousAt.mul (hf.continuousAt (hV.mem_nhds hx))).add
      ((continuous_const.sub hφ).continuousAt.mul hg.continuousAt)
  · have hx' : x ∉ closure V' := fun h => hx (hcl h)
    have hev : ∀ᶠ y in 𝓝 x, y ∉ V' := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      exact fun h => hy (subset_closure h)
    refine hg.continuousAt.congr ?_
    filter_upwards [hev] with y hy
    simp [hφ0 y hy]

namespace MeshFamily

section Center

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)

/-- **The cuts of the open star of the sheet of `p₀` over the base point of `p₀` pass through
`p₀`** (closed families). -/
theorem cut_eq_of_cstarBand (p₀ : F.total) {j : ℕ}
    (h₁ : (cstarBand hC hE (FPos.of F.tot p₀)).a (σ p₀.1.1) ≤ j)
    (h₂ : j < (cstarBand hC hE (FPos.of F.tot p₀)).a (σ p₀.1.1) +
      (cstarBand hC hE (FPos.of F.tot p₀)).c (σ p₀.1.1)) :
    F.cut (σ p₀.1.1) j p₀.1.1 = p₀.1.2 := by
  set x' := FPos.of F.tot p₀
  set b := p₀.1.1
  have hle := (cstarBand hC hE x').le (σ b)
  have hj : j < F.ncut (σ b) := by omega
  have hmem : (b, F.cut (σ b) j b) ∈ F.total := F.cut_mem b hj
  have hht : F.height b (F.cut (σ b) j b) = 2 * j + 1 := F.height_eq_odd_iff.2 ⟨hj, rfl⟩
  have hb : FPos.of σ b ≤ F.fproj x' := le_rfl
  let e : F.Fib (FPos.of σ b) := ⟨FPos.of F.tot ⟨_, hmem⟩, rfl⟩
  have he : ht e = 2 * j + 1 := hht
  rw [cstarBand_a] at h₁
  rw [cstarBand_a, cstarBand_c] at h₂
  have hex : e.1 ≤ x' := (le_iff_cstarHeights hC hE x' hb e).2 ⟨by omega, by omega⟩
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
`p₀`** (or no cuts), closed families: `bandTop ≤ p₀ ≤ bandIn`. -/
theorem bandTop_le_and_le_bandIn_c (p₀ : F.total) :
    bandTop (cstarBand hC hE (FPos.of F.tot p₀)) p₀.1.1 ≤ p₀.1.2 ∧
      p₀.1.2 ≤ bandIn (cstarBand hC hE (FPos.of F.tot p₀)) p₀.1.1 := by
  have hband := ((fpos_le_iff_mband hC hE (FPos.of F.tot p₀) p₀).1 le_rfl).2
  by_cases hc : (cstarBand hC hE (FPos.of F.tot p₀)).c (σ p₀.1.1) = 0
  · have h₁ : bandLo (cstarBand hC hE (FPos.of F.tot p₀)) p₀.1.1 ≤ p₀.1.2 := by
      rcases hband.1 with h | ⟨-, h⟩
      · exact h.le
      · exact h.ge
    have h₂ : p₀.1.2 ≤ bandHi (cstarBand hC hE (FPos.of F.tot p₀)) p₀.1.1 := by
      rcases hband.2 with h | ⟨-, h⟩
      · exact h.le
      · exact h.le
    simp only [bandTop, bandIn, hc, ↓reduceIte]
    exact ⟨h₁, h₂⟩
  · simp only [bandTop, bandIn, hc, ↓reduceIte]
    exact ⟨(cut_eq_of_cstarBand hC hE p₀ (by omega) (by omega)).le,
      (cut_eq_of_cstarBand hC hE p₀ le_rfl (by omega)).ge⟩

end Center

section FunData

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle)

include hB in
/-- **Shrinking data equal to given functions on a closed set** (closed families): where the
band is open, the bounds are an Urysohn convex combination of the given functions, admissible on
an open set `V` around the closed set, with any shrinking data; where it is closed they are the
ends of the band. -/
theorem exists_cshrinkData_fun [NormalSpace (starSet (F.fproj x'))]
    (E₀ : CShrinkData (cstarBand hC hE x') (starSet (F.fproj x')))
    {V K : Set (starSet (F.fproj x'))} (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    {L H : starSet (F.fproj x') → ℝ} (hL : ContinuousOn L V) (hH : ContinuousOn H V)
    (hadm : ∀ b ∈ V,
      (¬ x'.1.2 = 1 → bandLo (cstarBand hC hE x') b < L b ∧ L b < bandIn (cstarBand hC hE x') b) ∧
      (¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 →
        bandTop (cstarBand hC hE x') b < H b ∧ H b < bandHi (cstarBand hC hE x') b) ∧
      (¬ x'.1.2 = 1 → ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 → L b < H b)) :
    ∃ E : CShrinkData (cstarBand hC hE x') (starSet (F.fproj x')), ∀ b ∈ K,
      (¬ x'.1.2 = 1 → E.lo b = L b) ∧
        (¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 → E.hi b = H b) := by
  classical
  set D := cstarBand hC hE x'
  obtain ⟨V', hV', hKV', hcl⟩ := normal_exists_closure_subset hK hV hKV
  obtain ⟨φ, hφ₀, hφ₁, hφI⟩ := exists_continuous_zero_one_of_isClosed hV'.isClosed_compl hK
    (Set.disjoint_left.2 fun b hb hbK => hb (hKV' hbK))
  have hφ0 : ∀ b ∉ V', φ b = 0 := fun b hb => hφ₀ hb
  have key : ∀ b : starSet (F.fproj x'), φ b = 0 ∨ b ∈ V := fun b => by
    by_cases hb : b ∈ V'
    · exact .inr (hcl (subset_closure hb))
    · exact .inl (hφ0 b hb)
  have hloc : ∀ b : starSet (F.fproj x'), x'.1.2 = 1 → D.LoClosed (σ b) := fun b h =>
    (cstarBand_loClosed_iff hC hE x' hB b.2).2 h
  have hlon : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 = 1 → ¬ D.LoClosed (σ b) := fun b h h' =>
    h ((cstarBand_loClosed_iff hC hE x' hB b.2).1 h')
  have hhic : ∀ b : starSet (F.fproj x'), x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 →
      D.HiClosed (σ b) := fun b h => (cstarBand_hiClosed_iff hC hE x' hB b.2).2 h
  have hhin : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 →
      ¬ D.HiClosed (σ b) := fun b h h' => h ((cstarBand_hiClosed_iff hC hE x' hB b.2).1 h')
  let lo₁ : C(starSet (F.fproj x'), ℝ) := ⟨fun b => φ b * L b + (1 - φ b) * E₀.lo b,
    continuous_convex_of_continuousOn φ.continuous E₀.lo.continuous hV hcl hφ0 hL⟩
  let hi₁ : C(starSet (F.fproj x'), ℝ) := ⟨fun b => φ b * H b + (1 - φ b) * E₀.hi b,
    continuous_convex_of_continuousOn φ.continuous E₀.hi.continuous hV hcl hφ0 hH⟩
  let lo' : C(starSet (F.fproj x'), ℝ) := if x'.1.2 = 1 then E₀.lo else lo₁
  let hi' : C(starSet (F.fproj x'), ℝ) :=
    if x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 then E₀.hi else hi₁
  -- the open ends of `E₀`
  have hE₀lo : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 = 1 → bandLo D b < E₀.lo b ∧ E₀.lo b < bandIn D b := fun b h => by
    rcases E₀.lo_spec b with ⟨hc, -⟩ | ⟨-, h₁, h₂⟩
    · exact absurd hc (hlon b h)
    · exact ⟨h₁, h₂⟩
  have hE₀hi : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 →
      bandTop D b < E₀.hi b ∧ E₀.hi b < bandHi D b := fun b h => by
    rcases E₀.hi_spec b with ⟨hc, -⟩ | ⟨-, h₁, h₂⟩
    · exact absurd hc (hhin b h)
    · exact ⟨h₁, h₂⟩
  have hE₀lc : ∀ b : starSet (F.fproj x'), x'.1.2 = 1 → E₀.lo b = bandLo D b := fun b h => by
    rcases E₀.lo_spec b with ⟨-, he⟩ | ⟨hn, -⟩
    · exact he
    · exact absurd (hloc b h) hn
  have hE₀hc : ∀ b : starSet (F.fproj x'), x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 → E₀.hi b = bandHi D b := fun b h => by
    rcases E₀.hi_spec b with ⟨-, he⟩ | ⟨hn, -⟩
    · exact he
    · exact absurd (hhic b h) hn
  have hlo₁ : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 = 1 → bandLo D b < lo₁ b ∧ lo₁ b < bandIn D b := fun b h => by
    change bandLo D b < φ b * L b + (1 - φ b) * E₀.lo b ∧ φ b * L b + (1 - φ b) * E₀.lo b < _
    rcases key b with h0 | hb
    · rw [h0]; simpa using hE₀lo b h
    · exact ⟨convex_lt ((hadm b hb).1 h).1 (hE₀lo b h).1 (hφI b).1 (hφI b).2,
        convex_gt ((hadm b hb).1 h).2 (hE₀lo b h).2 (hφI b).1 (hφI b).2⟩
  have hhi₁ : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 →
      bandTop D b < hi₁ b ∧ hi₁ b < bandHi D b := fun b h => by
    change bandTop D b < φ b * H b + (1 - φ b) * E₀.hi b ∧ φ b * H b + (1 - φ b) * E₀.hi b < _
    rcases key b with h0 | hb
    · rw [h0]; simpa using hE₀hi b h
    · exact ⟨convex_lt ((hadm b hb).2.1 h).1 (hE₀hi b h).1 (hφI b).1 (hφI b).2,
        convex_gt ((hadm b hb).2.1 h).2 (hE₀hi b h).2 (hφI b).1 (hφI b).2⟩
  have hlo'c : ∀ b : starSet (F.fproj x'), x'.1.2 = 1 → lo' b = bandLo D b := fun b h => by
    simp only [lo', h, ↓reduceIte]; exact hE₀lc b h
  have hlo'o : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 = 1 → lo' b = lo₁ b := fun b h => by simp only [lo', h, ↓reduceIte]
  have hhi'c : ∀ b : starSet (F.fproj x'), x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 → hi' b = bandHi D b := fun b h => by
    simp only [hi', h, ↓reduceIte]; exact hE₀hc b h
  have hhi'o : ∀ b : starSet (F.fproj x'), ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 → hi' b = hi₁ b := fun b h => by
    simp only [hi', h, ↓reduceIte]
  -- the new bounds are strictly ordered unless both ends are closed
  have hlt : ∀ b : starSet (F.fproj x'), ¬ (x'.1.2 = 1 ∧ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1) → lo' b < hi' b := by
    intro b hn
    by_cases h1 : x'.1.2 = 1
    · have h2 : ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 := fun h2 => hn ⟨h1, h2⟩
      rw [hlo'c b h1, hhi'o b h2]
      exact (bandLo_le_bandTop' D b).trans_lt (hhi₁ b h2).1
    · by_cases h2 : x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
      · rw [hlo'o b h1, hhi'c b h2]
        exact (hlo₁ b h1).2.trans_le (bandIn_le_bandHi' D b)
      · rw [hlo'o b h1, hhi'o b h2]
        change φ b * L b + (1 - φ b) * E₀.lo b < φ b * H b + (1 - φ b) * E₀.hi b
        have hE : E₀.lo b < E₀.hi b := lt_of_le_of_ne (E₀.lo_le_hi b) fun e =>
          hlon b h1 (E₀.closed_of_eq b e).1
        rcases key b with h0 | hb
        · rw [h0]; simpa using hE
        · have := convex_lt (a := 0) (sub_pos.2 ((hadm b hb).2.2 h1 h2)) (sub_pos.2 hE)
            (hφI b).1 (hφI b).2
          linarith
  refine ⟨⟨lo', hi', cstarBand_proper hC hE x', fun b => ?_, fun b => ?_, fun b => ?_,
    fun b e => ?_⟩, fun b hb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h1 : x'.1.2 = 1
    · exact .inl ⟨hloc b h1, hlo'c b h1⟩
    · rw [hlo'o b h1]; exact .inr ⟨hlon b h1, hlo₁ b h1⟩
  · by_cases h2 : x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
    · exact .inl ⟨hhic b h2, hhi'c b h2⟩
    · rw [hhi'o b h2]; exact .inr ⟨hhin b h2, hhi₁ b h2⟩
  · by_cases hb : x'.1.2 = 1 ∧ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
    · rw [hlo'c b hb.1, hhi'c b hb.2]; exact bandLo_le_bandHi D b
    · exact (hlt b hb).le
  · by_cases hb : x'.1.2 = 1 ∧ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
    · exact ⟨hloc b hb.1, hhic b hb.2⟩
    · exact absurd e (hlt b hb).ne
  · rw [hlo'o b h]
    change φ b * L b + (1 - φ b) * E₀.lo b = L b
    have h1 : φ b = 1 := hφ₁ hb
    rw [h1]; ring
  · rw [hhi'o b h]
    change φ b * H b + (1 - φ b) * E₀.hi b = H b
    have h1 : φ b = 1 := hφ₁ hb
    rw [h1]; ring

end FunData

section Heights

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
include hC

/-- In a closed family, height `1` is the lower end. -/
lemma height_eq_one_iff_c (b : B) (y : ℝ) : F.height b y = 1 ↔ y = F.lo b := by
  obtain ⟨h₁, h₂⟩ := F.lo_cut b (hC b).1
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, F.height_eq_odd_iff, h₂]
  exact ⟨fun h => h.2, fun h => ⟨h₁, h⟩⟩

/-- In a closed family, height `2 ncut - 1` is the upper end. -/
lemma height_eq_top_iff_c (b : B) (y : ℝ) :
    F.height b y + 1 = 2 * F.ncut (σ b) ↔ y = F.hi b := by
  obtain ⟨h₁, h₂⟩ := F.hi_cut b (hC b).2
  have e : F.height b y + 1 = 2 * F.ncut (σ b) ↔
      F.height b y = 2 * (F.ncut (σ b) - 1) + 1 := by omega
  rw [e, F.height_eq_odd_iff, h₂]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

end Heights

end MeshFamily

namespace MeshTower

open MeshFamily

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- The flat coordinates of `z` below level `i`, over the base point. -/
def flatPt (T : MeshTower n σ) (z : T.TopSp) (i : ℕ) (hi : i ≤ n) : B × (Fin i → ℝ) :=
  (T.baseMap z, fun j => (T.topFlat z).1.2 (Fin.castLE hi j))

/-- `z` is not at the lower end of its fibre at level `i`. -/
def LoOpen (T : MeshTower n σ) (z : T.TopSp) (i : ℕ) (hi : i < n) : Prop :=
  (T.topFlat z).1.2 ⟨i, hi⟩ ≠ T.loAt i (T.flatPt z i hi.le)

/-- `z` is not at the upper end of its fibre at level `i`. -/
def HiOpen (T : MeshTower n σ) (z : T.TopSp) (i : ℕ) (hi : i < n) : Prop :=
  (T.topFlat z).1.2 ⟨i, hi⟩ ≠ T.hiAt i (T.flatPt z i hi.le)

/-- The first `i` coordinates. -/
def restrV {k : ℕ} (v : Fin k → ℝ) (i : ℕ) (hi : i ≤ k) : Fin i → ℝ := fun j => v (Fin.castLE hi j)

lemma restrV_succ {k : ℕ} (v : Fin (k + 1) → ℝ) (i : ℕ) (hi : i + 1 ≤ k + 1) :
    restrV v (i + 1) hi = Fin.cons (v 0) (restrV (Fin.tail v) i (by omega)) :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

/-- **Bounds for box stars**: functions `L i δ`, `H i δ` on the stages below level `i`,
continuous near the flat coordinates of `z`, strictly below and above the coordinate `c i` of `z`
at the open ends and tending to it with `δ`. -/
def BoxBounds (T : MeshTower n σ) (z : T.TopSp) (L H : (i : ℕ) → ℝ → B × (Fin i → ℝ) → ℝ) :
    Prop :=
  (∀ (i : ℕ) (hi : i < n) (δ : ℝ), 0 < δ → ∃ O : Set (B × (Fin i → ℝ)), IsOpen O ∧
      T.flatPt z i hi.le ∈ O ∧ ContinuousOn (L i δ) ({x | T.Mem i x} ∩ O) ∧
      ContinuousOn (H i δ) ({x | T.Mem i x} ∩ O)) ∧
  (∀ (i : ℕ) (hi : i < n) (η : ℝ), 0 < η → ∃ δ, 0 < δ ∧ δ ≤ η ∧
      (T.LoOpen z i hi → (T.topFlat z).1.2 ⟨i, hi⟩ - η < L i δ (T.flatPt z i hi.le) ∧
        L i δ (T.flatPt z i hi.le) < (T.topFlat z).1.2 ⟨i, hi⟩) ∧
      (T.HiOpen z i hi → (T.topFlat z).1.2 ⟨i, hi⟩ < H i δ (T.flatPt z i hi.le) ∧
        H i δ (T.flatPt z i hi.le) < (T.topFlat z).1.2 ⟨i, hi⟩ + η))

section Tail

variable (F : MeshFamily σ) (T : MeshTower n F.tot) (z : T.TopSp)

lemma topFlat_snd_cons' :
    (topFlat (n := n + 1) (σ := σ) ⟨F, T⟩ z).1.2 = Fin.cons (T.baseMap z).1.2 (T.topFlat z).1.2 :=
  topFlat_snd_cons F T z

lemma flatPt_succ (i : ℕ) (hi : i + 1 ≤ n + 1) :
    flatPt (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) hi =
      ((T.baseMap z).1.1, Fin.cons (T.baseMap z).1.2 (T.flatPt z i (by omega)).2) := by
  refine Prod.ext rfl ?_
  change (fun j => (topFlat (n := n + 1) (σ := σ) ⟨F, T⟩ z).1.2 (Fin.castLE hi j)) = _
  rw [topFlat_snd_cons']
  exact funext fun j => Fin.cases rfl (fun _ => rfl) j

lemma flatPt_zero (h : 0 ≤ n + 1) :
    flatPt (n := n + 1) (σ := σ) ⟨F, T⟩ z 0 h = ((T.baseMap z).1.1, Fin.elim0) :=
  Prod.ext rfl (funext fun j => j.elim0)

lemma topFlat_cons_zero (h : 0 < n + 1) :
    (topFlat (n := n + 1) (σ := σ) ⟨F, T⟩ z).1.2 ⟨0, h⟩ = (T.baseMap z).1.2 := by
  rw [topFlat_snd_cons']; rfl

lemma topFlat_cons_succ (i : ℕ) (h : i + 1 < n + 1) :
    (topFlat (n := n + 1) (σ := σ) ⟨F, T⟩ z).1.2 ⟨i + 1, h⟩ =
      (T.topFlat z).1.2 ⟨i, by omega⟩ := by
  rw [topFlat_snd_cons']; rfl

lemma loOpen_zero_iff (h : 0 < n + 1) :
    LoOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z 0 h ↔
      (T.baseMap z).1.2 ≠ F.lo (T.baseMap z).1.1 := by
  unfold LoOpen
  rw [topFlat_cons_zero, flatPt_zero]
  rfl

lemma hiOpen_zero_iff (h : 0 < n + 1) :
    HiOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z 0 h ↔
      (T.baseMap z).1.2 ≠ F.hi (T.baseMap z).1.1 := by
  unfold HiOpen
  rw [topFlat_cons_zero, flatPt_zero]
  rfl

lemma loOpen_succ_iff (i : ℕ) (h : i + 1 < n + 1) :
    LoOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) h ↔ T.LoOpen z i (by omega) := by
  unfold LoOpen
  rw [topFlat_cons_succ, flatPt_succ]
  have hm : ((T.baseMap z).1.1, (Fin.cons (T.baseMap z).1.2 (T.flatPt z i (by omega)).2 :
      Fin (i + 1) → ℝ) 0) ∈ F.total := (T.baseMap z).2
  have e : loAt (n := n + 1) (σ := σ) ⟨F, T⟩ (i + 1)
      ((T.baseMap z).1.1, Fin.cons (T.baseMap z).1.2 (T.flatPt z i (by omega)).2) =
        T.loAt i (T.flatPt z i (by omega)) := by
    simp only [loAt]
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    rfl
  rw [e]

lemma hiOpen_succ_iff (i : ℕ) (h : i + 1 < n + 1) :
    HiOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) h ↔ T.HiOpen z i (by omega) := by
  unfold HiOpen
  rw [topFlat_cons_succ, flatPt_succ]
  have hm : ((T.baseMap z).1.1, (Fin.cons (T.baseMap z).1.2 (T.flatPt z i (by omega)).2 :
      Fin (i + 1) → ℝ) 0) ∈ F.total := (T.baseMap z).2
  have e : hiAt (n := n + 1) (σ := σ) ⟨F, T⟩ (i + 1)
      ((T.baseMap z).1.1, Fin.cons (T.baseMap z).1.2 (T.flatPt z i (by omega)).2) =
        T.hiAt i (T.flatPt z i (by omega)) := by
    simp only [hiAt]
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    rfl
  rw [e]

/-- The bounds one level up. -/
def tailBound (L : (i : ℕ) → ℝ → B × (Fin i → ℝ) → ℝ) (i : ℕ) (δ : ℝ)
    (x : F.total × (Fin i → ℝ)) : ℝ :=
  L (i + 1) δ (x.1.1.1, Fin.cons x.1.1.2 x.2)

lemma continuous_tailMap (i : ℕ) :
    Continuous fun x : F.total × (Fin i → ℝ) => ((x.1.1.1, Fin.cons x.1.1.2 x.2) :
      B × (Fin (i + 1) → ℝ)) :=
  (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
    (Continuous.finCons (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))
      continuous_snd)

/-- **Box bounds pass to the tower above the bottom level.** -/
theorem BoxBounds.tail {L H : (i : ℕ) → ℝ → B × (Fin i → ℝ) → ℝ}
    (h : BoxBounds (n := n + 1) (σ := σ) ⟨F, T⟩ z L H) :
    T.BoxBounds z (tailBound F L) (tailBound F H) := by
  obtain ⟨hc, hp⟩ := h
  refine ⟨fun i hi δ hδ => ?_, fun i hi η hη => ?_⟩
  · obtain ⟨O, hO, hzO, hL, hH⟩ := hc (i + 1) (by omega) δ hδ
    refine ⟨(fun x : F.total × (Fin i → ℝ) => ((x.1.1.1, Fin.cons x.1.1.2 x.2) :
      B × (Fin (i + 1) → ℝ))) ⁻¹' O, hO.preimage (continuous_tailMap F i), ?_, ?_, ?_⟩
    · change ((T.baseMap z).1.1, Fin.cons (T.baseMap z).1.2 (T.flatPt z i hi.le).2) ∈ O
      rw [← flatPt_succ]
      exact hzO
    · refine hL.comp (continuous_tailMap F i).continuousOn fun x hx => ⟨?_, hx.2⟩
      exact ⟨x.1.2, hx.1⟩
    · refine hH.comp (continuous_tailMap F i).continuousOn fun x hx => ⟨?_, hx.2⟩
      exact ⟨x.1.2, hx.1⟩
  · obtain ⟨δ, hδ, hδη, h₁, h₂⟩ := hp (i + 1) (by omega) η hη
    have e : tailBound F L i δ (T.flatPt z i hi.le) =
        L (i + 1) δ (flatPt (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) (by omega)) := by
      rw [flatPt_succ]; rfl
    have e' : tailBound F H i δ (T.flatPt z i hi.le) =
        H (i + 1) δ (flatPt (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) (by omega)) := by
      rw [flatPt_succ]; rfl
    refine ⟨δ, hδ, hδη, fun ho => ?_, fun ho => ?_⟩
    · rw [e, ← topFlat_cons_succ F T z i (by omega)]
      exact h₁ ((loOpen_succ_iff F T z i (by omega)).2 ho)
    · rw [e', ← topFlat_cons_succ F T z i (by omega)]
      exact h₂ ((hiOpen_succ_iff F T z i (by omega)).2 ho)

end Tail

/-- **Closed box stars with prescribed bounds** (closed towers): for box bounds `L`, `H` at `z`
and `ρ > 0` there are radii `0 < δ i ≤ ρ` and an open neighbourhood `W` of the base point of `z`
such that, for every closed `K ⊆ W` through the base point, some choice of shrinking data makes
the `k`-th stage of the closed shrunk-star tower, over any star base with image in `K`, the set of
points of the `k`-th stage of `T` strictly above `L i (δ i)` and below `H i (δ i)` in every
coordinate `i` where `z` is not at the corresponding end of its fibre.  The radii are chosen from
the top level down, as in `exists_boxChoice`. -/
theorem exists_cboxChoice : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) →
    (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) → (z : T.TopSp) →
    (L H : (i : ℕ) → ℝ → B × (Fin i → ℝ) → ℝ) → T.BoxBounds z L H → (ρ : ℝ) → 0 < ρ →
    ∃ (δ : Fin n → ℝ) (W : Set B), (∀ i, 0 < δ i ∧ δ i ≤ ρ) ∧ IsOpen W ∧ T.baseMap z ∈ W ∧
      ∀ K : Set B, IsClosed K → T.baseMap z ∈ K → K ⊆ W → ∃ C : CShrinkChoice T hTC hT z,
        ∀ {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
          [Fact (IsEntrAntisymm σ')] (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') (b₀ : B')
          (h₀ : Q.ι b₀ = T.baseMap z), range Q.ι ⊆ K →
          ∀ (k : ℕ) (hk : k ≤ n) (b : B') (v : Fin k → ℝ),
            (cstarTower T hTC hT hfin z Q b₀ h₀ C).Mem k (b, v) ↔ T.Mem k (Q.ι b, v) ∧
              ∀ i : Fin k,
                (T.LoOpen z i (lt_of_lt_of_le i.2 hk) →
                  L i (δ (Fin.castLE hk i)) (Q.ι b, restrV v i i.2.le) < v i) ∧
                (T.HiOpen z i (lt_of_lt_of_le i.2 hk) →
                  v i < H i (δ (Fin.castLE hk i)) (Q.ι b, restrV v i i.2.le))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, univ, fun i => i.elim0, isOpen_univ, trivial, fun _ _ _ _ =>
      ⟨PUnit.unit, fun _ _ _ _ k hk _ _ => by
        obtain rfl : k = 0 := by omega
        exact iff_of_true (mem_zero _ _) ⟨mem_zero _ _, fun i => i.elim0⟩⟩⟩
  | n + 1, B, _, _, S, σ, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, L, H, hbb, ρ, hρ => by
    classical
    set p₀ : F.total := T.baseMap z with hp₀
    set x' := FPos.of F.tot p₀
    set D := cstarBand hF.2 hE x'
    have hfinT := F.finite_range_tot hfin
    obtain ⟨δT, WT, hδT, hWT, hpWT, hT'⟩ :=
      exists_cboxChoice T hTC hTE hfinT z (tailBound F L) (tailBound F H) (hbb.tail F T z) ρ hρ
    -- a product neighbourhood of `p₀` inside `WT`
    obtain ⟨O, hO', hWO⟩ := isOpen_induced_iff.1 hWT
    have hpO : p₀.1 ∈ O := by
      have : p₀ ∈ Subtype.val ⁻¹' O := by rw [hWO]; exact hpWT
      exact this
    obtain ⟨U₁, U₂, hU₁, hU₂, hbU₁, hcU₂, hUO⟩ := isOpen_prod_iff.1 hO' p₀.1.1 p₀.1.2 hpO
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU₂ _ hcU₂
    set c₀ := p₀.1.2
    set b₁ := p₀.1.1
    set LO := LoOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z 0 (Nat.succ_pos n)
    set HO := HiOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z 0 (Nat.succ_pos n)
    have hLO : LO ↔ c₀ ≠ F.lo b₁ := loOpen_zero_iff F T z _
    have hHO : HO ↔ c₀ ≠ F.hi b₁ := hiOpen_zero_iff F T z _
    have hlo_iff : LO ↔ ¬ x'.1.2 = 1 := hLO.trans (not_congr (height_eq_one_iff_c hF.2 b₁ c₀).symm)
    have hhi_iff : HO ↔ ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 :=
      hHO.trans (not_congr (height_eq_top_iff_c hF.2 b₁ c₀).symm)
    have hloD : ∀ b, b ∈ starSet (F.fproj x') → (LO ↔ ¬ D.LoClosed (σ b)) := fun b hb => by
      rw [hlo_iff, cstarBand_loClosed_iff hF.2 hE x' hF.1 hb]
    have hhiD : ∀ b, b ∈ starSet (F.fproj x') → (HO ↔ ¬ D.HiClosed (σ b)) := fun b hb => by
      rw [hhi_iff, cstarBand_hiClosed_iff hF.2 hE x' hF.1 hb]
    have hb₁s : b₁ ∈ starSet (F.fproj x') := mem_starSet_fproj_c hF hE x' p₀ le_rfl
    have hband := mem_mband_of_le hF hE x' p₀ le_rfl
    have hcen := bandTop_le_and_le_bandIn_c hF.2 hE p₀
    have hlo₀ : LO → bandLo D b₁ < c₀ := fun h =>
      hband.1.resolve_right fun h' => (hloD b₁ hb₁s).1 h h'.1
    have hhi₀ : HO → c₀ < bandHi D b₁ := fun h =>
      hband.2.resolve_right fun h' => (hhiD b₁ hb₁s).1 h h'.1
    have hloc : ¬ LO → c₀ = F.lo b₁ := fun h => by_contra fun h' => h (hLO.2 h')
    have hhic : ¬ HO → c₀ = F.hi b₁ := fun h => by_contra fun h' => h (hHO.2 h')
    -- the radius of the bottom level
    set gL : ℝ := if LO then (c₀ - bandLo D b₁) / 2 else 1 with hgL_def
    set gH : ℝ := if HO then (bandHi D b₁ - c₀) / 2 else 1 with hgH_def
    have hgL : 0 < gL := by
      by_cases h : LO
      · simp only [gL, h, ↓reduceIte]; linarith [hlo₀ h]
      · simp only [gL, h, ↓reduceIte]; norm_num
    have hgH : 0 < gH := by
      by_cases h : HO
      · simp only [gH, h, ↓reduceIte]; linarith [hhi₀ h]
      · simp only [gH, h, ↓reduceIte]; norm_num
    set g := min (min ρ (η / 2)) (min gL gH)
    have hg : 0 < g := lt_min (lt_min hρ (half_pos hη)) (lt_min hgL hgH)
    have hgρ : g ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have hgη : g < η := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
    have hggL : g ≤ gL := (min_le_right _ _).trans (min_le_left _ _)
    have hggH : g ≤ gH := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨δ₀, hδ₀, hδ₀g, hLpt, hHpt⟩ := hbb.2 0 (Nat.succ_pos n) g hg
    obtain ⟨O₀, hO₀, hzO₀, hLc, hHc⟩ := hbb.1 0 (Nat.succ_pos n) δ₀ hδ₀
    have e0 : flatPt (n := n + 1) (σ := σ) ⟨F, T⟩ z 0 (Nat.succ_pos n).le = (b₁, Fin.elim0) :=
      flatPt_zero F T z _
    have e1 : (topFlat (n := n + 1) (σ := σ) ⟨F, T⟩ z).1.2 ⟨0, Nat.succ_pos n⟩ = c₀ :=
      topFlat_cons_zero F T z _
    rw [e0] at hzO₀ hLpt hHpt
    rw [e1] at hLpt hHpt
    let ℓ : B → ℝ := fun b => L 0 δ₀ (b, Fin.elim0)
    let ħ : B → ℝ := fun b => H 0 δ₀ (b, Fin.elim0)
    have hι0 : Continuous fun b : B => ((b, Fin.elim0) : B × (Fin 0 → ℝ)) :=
      continuous_id.prodMk continuous_const
    set O₁ := (fun b : B => ((b, Fin.elim0) : B × (Fin 0 → ℝ))) ⁻¹' O₀
    have hO₁ : IsOpen O₁ := hO₀.preimage hι0
    have hℓc : ContinuousOn ℓ O₁ := hLc.comp hι0.continuousOn fun b hb => ⟨mem_zero _ _, hb⟩
    have hħc : ContinuousOn ħ O₁ := hHc.comp hι0.continuousOn fun b hb => ⟨mem_zero _ _, hb⟩
    -- the admissible base points
    let adm : B → Prop := fun b =>
      (LO → bandLo D b < ℓ b ∧ ℓ b < bandIn D b ∧ c₀ - η < ℓ b) ∧ (¬ LO → c₀ - η < F.lo b) ∧
      (HO → bandTop D b < ħ b ∧ ħ b < bandHi D b ∧ ħ b < c₀ + η) ∧ (¬ HO → F.hi b < c₀ + η) ∧
      (LO → HO → ℓ b < ħ b)
    set V := {b | b ∈ starSet (F.fproj x') ∧ b ∈ O₁ ∧ adm b}
    have hBlo := hF.1.continuous_lo
    have hBhi := hF.1.continuous_hi
    have hV : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      rintro b ⟨hbs, hbO, h₁, h₂, h₃, h₄, h₅⟩
      have hℓb : ContinuousAt ℓ b := hℓc.continuousAt (hO₁.mem_nhds hbO)
      have hħb : ContinuousAt ħ b := hħc.continuousAt (hO₁.mem_nhds hbO)
      have e₁ : ∀ᶠ b' in 𝓝 b, LO → bandLo D b' < ℓ b' ∧ ℓ b' < bandIn D b' ∧ c₀ - η < ℓ b' := by
        by_cases hlo : LO
        · obtain ⟨a₁, a₂, a₃⟩ := h₁ hlo
          have hlt : bandLo D b < bandHi D b := a₁.trans (a₂.trans_le (bandIn_le_bandHi' D b))
          filter_upwards [eventually_bandLo_lt' hF.2 hE x' hfinT hBlo hBhi hbs hlt
              (show bandLo D b < (bandLo D b + ℓ b) / 2 by linarith),
            hℓb.eventually (lt_mem_nhds (show (bandLo D b + ℓ b) / 2 < ℓ b by linarith)),
            hℓb.eventually (gt_mem_nhds (show ℓ b < (ℓ b + bandIn D b) / 2 by linarith)),
            eventually_lt_bandIn' hF.2 hE x' hfinT hBlo hBhi hF.1 hF.hasSingularLimits hfin hbs
              hlt (show (ℓ b + bandIn D b) / 2 < bandIn D b by linarith),
            hℓb.eventually (lt_mem_nhds a₃)] with b' g₁ g₂ g₃ g₄ g₅
          exact fun _ => ⟨g₁.trans g₂, g₃.trans g₄, g₅⟩
        · exact Eventually.of_forall fun _ h => absurd h hlo
      have e₂ : ∀ᶠ b' in 𝓝 b, ¬ LO → c₀ - η < F.lo b' := by
        by_cases hlo : LO
        · exact Eventually.of_forall fun _ h => absurd hlo h
        · filter_upwards [hBlo.continuousAt.eventually (lt_mem_nhds (h₂ hlo))] with b' g₁
          exact fun _ => g₁
      have e₃ : ∀ᶠ b' in 𝓝 b, HO → bandTop D b' < ħ b' ∧ ħ b' < bandHi D b' ∧ ħ b' < c₀ + η := by
        by_cases hhi : HO
        · obtain ⟨a₁, a₂, a₃⟩ := h₃ hhi
          have hlt : bandLo D b < bandHi D b := ((bandLo_le_bandTop' D b).trans_lt a₁).trans a₂
          filter_upwards [eventually_bandTop_lt' hF.2 hE x' hfinT hBlo hBhi hF.1
              hF.hasSingularLimits hfin hbs hlt
              (show bandTop D b < (bandTop D b + ħ b) / 2 by linarith),
            hħb.eventually (lt_mem_nhds (show (bandTop D b + ħ b) / 2 < ħ b by linarith)),
            hħb.eventually (gt_mem_nhds (show ħ b < (ħ b + bandHi D b) / 2 by linarith)),
            eventually_lt_bandHi' hF.2 hE x' hfinT hBlo hBhi hbs hlt
              (show (ħ b + bandHi D b) / 2 < bandHi D b by linarith),
            hħb.eventually (gt_mem_nhds a₃)] with b' g₁ g₂ g₃ g₄ g₅
          exact fun _ => ⟨g₁.trans g₂, g₃.trans g₄, g₅⟩
        · exact Eventually.of_forall fun _ h => absurd h hhi
      have e₄ : ∀ᶠ b' in 𝓝 b, ¬ HO → F.hi b' < c₀ + η := by
        by_cases hhi : HO
        · exact Eventually.of_forall fun _ h => absurd hhi h
        · filter_upwards [hBhi.continuousAt.eventually (gt_mem_nhds (h₄ hhi))] with b' g₁
          exact fun _ => g₁
      have e₅ : ∀ᶠ b' in 𝓝 b, LO → HO → ℓ b' < ħ b' := by
        by_cases hlo : LO
        · by_cases hhi : HO
          · filter_upwards [(hħb.sub hℓb).eventually (lt_mem_nhds (sub_pos.2 (h₅ hlo hhi)))]
              with b' g₁
            exact fun _ _ => sub_pos.1 g₁
          · exact Eventually.of_forall fun _ _ h => absurd h hhi
        · exact Eventually.of_forall fun _ h => absurd h hlo
      filter_upwards [(isOpen_starSet hfin _).mem_nhds hbs, hO₁.mem_nhds hbO, e₁, e₂, e₃, e₄, e₅]
        with b' g₀ g₁ a₁ a₂ a₃ a₄ a₅
      exact ⟨g₀, g₁, a₁, a₂, a₃, a₄, a₅⟩
    have hbV : b₁ ∈ V := by
      refine ⟨hb₁s, hzO₀, fun hlo => ?_, fun hlo => ?_, fun hhi => ?_, fun hhi => ?_,
        fun hlo hhi => ?_⟩
      · obtain ⟨a₁, a₂⟩ := hLpt hlo
        have e : gL = (c₀ - bandLo D b₁) / 2 := by simp only [gL, hlo, ↓reduceIte]
        exact ⟨by linarith [hlo₀ hlo], a₂.trans_le hcen.2, by linarith⟩
      · rw [← hloc hlo]; linarith
      · obtain ⟨a₁, a₂⟩ := hHpt hhi
        have e : gH = (bandHi D b₁ - c₀) / 2 := by simp only [gH, hhi, ↓reduceIte]
        exact ⟨hcen.1.trans_lt a₁, by linarith [hhi₀ hhi], by linarith⟩
      · rw [← hhic hhi]; linarith
      · exact (hLpt hlo).2.trans (hHpt hhi).1
    refine ⟨Fin.cons δ₀ δT, U₁ ∩ V, fun i => ?_, hU₁.inter hV, ⟨hbU₁, hbV⟩,
      fun K hK hbK hKW => ?_⟩
    · refine Fin.cases ⟨hδ₀, hδ₀g.trans hgρ⟩ (fun i => ?_) i
      simpa only [Fin.cons_succ] using hδT i
    -- the shrinking data of the bottom level
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (starSet (F.fproj x'))
    obtain ⟨E₀⟩ := nonempty_cshrinkAt hF hE hfin x' p₀ le_rfl
    obtain ⟨E, hEK⟩ := exists_cshrinkData_fun hF.2 hE x' hF.1 E₀.1
      (V := (↑) ⁻¹' V) (K := (↑) ⁻¹' K) (hV.preimage continuous_subtypeVal)
      (hK.preimage continuous_subtypeVal) (fun b hb => (hKW hb).2) (L := fun b => ℓ b.1)
      (H := fun b => ħ b.1) (hℓc.comp continuous_subtypeVal.continuousOn fun b hb => hb.2.1)
      (hħc.comp continuous_subtypeVal.continuousOn fun b hb => hb.2.1)
      (fun b hb => ⟨fun h => ⟨(hb.2.2.1 (hlo_iff.2 h)).1, (hb.2.2.1 (hlo_iff.2 h)).2.1⟩,
        fun h => ⟨(hb.2.2.2.2.1 (hhi_iff.2 h)).1, (hb.2.2.2.2.1 (hhi_iff.2 h)).2.1⟩,
        fun h₁ h₂ => hb.2.2.2.2.2.2 (hlo_iff.2 h₁) (hhi_iff.2 h₂)⟩)
    have hEb : ∀ b : starSet (F.fproj x'), b.1 ∈ K → (LO → E.lo b = ℓ b.1) ∧
        (¬ LO → E.lo b = F.lo b.1) ∧ (HO → E.hi b = ħ b.1) ∧ (¬ HO → E.hi b = F.hi b.1) := by
      intro b hb
      refine ⟨fun h => (hEK b hb).1 (hlo_iff.1 h), fun h => ?_, fun h => (hEK b hb).2 (hhi_iff.1 h),
        fun h => ?_⟩
      · have hc : D.LoClosed (σ b.1) := not_not.1 fun h' => h ((hloD b.1 b.2).2 h')
        rcases E.lo_spec b with ⟨-, he⟩ | ⟨hn, -⟩
        · rw [he]; exact bandLo_eq_lo_of_loClosed D hc
        · exact absurd hc hn
      · have hc : D.HiClosed (σ b.1) := not_not.1 fun h' => h ((hhiD b.1 b.2).2 h')
        rcases E.hi_spec b with ⟨-, he⟩ | ⟨hn, -⟩
        · rw [he]; exact bandHi_eq_hi_of_hiClosed D hc
        · exact absurd hc hn
    have hEp : p₀.1.2 ∈ (cshrink E).supp ⟨b₁, hb₁s⟩ := by
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hEb ⟨b₁, hb₁s⟩ hbK
      refine ⟨?_, ?_⟩
      · by_cases hlo : LO
        · exact .inl (by change E.lo _ < _; rw [e₁ hlo]; exact (hLpt hlo).2)
        · have hc : D.LoClosed (σ b₁) := not_not.1 fun h' => hlo ((hloD b₁ hb₁s).2 h')
          exact .inr ⟨hc, by change _ = E.lo _; rw [e₂ hlo]; exact hloc hlo⟩
      · by_cases hhi : HO
        · exact .inl (by change _ < E.hi _; rw [e₃ hhi]; exact (hHpt hhi).1)
        · have hc : D.HiClosed (σ b₁) := not_not.1 fun h' => hhi ((hhiD b₁ hb₁s).2 h')
          exact .inr ⟨hc, by change _ = E.hi _; rw [e₄ hhi]; exact hhic hhi⟩
    let E' : CShrinkAt hF hE x' p₀ le_rfl := ⟨E, hEp⟩
    -- the closed set of the next level
    set KT : Set F.total := {p | p.1.1 ∈ K ∧ (LO → ℓ p.1.1 ≤ p.1.2) ∧ (HO → p.1.2 ≤ ħ p.1.1)}
    have hKT : IsClosed KT := by
      have hA : IsClosed {p : F.total | p.1.1 ∈ K} :=
        hK.preimage (continuous_fst.comp continuous_subtypeVal)
      have hcK : ContinuousOn (fun p : F.total => ℓ p.1.1) {p : F.total | p.1.1 ∈ K} :=
        hℓc.comp (continuous_fst.comp continuous_subtypeVal).continuousOn
          fun p hp => (hKW hp).2.2.1
      have hcK' : ContinuousOn (fun p : F.total => ħ p.1.1) {p : F.total | p.1.1 ∈ K} :=
        hħc.comp (continuous_fst.comp continuous_subtypeVal).continuousOn
          fun p hp => (hKW hp).2.2.1
      have hsnd : ContinuousOn (fun p : F.total => p.1.2) {p : F.total | p.1.1 ∈ K} :=
        (continuous_snd.comp continuous_subtypeVal).continuousOn
      have hKL : IsClosed {p : F.total | p.1.1 ∈ K ∧ (LO → ℓ p.1.1 ≤ p.1.2)} := by
        by_cases hlo : LO
        · simp only [hlo, true_imp_iff]; exact hA.isClosed_le hcK hsnd
        · simpa only [hlo, false_imp_iff, and_true] using hA
      have hKH : IsClosed {p : F.total | p.1.1 ∈ K ∧ (HO → p.1.2 ≤ ħ p.1.1)} := by
        by_cases hhi : HO
        · simp only [hhi, true_imp_iff]; exact hA.isClosed_le hsnd hcK'
        · simpa only [hhi, false_imp_iff, and_true] using hA
      have e : KT = {p : F.total | p.1.1 ∈ K ∧ (LO → ℓ p.1.1 ≤ p.1.2)} ∩
          {p : F.total | p.1.1 ∈ K ∧ (HO → p.1.2 ≤ ħ p.1.1)} := by
        ext p
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩⟩
      rw [e]
      exact hKL.inter hKH
    have hpKT : p₀ ∈ KT := ⟨hbK, fun h => (hLpt h).2.le, fun h => (hHpt h).1.le⟩
    have hKTW : KT ⊆ WT := by
      rintro p ⟨hp₁, hp₂, hp₃⟩
      have hadm := (hKW hp₁).2.2.2
      have hs₁ : F.lo p.1.1 ≤ p.1.2 := p.2.1.elim le_of_lt fun h => h.2.ge
      have hs₂ : p.1.2 ≤ F.hi p.1.1 := p.2.2.elim le_of_lt fun h => h.2.le
      have hlow : c₀ - η < p.1.2 := by
        by_cases hlo : LO
        · exact (hadm.1 hlo).2.2.trans_le (hp₂ hlo)
        · exact (hadm.2.1 hlo).trans_le hs₁
      have hup : p.1.2 < c₀ + η := by
        by_cases hhi : HO
        · exact (hp₃ hhi).trans_lt (hadm.2.2.1 hhi).2.2
        · exact hs₂.trans_lt (hadm.2.2.2.1 hhi)
      rw [← hWO]
      refine hUO ⟨(hKW hp₁).1, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨CT, hCT⟩ := hT' KT hKT hpKT hKTW
    refine ⟨(E', CT), fun Q b₀ h₀ hQK k hk b v => ?_⟩
    have hconst := fun b' => hEb (Q.toStar b') (hQK ⟨b', rfl⟩)
    have hmemL : ∀ (b' : _) (y : ℝ), (b', y) ∈ (cstarLevel hF hE x' Q E).total ↔
        (Q.ι b', y) ∈ F.total ∧ (LO → ℓ (Q.ι b') < y) ∧ (HO → y < ħ (Q.ι b')) := by
      intro b' y
      refine Iff.trans (mem_cstarLevel_total hF hE x' Q E) ?_
      obtain ⟨e₁', e₂', e₃', e₄'⟩ := hconst b'
      have e₁ : LO → (cshrink E).lo (Q.toStar b') = ℓ (Q.ι b') := e₁'
      have e₂ : ¬ LO → (cshrink E).lo (Q.toStar b') = F.lo (Q.ι b') := e₂'
      have e₃ : HO → (cshrink E).hi (Q.toStar b') = ħ (Q.ι b') := e₃'
      have e₄ : ¬ HO → (cshrink E).hi (Q.toStar b') = F.hi (Q.ι b') := e₄'
      have hs := Q.mem_starSet b'
      constructor
      · intro hy
        refine ⟨mband_supp_subset D E.proper _ (cshrink_supp_subset E _ hy), fun hlo => ?_,
          fun hhi => ?_⟩
        · rcases hy.1 with h | ⟨h, -⟩
          · exact (e₁ hlo).symm.trans_lt h
          · exact absurd h ((hloD _ hs).1 hlo)
        · rcases hy.2 with h | ⟨h, -⟩
          · exact h.trans_eq (e₃ hhi)
          · exact absurd h ((hhiD _ hs).1 hhi)
      · rintro ⟨hy, hl, hh⟩
        refine ⟨?_, ?_⟩
        · by_cases hlo : LO
          · exact .inl ((e₁ hlo).trans_lt (hl hlo))
          · rcases hy.1 with h | ⟨-, h₂⟩
            · exact .inl ((e₂ hlo).trans_lt h)
            · have hc : D.LoClosed (σ (Q.ι b')) :=
                not_not.1 fun h' => hlo ((hloD _ hs).2 h')
              exact .inr ⟨hc, h₂.trans (e₂ hlo).symm⟩
        · by_cases hhi : HO
          · exact .inl ((hh hhi).trans_eq (e₃ hhi).symm)
          · rcases hy.2 with h | ⟨-, h₂⟩
            · exact .inl (h.trans_eq (e₄ hhi).symm)
            · have hc : D.HiClosed (σ (Q.ι b')) :=
                not_not.1 fun h' => hhi ((hhiD _ hs).2 h')
              exact .inr ⟨hc, h₂.trans (e₄ hhi).symm⟩
    have hQ'K : range (cstarLevelBase hF hE hfin x' Q E).ι ⊆ KT := by
      rintro _ ⟨q, rfl⟩
      have hq := (hmemL q.1.1 q.1.2).1 q.2
      exact ⟨hQK ⟨q.1.1, rfl⟩, fun h => (hq.2.1 h).le, fun h => (hq.2.2 h).le⟩
    rcases k with _ | k
    · exact iff_of_true (mem_zero _ _) ⟨mem_zero _ _, fun i => i.elim0⟩
    have hIH := fun (h : (b, v 0) ∈ (cstarLevel hF hE x' Q E).total) =>
      hCT (cstarLevelBase hF hE hfin x' Q E)
        (cstarLevelPt hF hE x' Q b₀ p₀ E (cshrinkAt_spec hF hE x' Q b₀ p₀ le_rfl h₀ E'))
        (cstarLevelIncl_pt hF hE x' Q b₀ p₀ h₀ E (cshrinkAt_spec hF hE x' Q b₀ p₀ le_rfl h₀ E'))
        hQ'K k (by omega) ⟨(b, v 0), h⟩ (Fin.tail v)
    have hw0 : ∀ w : Fin 0 → ℝ, w = Fin.elim0 := fun w => funext fun j => j.elim0
    change (∃ h : (b, v 0) ∈ (cstarLevel hF hE x' Q E).total, _) ↔
      (∃ h : (Q.ι b, v 0) ∈ F.total, T.Mem k (⟨(Q.ι b, v 0), h⟩, Fin.tail v)) ∧ _
    rw [Fin.forall_fin_succ]
    constructor
    · rintro ⟨h, hTm⟩
      obtain ⟨hTm', hc⟩ := (hIH h).1 hTm
      have h' := (hmemL b (v 0)).1 h
      refine ⟨⟨h'.1, hTm'⟩, ⟨fun hlo => ?_, fun hhi => ?_⟩, fun i => ?_⟩
      · change L 0 δ₀ (Q.ι b, restrV v 0 (Nat.zero_le _)) < v 0
        rw [hw0 (restrV v 0 _)]
        exact h'.2.1 hlo
      · change v 0 < H 0 δ₀ (Q.ι b, restrV v 0 (Nat.zero_le _))
        rw [hw0 (restrV v 0 _)]
        exact h'.2.2 hhi
      · change (LoOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) _ →
            L (i + 1) (δT (Fin.castLE (by omega) i)) (Q.ι b, restrV v (i + 1) _) < v i.succ) ∧
          (HiOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) _ →
            v i.succ < H (i + 1) (δT (Fin.castLE (by omega) i)) (Q.ι b, restrV v (i + 1) _))
        rw [loOpen_succ_iff F T z, hiOpen_succ_iff F T z, restrV_succ]
        exact hc i
    · rintro ⟨⟨h₁, hTm⟩, ⟨c₁, c₂⟩, hc⟩
      have h : (b, v 0) ∈ (cstarLevel hF hE x' Q E).total := by
        refine (hmemL b (v 0)).2 ⟨h₁, fun hlo => ?_, fun hhi => ?_⟩
        · have := c₁ hlo
          change L 0 δ₀ (Q.ι b, restrV v 0 (Nat.zero_le _)) < v 0 at this
          rwa [hw0 (restrV v 0 _)] at this
        · have := c₂ hhi
          change v 0 < H 0 δ₀ (Q.ι b, restrV v 0 (Nat.zero_le _)) at this
          rwa [hw0 (restrV v 0 _)] at this
      refine ⟨h, (hIH h).2 ⟨hTm, fun i => ?_⟩⟩
      have := hc i
      change (LoOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) _ →
            L (i + 1) (δT (Fin.castLE (by omega) i)) (Q.ι b, restrV v (i + 1) _) < v i.succ) ∧
          (HiOpen (n := n + 1) (σ := σ) ⟨F, T⟩ z (i + 1) _ →
            v i.succ < H (i + 1) (δT (Fin.castLE (by omega) i)) (Q.ι b, restrV v (i + 1) _))
        at this
      rw [loOpen_succ_iff F T z, hiOpen_succ_iff F T z, restrV_succ] at this
      exact this

end MeshTower

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **The closed shrunk-star submesh through `z` with shrinking choice `C`** (`cstarMesh` is the
default choice). -/
def cstarMeshC (M : NMesh n) (hC : M.IsClosedTower) (hM : M.HasEntrBundles) (z : M.TopSp)
    (C : CShrinkChoice M hC hM z) : NMesh n :=
  M.cstarTower hC hM finite_range_pointStrat z (pointStarBase _) PUnit.unit rfl C

/-- **Closed box stars of closed meshes** (MD arXiv:2208.13758, Rmk. 2.1.9, closed case): for box
bounds `L`, `H` at `z` and `ρ > 0` there are radii `0 < δ i ≤ ρ` and a shrinking choice whose
closed shrunk-star submesh has as `k`-th stage the points of the `k`-th stage of `M` strictly
between `L i (δ i)` and `H i (δ i)` in every coordinate `i` at which `z` is not at an end of its
fibre. -/
theorem exists_cboxStar (M : NMesh n) (hC : M.IsClosedTower) (hM : M.HasEntrBundles)
    (z : M.TopSp) (L H : (i : ℕ) → ℝ → PUnit.{1} × (Fin i → ℝ) → ℝ) (hbb : M.BoxBounds z L H)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (δ : Fin n → ℝ) (C : CShrinkChoice M hC hM z), (∀ i, 0 < δ i ∧ δ i ≤ ρ) ∧
      ∀ (k : ℕ) (hk : k ≤ n) (v : Fin k → ℝ),
        (M.cstarMeshC hC hM z C).Mem k (PUnit.unit, v) ↔ M.Mem k (PUnit.unit, v) ∧
          ∀ i : Fin k,
            (M.LoOpen z i (lt_of_lt_of_le i.2 hk) →
              L i (δ (Fin.castLE hk i)) (PUnit.unit, restrV v i i.2.le) < v i) ∧
            (M.HiOpen z i (lt_of_lt_of_le i.2 hk) →
              v i < H i (δ (Fin.castLE hk i)) (PUnit.unit, restrV v i i.2.le)) := by
  obtain ⟨δ, W, hδ, -, hzW, hK⟩ :=
    M.exists_cboxChoice hC hM finite_range_pointStrat z L H hbb ρ hρ
  have hW : W = univ := eq_univ_of_forall fun b => hzW
  obtain ⟨C, hCK⟩ := hK univ isClosed_univ trivial hW.ge
  exact ⟨δ, C, hδ, fun k hk v => hCK (pointStarBase _) PUnit.unit rfl (subset_univ _) k hk
    PUnit.unit v⟩

end NMesh

end FCT.Mesh
