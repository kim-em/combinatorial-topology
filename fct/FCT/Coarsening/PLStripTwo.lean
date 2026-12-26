module

public import FCT.Coarsening.PLMeshTwo
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Essential sections of a piecewise linear stratification of the plane over a strip

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, proof of Cor 5.6 (flat framed
Hauptvermutung) for `n = 2`: the analysis of a piecewise linear stratification of the plane over a
vertical strip containing no projection of a vertex of the triangulation;
`docs/ReferenceResults.md` row DD24.

A labelling `φ` of the plane is adapted to a finite geometric simplicial complex `K`
(`IsKLabel`) if near every point it is locally constant or constant on the open simplex of `K`
containing the point.  Over an open strip `p < x < q` with no vertex of `K` above it, the
non-vertical edges of `K` crossing the strip are affine *sections* `lin p q e` (`Sec`), given by
their values `e = (e.1, e.2)` at `p` and `q`; distinct sections do not meet over the open strip
(`noncross`), so their order does not depend on `x` (`lt_of_lt`).

* **`eq_of_B_eq`**: the label at `(x, t)` only depends on which sections lie below `t` and which
  lie at or below `t` (`B`).
* The *essential* points of the fibre over `x` are those where the label is not locally constant
  along the fibre (`Ess`).  Whether a section is essential does not depend on `x`
  (`not_ess_of`), so the essential points over the strip are the values of finitely many sections
  `essσ 0 < ⋯ < essσ (essN - 1)` (`ess_eq_image`, `essσ_lt`), and the label over the strip only
  depends on the position of `t` relative to them (`eq_of_cnt_essσ`): how many lie below `t`
  and how many lie at or below `t` (`cnt`).
* **`ess_subset_vFin`**: over every `x`, the essential points of the fibre lie in a finite set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh.PLStripTwo

open PLMeshTwo

/-! ### Points of the plane -/

/-- The point `(x, t)` of the plane. -/
abbrev pt (x t : ℝ) : Fin 2 → ℝ := ![x, t]

@[simp] lemma pt_zero (x t : ℝ) : pt x t 0 = x := rfl

@[simp] lemma pt_one (x t : ℝ) : pt x t 1 = t := rfl

lemma eq_pt (v : Fin 2 → ℝ) : v = pt (v 0) (v 1) := by
  funext i; fin_cases i <;> rfl

lemma continuous_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a ↦ pt (f a) (g a) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  exacts [hf, hg]

/-! ### Locally constant functions -/

section Const

variable {X J : Type*} [TopologicalSpace X]

/-- A function that is locally constant within a preconnected set is constant on it. -/
lemma eq_of_isPreconnected {s : Set X} (hs : IsPreconnected s) {f : X → J}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, f y = f x) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  refine hs.constant (fun z hz ↦ ?_) hx hy
  show Tendsto f (𝓝[s] z) (𝓝 (f z))
  rw [nhds_discrete, tendsto_pure]
  exact h z hz

end Const

/-! ### Essential points of a labelling of the line and counts -/

section Fibre

variable {J : Type*}

/-- The **essential points** of a labelling of the line: where it is not locally constant. -/
def Ess (ψ : ℝ → J) : Set ℝ := {t | ¬ ∀ᶠ s in 𝓝 t, ψ s = ψ t}

lemma eventually_of_notMem_ess {ψ : ℝ → J} {t : ℝ} (h : t ∉ Ess ψ) :
    ∀ᶠ s in 𝓝 t, ψ s = ψ t := by
  by_contra hc; exact h hc

/-- The **position of `t` relative to the values `g 0, …, g (n-1)`**: how many lie below `t` and
how many lie at or below `t`. -/
def cnt (g : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ × ℕ :=
  (((Finset.range n).filter fun i ↦ g i < t).card,
    ((Finset.range n).filter fun i ↦ g i ≤ t).card)

lemma cnt_congr {g g' : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, g i = g' i) (t : ℝ) :
    cnt g n t = cnt g' n t := by
  unfold cnt
  congr 2 <;> exact Finset.filter_congr fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

lemma card_filter_lt_card {n : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i, P i → Q i) {i : ℕ} (hi : i < n) (hQ : Q i) (hP : ¬ P i) :
    ((Finset.range n).filter P).card < ((Finset.range n).filter Q).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).2 ⟨i, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hPQ j hj.2⟩
  · rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hQ⟩
  · rw [Finset.mem_filter]; exact fun h ↦ hP h.2

lemma eq_of_cnt_le {ψ : ℝ → J} {g : ℕ → ℝ} {n : ℕ} (hE : ∀ t ∈ Ess ψ, ∃ i < n, g i = t)
    {t t' : ℝ} (htt : t ≤ t') (h : cnt g n t = cnt g n t') : ψ t = ψ t' := by
  rcases htt.eq_or_lt with rfl | hlt
  · rfl
  have hno : ∀ s ∈ Icc t t', s ∉ Ess ψ := by
    rintro s ⟨hs₁, hs₂⟩ hs
    obtain ⟨i, hi, rfl⟩ := hE _ hs
    rcases hs₂.lt_or_eq with hs₂ | hs₂
    · exact (card_filter_lt_card (n := n) (P := fun j ↦ g j < t) (Q := fun j ↦ g j < t')
        (fun j hj ↦ hj.trans hlt) hi hs₂ (not_lt.2 hs₁)).ne (congrArg Prod.fst h)
    · exact (card_filter_lt_card (n := n) (P := fun j ↦ g j ≤ t) (Q := fun j ↦ g j ≤ t')
        (fun j hj ↦ hj.trans hlt.le) hi hs₂.le (by rw [hs₂]; exact not_le.2 hlt)).ne
        (congrArg Prod.snd h)
  exact eq_of_isPreconnected isPreconnected_Icc
    (fun s hs ↦ nhdsWithin_le_nhds (eventually_of_notMem_ess (hno s hs)))
    (left_mem_Icc.2 htt) (right_mem_Icc.2 htt)

/-- **A labelling of the line is determined by the position relative to a finite set containing
its essential points.** -/
lemma eq_of_cnt_eq {ψ : ℝ → J} {g : ℕ → ℝ} {n : ℕ} (hE : ∀ t ∈ Ess ψ, ∃ i < n, g i = t)
    {t t' : ℝ} (h : cnt g n t = cnt g n t') : ψ t = ψ t' := by
  rcases le_total t t' with htt | htt
  · exact eq_of_cnt_le hE htt h
  · exact (eq_of_cnt_le hE htt h.symm).symm

/-- The counts below and at or below a position, relative to the nodes with indices `κ i`. -/
def cntLt (κ : ℕ → ℕ) (n : ℕ) : Pos → ℕ
  | .below => 0
  | .node k => ((Finset.range n).filter fun i ↦ κ i < k).card
  | .gap k => ((Finset.range n).filter fun i ↦ κ i ≤ k).card
  | .above => n

/-- See `cntLt`. -/
def cntLe (κ : ℕ → ℕ) (n : ℕ) : Pos → ℕ
  | .below => 0
  | .node k => ((Finset.range n).filter fun i ↦ κ i ≤ k).card
  | .gap k => ((Finset.range n).filter fun i ↦ κ i ≤ k).card
  | .above => n

/-- **The position relative to some of the nodes is a function of the position relative to all
of them.** -/
lemma cnt_comp {N : ℕ} {h : ℕ → ℝ} (hs : SOrdered N h) {κ : ℕ → ℕ} {n : ℕ}
    (hκ : ∀ i < n, κ i ≤ N) {t : ℝ} {P : Pos} (hP : PosSpec N h t P) :
    cnt (fun i ↦ h (κ i)) n t = (cntLt κ n P, cntLe κ n P) := by
  cases P with
  | below =>
    have hP : t < h 0 := hP
    have hlt : ∀ i ∈ Finset.range n, t < h (κ i) := fun i hi ↦
      hP.trans_le (hs.le (Nat.zero_le _) (hκ i (Finset.mem_range.1 hi)))
    refine Prod.ext ?_ ?_ <;> simp only [cnt, cntLt, cntLe] <;>
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    · exact fun i hi ↦ not_lt.2 (hlt i hi).le
    · exact fun i hi ↦ not_le.2 (hlt i hi)
  | above =>
    have hP : h N < t := hP
    have hlt : ∀ i ∈ Finset.range n, h (κ i) < t := fun i hi ↦
      (hs.le (hκ i (Finset.mem_range.1 hi)) le_rfl).trans_lt hP
    refine Prod.ext ?_ ?_ <;> simp only [cnt, cntLt, cntLe]
    · rw [Finset.filter_true_of_mem hlt, Finset.card_range]
    · rw [Finset.filter_true_of_mem fun i hi ↦ (hlt i hi).le, Finset.card_range]
  | node k =>
    obtain ⟨hk, rfl⟩ := hP
    refine Prod.ext ?_ ?_ <;> simp only [cnt, cntLt, cntLe] <;> congr 1 <;>
      refine Finset.filter_congr fun i hi ↦ ?_
    · exact hs.lt_iff (hκ i (Finset.mem_range.1 hi)) hk
    · rw [← not_lt, hs.lt_iff hk (hκ i (Finset.mem_range.1 hi)), not_lt]
  | gap k =>
    obtain ⟨hk, h₁, h₂⟩ := hP
    have key : ∀ i ∈ Finset.range n, (h (κ i) < t ↔ κ i ≤ k) ∧ (h (κ i) ≤ t ↔ κ i ≤ k) := by
      intro i hi
      have hi' := hκ i (Finset.mem_range.1 hi)
      by_cases hik : κ i ≤ k
      · have := hs.le hik hk.le
        exact ⟨⟨fun _ ↦ hik, fun _ ↦ this.trans_lt h₁⟩, ⟨fun _ ↦ hik, fun _ ↦ (this.trans_lt h₁).le⟩⟩
      · have := hs.le (show k + 1 ≤ κ i by omega) hi'
        exact ⟨⟨fun h' ↦ absurd (h₂.trans_le this) (not_lt.2 h'.le), fun h' ↦ absurd h' hik⟩,
          ⟨fun h' ↦ absurd (h₂.trans_le this) (not_lt.2 h'), fun h' ↦ absurd h' hik⟩⟩
    refine Prod.ext ?_ ?_ <;> simp only [cnt, cntLt, cntLe] <;> congr 1 <;>
      refine Finset.filter_congr fun i hi ↦ ?_
    · exact (key i hi).1
    · exact (key i hi).2

end Fibre

/-! ### Segments -/

section Segment

lemma mem_openSegment_iff {w₁ w₂ z : Fin 2 → ℝ} :
    z ∈ openSegment ℝ w₁ w₂ ↔ ∃ θ ∈ Ioo (0 : ℝ) 1,
      z 0 = w₁ 0 + θ * (w₂ 0 - w₁ 0) ∧ z 1 = w₁ 1 + θ * (w₂ 1 - w₁ 1) := by
  rw [openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨θ, hθ, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply] <;> ring
  · rintro ⟨θ, hθ, h0, h1⟩
    refine ⟨θ, hθ, ?_⟩
    funext i
    fin_cases i
    · simp [AffineMap.lineMap_apply, h0]; ring
    · simp [AffineMap.lineMap_apply, h1]; ring

/-- The height at `x` of the line through `w₁` and `w₂`. -/
def hgt (w₁ w₂ : Fin 2 → ℝ) (x : ℝ) : ℝ := w₁ 1 + (x - w₁ 0) / (w₂ 0 - w₁ 0) * (w₂ 1 - w₁ 1)

lemma pt_hgt_mem {w₁ w₂ : Fin 2 → ℝ} {x : ℝ} (hx : x ∈ Ioo (w₁ 0) (w₂ 0)) :
    pt x (hgt w₁ w₂ x) ∈ openSegment ℝ w₁ w₂ := by
  have hd : 0 < w₂ 0 - w₁ 0 := by linarith [hx.1, hx.2]
  refine mem_openSegment_iff.2 ⟨(x - w₁ 0) / (w₂ 0 - w₁ 0),
    ⟨div_pos (by linarith [hx.1]) hd, (div_lt_one hd).2 (by linarith [hx.2])⟩, ?_, rfl⟩
  show x = _
  field_simp
  ring

lemma mem_openSegment_lt {w₁ w₂ z : Fin 2 → ℝ} (h : w₁ 0 < w₂ 0)
    (hz : z ∈ openSegment ℝ w₁ w₂) : z 0 ∈ Ioo (w₁ 0) (w₂ 0) ∧ z 1 = hgt w₁ w₂ (z 0) := by
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, h0, h1⟩ := mem_openSegment_iff.1 hz
  have hd : 0 < w₂ 0 - w₁ 0 := by linarith
  refine ⟨⟨by rw [h0]; nlinarith, by rw [h0]; nlinarith⟩, ?_⟩
  rw [h1, hgt, h0]
  field_simp
  ring

lemma mem_openSegment_eq {w₁ w₂ z : Fin 2 → ℝ} (h : w₁ 0 = w₂ 0) (hne : w₁ ≠ w₂)
    (hz : z ∈ openSegment ℝ w₁ w₂) :
    z 0 = w₁ 0 ∧ ∀ᶠ s in 𝓝 (z 1), pt (z 0) s ∈ openSegment ℝ w₁ w₂ := by
  obtain ⟨θ, hθ, h0, h1⟩ := mem_openSegment_iff.1 hz
  have h0' : z 0 = w₁ 0 := by rw [h0, h, sub_self, mul_zero, add_zero]
  have hd : w₂ 1 - w₁ 1 ≠ 0 := by
    intro hd
    refine hne ?_
    rw [eq_pt w₁, eq_pt w₂, h, show w₁ 1 = w₂ 1 by linarith]
  refine ⟨h0', ?_⟩
  have hc : Continuous fun s : ℝ ↦ (s - w₁ 1) / (w₂ 1 - w₁ 1) := by fun_prop
  have hθ' : (fun s : ℝ ↦ (s - w₁ 1) / (w₂ 1 - w₁ 1)) (z 1) = θ := by
    simp only [h1]; field_simp; ring
  filter_upwards [hc.continuousAt.eventually (hθ' ▸ isOpen_Ioo.mem_nhds hθ)] with s hs
  refine mem_openSegment_iff.2 ⟨_, hs, ?_, ?_⟩
  · simp [h0', h]
  · simp only [pt]
    show s = _
    field_simp
    ring

end Segment

/-! ### Labellings adapted to a complex -/

section Complex

variable {J : Type*} (K : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → J)

/-- A labelling of the plane **adapted to the complex `K`**: near every point it is locally
constant, or constant on the open simplex of `K` containing the point. -/
def IsKLabel : Prop :=
  ∀ z, (∀ᶠ v in 𝓝 z, φ v = φ z) ∨
    ∃ s ∈ K.faces, z ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ))) ∧
      ∀ v ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ))), φ v = φ z

variable {K}

/-- **Open simplices in the plane**: open triangles, vertices and open segments. -/
lemma carrier_cases {s : Finset (Fin 2 → ℝ)} (hs : s ∈ K.faces) {z : Fin 2 → ℝ}
    (hz : z ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ)))) :
    intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ))) ∈ 𝓝 z ∨ z ∈ s ∨
      ∃ w₁ ∈ s, ∃ w₂ ∈ s, w₁ ≠ w₂ ∧
        intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ))) = openSegment ℝ w₁ w₂ := by
  classical
  have hind := K.indep hs
  have hcard : s.card ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (R := ℝ)
      (vectorSpan ℝ (range (Subtype.val : s → Fin 2 → ℝ)))
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h1 h2
    omega
  have hpos : 0 < s.card := (K.nonempty_of_mem_faces hs).card_pos
  interval_cases hc : s.card
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hc
    right; left
    simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton] at hz
    simpa using hz
  · obtain ⟨w₁, w₂, hne, rfl⟩ := Finset.card_eq_two.1 hc
    right; right
    refine ⟨w₁, by simp, w₂, by simp, hne, ?_⟩
    rw [Finset.coe_pair, convexHull_pair, TauCeti.intrinsicInterior_segment hne]
  · left
    have htop : affineSpan ℝ (range (Subtype.val : s → Fin 2 → ℝ)) = ⊤ :=
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hc])
    have hr : range (Subtype.val : s → Fin 2 → ℝ) = (s : Set (Fin 2 → ℝ)) :=
      Subtype.range_coe
    have := TauCeti.intrinsicInterior_mem_nhdsWithin_affineSpan hz
    rwa [affineSpan_convexHull, show affineSpan ℝ (s : Set (Fin 2 → ℝ)) = ⊤ from hr ▸ htop,
      AffineSubspace.top_coe, nhdsWithin_univ] at this

end Complex

/-! ### Sections over a strip -/

section Strip

variable {J : Type*} {K : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)} {φ : (Fin 2 → ℝ) → J}
  (F : Finset (Finset (Fin 2 → ℝ))) (p q : ℝ)

/-- The affine function with values `e.1` at `p` and `e.2` at `q`. -/
def lin (e : ℝ × ℝ) (x : ℝ) : ℝ := e.1 + (x - p) / (q - p) * (e.2 - e.1)

variable {p q}

lemma lin_left (e : ℝ × ℝ) : lin p q e p = e.1 := by simp [lin]

lemma lin_right (hpq : p < q) (e : ℝ × ℝ) : lin p q e q = e.2 := by
  have : q - p ≠ 0 := sub_ne_zero.2 hpq.ne'
  simp [lin, div_self this]

lemma continuous_lin (e : ℝ × ℝ) : Continuous (lin p q e) := by
  unfold lin; fun_prop

lemma lin_combo (e : ℝ × ℝ) (a b x x' : ℝ) (hab : a + b = 1) :
    lin p q e (a * x + b * x') = a * lin p q e x + b * lin p q e x' := by
  simp only [lin]
  rw [show b = 1 - a by linarith]
  ring

lemma lin_hgt (hpq : p < q) {w₁ w₂ : Fin 2 → ℝ} (h : w₁ 0 ≠ w₂ 0) (x : ℝ) :
    lin p q (hgt w₁ w₂ p, hgt w₁ w₂ q) x = hgt w₁ w₂ x := by
  have h₁ : q - p ≠ 0 := sub_ne_zero.2 hpq.ne'
  have h₂ : w₂ 0 - w₁ 0 ≠ 0 := sub_ne_zero.2 h.symm
  simp only [lin, hgt]
  field_simp
  ring

variable (p q) in
/-- The **sections** over the strip: the values at `p` and `q` of the lines through the edges
`w₁ w₂` of the faces in `F` with `w₁ 0 ≤ p` and `q ≤ w₂ 0`. -/
def Sec : Finset (ℝ × ℝ) :=
  (F.biUnion fun s ↦ (s ×ˢ s).filter fun w ↦ w.1 0 ≤ p ∧ q ≤ w.2 0).image
    fun w ↦ (hgt w.1 w.2 p, hgt w.1 w.2 q)

lemma mem_Sec {e : ℝ × ℝ} : e ∈ Sec F p q ↔ ∃ s ∈ F, ∃ w₁ ∈ s, ∃ w₂ ∈ s,
    w₁ 0 ≤ p ∧ q ≤ w₂ 0 ∧ (hgt w₁ w₂ p, hgt w₁ w₂ q) = e := by
  simp only [Sec, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨w, ⟨s, hs, ⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩
    exact ⟨s, hs, w.1, h₁, w.2, h₂, h₃, h₄, rfl⟩
  · rintro ⟨s, hs, w₁, h₁, w₂, h₂, h₃, h₄, rfl⟩
    exact ⟨(w₁, w₂), ⟨s, hs, ⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩

variable (K) in
/-- A **strip** for the complex `K` with faces `F`: `p < q` and no vertex lies over the open
strip. -/
structure Strip (F : Finset (Finset (Fin 2 → ℝ))) (p q : ℝ) : Prop where
  lt : p < q
  faces : ∀ s, s ∈ F ↔ s ∈ K.faces
  novert : ∀ s ∈ F, ∀ w ∈ s, w 0 ∉ Ioo p q

variable {F}

/-- A section is the open edge of a face of `K` over the open strip. -/
lemma sec_seg (hS : Strip K F p q) {e : ℝ × ℝ} (he : e ∈ Sec F p q) :
    ∃ w₁ w₂ : Fin 2 → ℝ, ({w₁, w₂} : Finset (Fin 2 → ℝ)) ∈ K.faces ∧ w₁ 0 ≤ p ∧ q ≤ w₂ 0 ∧
      e = (hgt w₁ w₂ p, hgt w₁ w₂ q) ∧ ∀ x ∈ Ioo p q,
        pt x (lin p q e x) ∈ intrinsicInterior ℝ
          (convexHull ℝ (({w₁, w₂} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))) := by
  classical
  obtain ⟨s, hs, w₁, h₁, w₂, h₂, h₃, h₄, rfl⟩ := (mem_Sec F).1 he
  have hlt : w₁ 0 < w₂ 0 := h₃.trans_lt (hS.lt.trans_le h₄)
  have hne : w₁ ≠ w₂ := fun h ↦ hlt.ne (by rw [h])
  refine ⟨w₁, w₂, K.down_closed ((hS.faces s).1 hs) (by
    intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption) (Finset.insert_nonempty _ _), h₃, h₄, rfl,
    fun x hx ↦ ?_⟩
  rw [Finset.coe_pair, convexHull_pair, TauCeti.intrinsicInterior_segment hne,
    lin_hgt hS.lt hlt.ne]
  exact pt_hgt_mem ⟨h₃.trans_lt hx.1, hx.2.trans_le h₄⟩

/-- **Distinct sections do not meet over the open strip.** -/
lemma noncross (hS : Strip K F p q) {e e' : ℝ × ℝ} (he : e ∈ Sec F p q) (he' : e' ∈ Sec F p q)
    {x : ℝ} (hx : x ∈ Ioo p q) (h : lin p q e x = lin p q e' x) : e = e' := by
  obtain ⟨w₁, w₂, hf, h₁, h₂, rfl, hm⟩ := sec_seg hS he
  obtain ⟨w₁', w₂', hf', h₁', h₂', rfl, hm'⟩ := sec_seg hS he'
  have heq := Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hf hf' (hm x hx)
    (h ▸ hm' x hx)
  have hw₁ : w₁ ∈ ({w₁', w₂'} : Finset (Fin 2 → ℝ)) := heq ▸ Finset.mem_insert_self _ _
  have hw₂ : w₂ ∈ ({w₁', w₂'} : Finset (Fin 2 → ℝ)) := heq ▸ by simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
  have hpq := hS.lt
  obtain rfl : w₁ = w₁' := hw₁.resolve_right fun h ↦ by
    have := congrFun h 0; linarith
  obtain rfl : w₂ = w₂' := hw₂.resolve_left fun h ↦ by
    have := congrFun h 0; linarith
  rfl

/-- **The order of two sections does not depend on the point of the strip.** -/
lemma lt_of_lt (hS : Strip K F p q) {e e' : ℝ × ℝ} (he : e ∈ Sec F p q) (he' : e' ∈ Sec F p q)
    {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q) (h : lin p q e x < lin p q e' x) :
    lin p q e x' < lin p q e' x' := by
  by_contra hc
  push Not at hc
  have hcont : ContinuousOn (fun y ↦ lin p q e' y - lin p q e y) (uIcc x x') :=
    ((continuous_lin e').sub (continuous_lin e)).continuousOn
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hcont
    (show (0 : ℝ) ∈ uIcc _ _ from Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
  have hyI : y ∈ Ioo p q := ordConnected_Ioo.uIcc_subset hx hx' hy
  have := noncross hS he he' hyI (by simp only at hy0; linarith)
  rw [this] at h
  exact lt_irrefl _ h

lemma lt_iff_lt (hS : Strip K F p q) {e e' : ℝ × ℝ} (he : e ∈ Sec F p q) (he' : e' ∈ Sec F p q)
    {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q) :
    lin p q e x < lin p q e' x ↔ lin p q e x' < lin p q e' x' :=
  ⟨lt_of_lt hS he he' hx hx', lt_of_lt hS he he' hx' hx⟩

lemma le_iff_le (hS : Strip K F p q) {e e' : ℝ × ℝ} (he : e ∈ Sec F p q) (he' : e' ∈ Sec F p q)
    {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q) :
    lin p q e x ≤ lin p q e' x ↔ lin p q e x' ≤ lin p q e' x' := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, lt_iff_lt hS he he' hx hx']
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [noncross hS he he' hx h]
  · rw [noncross hS he he' hx' h]

/-- **Classification of points over the open strip**: the label is locally constant, or the point
lies on a section along which the label is constant. -/
lemma classify (hS : Strip K F p q) (hφ : IsKLabel K φ) {z : Fin 2 → ℝ} (hz : z 0 ∈ Ioo p q) :
    (∀ᶠ v in 𝓝 z, φ v = φ z) ∨ ∃ e ∈ Sec F p q, z 1 = lin p q e (z 0) ∧
      ∀ x ∈ Ioo p q, φ (pt x (lin p q e x)) = φ z := by
  rcases hφ z with h | ⟨s, hs, hzs, hc⟩
  · exact Or.inl h
  have hsF := (hS.faces s).2 hs
  have seg : ∀ w₁ ∈ s, ∀ w₂ ∈ s, w₁ 0 < w₂ 0 → z ∈ openSegment ℝ w₁ w₂ →
      (∀ v ∈ openSegment ℝ w₁ w₂, φ v = φ z) → ∃ e ∈ Sec F p q, z 1 = lin p q e (z 0) ∧
        ∀ x ∈ Ioo p q, φ (pt x (lin p q e x)) = φ z := by
    intro w₁ hw₁ w₂ hw₂ hlt hzs hc
    obtain ⟨hz0, hz1⟩ := mem_openSegment_lt hlt hzs
    have h₁ : w₁ 0 ≤ p := not_lt.1 fun h ↦ hS.novert s hsF w₁ hw₁ ⟨h, hz0.1.trans hz.2⟩
    have h₂ : q ≤ w₂ 0 := not_lt.1 fun h ↦ hS.novert s hsF w₂ hw₂ ⟨hz.1.trans hz0.2, h⟩
    refine ⟨_, (mem_Sec F).2 ⟨s, hsF, w₁, hw₁, w₂, hw₂, h₁, h₂, rfl⟩, ?_, fun x hx ↦ ?_⟩
    · rw [lin_hgt hS.lt hlt.ne]; exact hz1
    · rw [lin_hgt hS.lt hlt.ne]
      exact hc _ (pt_hgt_mem ⟨h₁.trans_lt hx.1, hx.2.trans_le h₂⟩)
  rcases carrier_cases hs hzs with hn | hv | ⟨w₁, hw₁, w₂, hw₂, hne, hseg⟩
  · left
    filter_upwards [hn] with v hv using hc v hv
  · exact absurd hz (hS.novert s hsF z hv)
  · rw [hseg] at hzs hc
    right
    rcases lt_trichotomy (w₁ 0) (w₂ 0) with hlt | heq | hgt'
    · exact seg w₁ hw₁ w₂ hw₂ hlt hzs hc
    · exact absurd ((mem_openSegment_eq heq hne hzs).1 ▸ hz) (hS.novert s hsF w₁ hw₁)
    · rw [openSegment_symm] at hzs hc
      exact seg w₂ hw₂ w₁ hw₁ hgt' hzs hc

/-! ### The label over the strip only depends on the position relative to the sections -/

variable (F p q) in
/-- The sections strictly below `t` and those at or below `t`, over `x`. -/
def B (x t : ℝ) : Finset (ℝ × ℝ) × Finset (ℝ × ℝ) :=
  ((Sec F p q).filter fun e ↦ lin p q e x < t, (Sec F p q).filter fun e ↦ lin p q e x ≤ t)

lemma continuous_pt_lin (e : ℝ × ℝ) : Continuous fun y ↦ pt y (lin p q e y) :=
  continuous_pt continuous_id (continuous_lin e)

/-- **The label is constant along a section.** -/
lemma sec_const (hS : Strip K F p q) (hφ : IsKLabel K φ) {e : ℝ × ℝ} (he : e ∈ Sec F p q)
    {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q) :
    φ (pt x (lin p q e x)) = φ (pt x' (lin p q e x')) := by
  refine eq_of_isPreconnected (f := fun y ↦ φ (pt y (lin p q e y))) isPreconnected_Ioo
    (fun y hy ↦ ?_) hx hx'
  rcases classify hS hφ (z := pt y (lin p q e y)) hy with h | ⟨e', he', h1, h2⟩
  · exact nhdsWithin_le_nhds (((continuous_pt_lin e).tendsto y).eventually h)
  · have := noncross hS he he' hy h1
    subst this
    exact eventually_nhdsWithin_of_forall h2

lemma mem_B_fst {x t : ℝ} {e : ℝ × ℝ} : e ∈ (B F p q x t).1 ↔ e ∈ Sec F p q ∧ lin p q e x < t :=
  Finset.mem_filter

lemma mem_B_snd {x t : ℝ} {e : ℝ × ℝ} : e ∈ (B F p q x t).2 ↔ e ∈ Sec F p q ∧ lin p q e x ≤ t :=
  Finset.mem_filter

/-- **The label only depends on the sections below and at or below the point.** -/
theorem eq_of_B_eq (hS : Strip K F p q) (hφ : IsKLabel K φ) {x x' t t' : ℝ} (hx : x ∈ Ioo p q)
    (hx' : x' ∈ Ioo p q) (h : B F p q x t = B F p q x' t') : φ (pt x t) = φ (pt x' t') := by
  have h1 : ∀ e ∈ Sec F p q, (lin p q e x < t ↔ lin p q e x' < t') := fun e he ↦ by
    have := congrArg (e ∈ ·.1) h
    simp only [mem_B_fst, he, true_and, eq_iff_iff] at this
    exact this
  have h2 : ∀ e ∈ Sec F p q, (lin p q e x ≤ t ↔ lin p q e x' ≤ t') := fun e he ↦ by
    have := congrArg (e ∈ ·.2) h
    simp only [mem_B_snd, he, true_and, eq_iff_iff] at this
    exact this
  by_cases hon : ∃ e ∈ Sec F p q, lin p q e x = t
  · obtain ⟨e, he, rfl⟩ := hon
    have : lin p q e x' = t' :=
      le_antisymm ((h2 e he).1 le_rfl) (not_lt.1 fun h' ↦ lt_irrefl _ ((h1 e he).2 h'))
    rw [← this]
    exact sec_const hS hφ he hx hx'
  push Not at hon
  have hside : ∀ e ∈ Sec F p q, (lin p q e x < t ∧ lin p q e x' < t') ∨
      (t < lin p q e x ∧ t' < lin p q e x') := fun e he ↦ by
    rcases (hon e he).lt_or_gt with hlt | hlt
    · exact Or.inl ⟨hlt, (h1 e he).1 hlt⟩
    · exact Or.inr ⟨hlt, not_le.1 fun h' ↦ absurd ((h2 e he).2 h') (not_le.2 hlt)⟩
  refine eq_of_isPreconnected (convex_segment _ _).isPreconnected (fun v hv ↦ ?_)
    (left_mem_segment ℝ (pt x t) (pt x' t')) (right_mem_segment ℝ (pt x t) (pt x' t'))
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  have hv0 : (a • pt x t + b • pt x' t') 0 = a * x + b * x' := by simp
  have hv1 : (a • pt x t + b • pt x' t') 1 = a * t + b * t' := by simp
  have hI : (a • pt x t + b • pt x' t') 0 ∈ Ioo p q := by
    rw [hv0]; exact convex_Ioo p q hx hx' ha hb hab
  rcases classify hS hφ hI with h' | ⟨e, he, he1, -⟩
  · exact nhdsWithin_le_nhds h'
  · rw [hv0, hv1, lin_combo e a b x x' hab] at he1
    rcases hside e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases ha.lt_or_eq with ha' | rfl
      · nlinarith
      · rw [zero_add] at hab; subst hab; linarith
    · rcases ha.lt_or_eq with ha' | rfl
      · nlinarith
      · rw [zero_add] at hab; subst hab; linarith

lemma exists_between_finset (S T : Finset ℝ) (h : ∀ s ∈ S, ∀ u ∈ T, s < u) :
    ∃ t, (∀ s ∈ S, s < t) ∧ ∀ u ∈ T, t < u := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨T.min' hT - 1, by simp, fun u hu ↦ by linarith [T.min'_le u hu]⟩
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨S.max' hS + 1, fun s hs ↦ by linarith [S.le_max' s hs], by simp⟩
    · have := h _ (S.max'_mem hS) _ (T.min'_mem hT)
      exact ⟨(S.max' hS + T.min' hT) / 2, fun s hs ↦ by linarith [S.le_max' s hs],
        fun u hu ↦ by linarith [T.min'_le u hu]⟩

lemma B_sec (hS : Strip K F p q) {e : ℝ × ℝ} (he : e ∈ Sec F p q) {x x' : ℝ} (hx : x ∈ Ioo p q)
    (hx' : x' ∈ Ioo p q) : B F p q x' (lin p q e x') = B F p q x (lin p q e x) := by
  refine Prod.ext (Finset.filter_congr fun e' he' ↦ ?_) (Finset.filter_congr fun e' he' ↦ ?_)
  · exact lt_iff_lt hS he' he hx' hx
  · exact le_iff_le hS he' he hx' hx

/-- **Every position relative to the sections over `x` is realized over `x'`.** -/
lemma exists_B_eq (hS : Strip K F p q) {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q)
    (t : ℝ) : ∃ t', B F p q x' t' = B F p q x t := by
  classical
  by_cases hon : ∃ e ∈ Sec F p q, lin p q e x = t
  · obtain ⟨e, he, rfl⟩ := hon
    exact ⟨_, B_sec hS he hx hx'⟩
  push Not at hon
  obtain ⟨t', h₁, h₂⟩ := exists_between_finset
    (((Sec F p q).filter fun e ↦ lin p q e x < t).image fun e ↦ lin p q e x')
    (((Sec F p q).filter fun e ↦ t < lin p q e x).image fun e ↦ lin p q e x') (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨e, ⟨he, hlt⟩, rfl⟩ _ ⟨e', ⟨he', hlt'⟩, rfl⟩
      exact lt_of_lt hS he he' hx hx' (hlt.trans hlt'))
  have key : ∀ e ∈ Sec F p q, (lin p q e x' < t' ↔ lin p q e x < t) ∧
      (lin p q e x' ≤ t' ↔ lin p q e x < t) := fun e he ↦ by
    rcases (hon e he).lt_or_gt with hlt | hlt
    · have := h₁ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨he, hlt⟩))
      exact ⟨⟨fun _ ↦ hlt, fun _ ↦ this⟩, ⟨fun _ ↦ hlt, fun _ ↦ this.le⟩⟩
    · have := h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨he, hlt⟩))
      exact ⟨⟨fun h ↦ absurd (h.trans this) (lt_irrefl _), fun h ↦ absurd (h.trans hlt)
        (lt_irrefl _)⟩, ⟨fun h ↦ absurd (h.trans_lt this) (lt_irrefl _), fun h ↦ absurd
        (h.trans hlt) (lt_irrefl _)⟩⟩
  refine ⟨t', Prod.ext (Finset.filter_congr fun e he ↦ (key e he).1)
    (Finset.filter_congr fun e he ↦ ?_)⟩
  rw [(key e he).2]
  exact ⟨fun h ↦ h.le, fun h ↦ h.lt_of_ne (hon e he)⟩

end Strip

/-! ### Essential sections -/

section Essential

variable {J : Type*} {K : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)}
  {F : Finset (Finset (Fin 2 → ℝ))} {p q : ℝ} {φ : (Fin 2 → ℝ) → J}

/-- Near a section, the sections below and at or below a point of the fibre. -/
lemma eventually_B (hS : Strip K F p q) {e : ℝ × ℝ} (he : e ∈ Sec F p q) {x : ℝ}
    (hx : x ∈ Ioo p q) :
    ∀ᶠ s in 𝓝 (lin p q e x), B F p q x s =
      ((Sec F p q).filter fun e' ↦ if e' = e then lin p q e x < s else lin p q e' x < lin p q e x,
        (Sec F p q).filter fun e' ↦
          if e' = e then lin p q e x ≤ s else lin p q e' x < lin p q e x) := by
  classical
  have h : ∀ e' ∈ Sec F p q, ∀ᶠ s in 𝓝 (lin p q e x),
      (lin p q e' x < s ↔ if e' = e then lin p q e x < s else lin p q e' x < lin p q e x) ∧
      (lin p q e' x ≤ s ↔ if e' = e then lin p q e x ≤ s else lin p q e' x < lin p q e x) := by
    intro e' he'
    by_cases hee : e' = e
    · subst hee; exact Eventually.of_forall fun s ↦ by simp
    · have hne : lin p q e' x ≠ lin p q e x := fun h ↦ hee (noncross hS he' he hx h)
      simp only [hee, ite_false]
      rcases hne.lt_or_gt with hlt | hlt
      · filter_upwards [Ioi_mem_nhds hlt] with s hs
        exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hs⟩, ⟨fun _ ↦ hlt, fun _ ↦ (mem_Ioi.1 hs).le⟩⟩
      · filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ⟨⟨fun h ↦ absurd (h.trans hs) (lt_irrefl _), fun h ↦ absurd h (not_lt.2 hlt.le)⟩,
          ⟨fun h ↦ absurd (h.trans_lt hs) (lt_irrefl _), fun h ↦ absurd h (not_lt.2 hlt.le)⟩⟩
  filter_upwards [(eventually_all_finset _).2 h] with s hs
  exact Prod.ext (Finset.filter_congr fun e' he' ↦ (hs e' he').1)
    (Finset.filter_congr fun e' he' ↦ (hs e' he').2)

/-- **Whether a section is essential does not depend on the point of the strip.** -/
lemma not_ess_of (hS : Strip K F p q) (hφ : IsKLabel K φ) {e : ℝ × ℝ} (he : e ∈ Sec F p q)
    {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q)
    (h : ∀ᶠ s in 𝓝 (lin p q e x), φ (pt x s) = φ (pt x (lin p q e x))) :
    ∀ᶠ s in 𝓝 (lin p q e x'), φ (pt x' s) = φ (pt x' (lin p q e x')) := by
  classical
  set t := lin p q e x
  set t' := lin p q e x'
  have hτ : Tendsto (fun s ↦ s - t' + t) (𝓝 t') (𝓝 t) := by
    have : Continuous fun s : ℝ ↦ s - t' + t := by fun_prop
    simpa using this.tendsto t'
  filter_upwards [hτ.eventually (h.and (eventually_B hS he hx)), eventually_B hS he hx']
    with s ⟨hs₁, hs₂⟩ hs₃
  have hB : B F p q x (s - t' + t) = B F p q x' s := by
    rw [hs₂, hs₃]
    refine Prod.ext (Finset.filter_congr fun e' he' ↦ ?_) (Finset.filter_congr fun e' he' ↦ ?_)
    · by_cases hee : e' = e
      · simp only [hee, ite_true]; constructor <;> intro <;> linarith
      · simp only [hee, ite_false]; exact lt_iff_lt hS he' he hx hx'
    · by_cases hee : e' = e
      · simp only [hee, ite_true]; constructor <;> intro <;> linarith
      · simp only [hee, ite_false]; exact lt_iff_lt hS he' he hx hx'
  rw [← eq_of_B_eq hS hφ hx hx' hB, hs₁]
  exact eq_of_B_eq hS hφ hx hx' (B_sec hS he hx hx').symm

/-- Off the sections the label is locally constant along the fibre. -/
lemma not_ess_off (hS : Strip K F p q) (hφ : IsKLabel K φ) {x : ℝ} (hx : x ∈ Ioo p q) {t : ℝ}
    (ht : ∀ e ∈ Sec F p q, lin p q e x ≠ t) : ∀ᶠ s in 𝓝 t, φ (pt x s) = φ (pt x t) := by
  rcases classify hS hφ (z := pt x t) hx with h | ⟨e, he, h1, -⟩
  · exact ((continuous_pt continuous_const continuous_id).tendsto t).eventually h
  · exact absurd h1.symm (ht e he)

variable (F p q φ) in
/-- The **essential sections**: those whose value over the midpoint of the strip is essential. -/
def essA : Finset (ℝ × ℝ) :=
  @Finset.filter _ (fun e ↦ lin p q e ((p + q) / 2) ∈ Ess fun s ↦ φ (pt ((p + q) / 2) s))
    (fun _ ↦ Classical.propDecidable _) (Sec F p q)

lemma mid_mem (hpq : p < q) : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩

lemma mem_essA {e : ℝ × ℝ} : e ∈ essA F p q φ ↔
    e ∈ Sec F p q ∧ lin p q e ((p + q) / 2) ∈ Ess fun s ↦ φ (pt ((p + q) / 2) s) :=
  @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _

lemma essA_subset : essA F p q φ ⊆ Sec F p q := fun _ he ↦ (mem_essA.1 he).1

/-- **The essential points over the open strip are the values of the essential sections.** -/
lemma ess_eq (hS : Strip K F p q) (hφ : IsKLabel K φ) {x : ℝ} (hx : x ∈ Ioo p q) :
    Ess (fun s ↦ φ (pt x s)) = (fun e ↦ lin p q e x) '' (essA F p q φ : Set (ℝ × ℝ)) := by
  classical
  have hm := mid_mem hS.lt
  ext t
  constructor
  · intro ht
    by_cases hon : ∃ e ∈ Sec F p q, lin p q e x = t
    · obtain ⟨e, he, rfl⟩ := hon
      exact ⟨e, Finset.mem_coe.2 (mem_essA.2
        ⟨he, fun hc ↦ ht (not_ess_of hS hφ he hm hx hc)⟩), rfl⟩
    · push Not at hon
      exact absurd (not_ess_off hS hφ hx hon) ht
  · rintro ⟨e, he, rfl⟩ hc
    obtain ⟨he₁, he₂⟩ := mem_essA.1 (Finset.mem_coe.1 he)
    exact he₂ (not_ess_of hS hφ he₁ hx hm hc)

/-! ### Sorting the essential sections -/

variable (F p q φ) in
/-- The number of essential sections. -/
def essN : ℕ := (essA F p q φ).card

variable (F p q φ) in
/-- The essential sections, sorted lexicographically by their values at `p` and `q`. -/
def essσ (i : ℕ) : ℝ × ℝ :=
  if h : i < essN F p q φ then
    ofLex (((essA F p q φ).map toLex.toEmbedding).orderEmbOfFin (by simp [essN]) ⟨i, h⟩)
  else 0

lemma essσ_mem {i : ℕ} (hi : i < essN F p q φ) : essσ F p q φ i ∈ essA F p q φ := by
  have := Finset.orderEmbOfFin_mem ((essA F p q φ).map toLex.toEmbedding)
    (by simp [essN]) ⟨i, hi⟩
  obtain ⟨a, ha, he⟩ := Finset.mem_map.1 this
  simp only [essσ, hi, ↓reduceDIte, ← he]
  exact ha

lemma exists_essσ {e : ℝ × ℝ} (he : e ∈ essA F p q φ) : ∃ i < essN F p q φ, essσ F p q φ i = e := by
  have hm : toLex e ∈ (essA F p q φ).map toLex.toEmbedding := Finset.mem_map_of_mem _ he
  have hr := Finset.range_orderEmbOfFin ((essA F p q φ).map toLex.toEmbedding)
    (by simp [essN] : _ = essN F p q φ)
  rw [← Finset.mem_coe, ← hr] at hm
  obtain ⟨⟨i, hi⟩, hie⟩ := hm
  refine ⟨i, hi, ?_⟩
  simp only [essσ, hi, ↓reduceDIte, hie]
  rfl

lemma essσ_lex {i j : ℕ} (hij : i < j) (hj : j < essN F p q φ) :
    toLex (essσ F p q φ i) < toLex (essσ F p q φ j) := by
  simp only [essσ, hj, hij.trans hj, ↓reduceDIte, toLex_ofLex]
  exact (((essA F p q φ).map toLex.toEmbedding).orderEmbOfFin _).strictMono
    (show (⟨i, hij.trans hj⟩ : Fin _) < ⟨j, hj⟩ from hij)

/-- Sections below one another over the open strip are at or below one another at its ends. -/
lemma ends_le (hpq : p < q) {e e' : ℝ × ℝ} (h : ∀ y ∈ Ioo p q, lin p q e y < lin p q e' y) :
    e.1 ≤ e'.1 ∧ e.2 ≤ e'.2 := by
  have hc : IsClosed {y | lin p q e y ≤ lin p q e' y} :=
    isClosed_le (continuous_lin e) (continuous_lin e')
  have hsub : Icc p q ⊆ {y | lin p q e y ≤ lin p q e' y} := by
    rw [← closure_Ioo hpq.ne]
    exact closure_minimal (fun y hy ↦ (h y hy).le) hc
  have h₁ := hsub (left_mem_Icc.2 hpq.le)
  have h₂ := hsub (right_mem_Icc.2 hpq.le)
  simp only [mem_ofPred_eq, lin_left, lin_right hpq] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **The essential sections are strictly increasing over the open strip.** -/
lemma essσ_lt (hS : Strip K F p q) {i j : ℕ} (hij : i < j) (hj : j < essN F p q φ) {x : ℝ}
    (hx : x ∈ Ioo p q) : lin p q (essσ F p q φ i) x < lin p q (essσ F p q φ j) x := by
  have hi' := essA_subset (essσ_mem (F := F) (p := p) (q := q) (φ := φ) (hij.trans hj))
  have hj' := essA_subset (essσ_mem (F := F) (p := p) (q := q) (φ := φ) hj)
  have hlex := essσ_lex (F := F) (p := p) (q := q) (φ := φ) hij hj
  have hne : essσ F p q φ i ≠ essσ F p q φ j := fun h ↦ (h ▸ hlex).ne rfl
  rcases (show lin p q (essσ F p q φ i) x ≠ lin p q (essσ F p q φ j) x from
    fun h ↦ hne (noncross hS hi' hj' hx h)).lt_or_gt with h | h
  · exact h
  · obtain ⟨h₁, h₂⟩ := ends_le hS.lt fun y hy ↦ lt_of_lt hS hj' hi' hx hy h
    refine absurd hlex (not_lt.2 ?_)
    rw [Prod.Lex.le_iff]
    rcases h₁.lt_or_eq with h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr ⟨h₁, h₂⟩

lemma essσ_le (hS : Strip K F p q) {i j : ℕ} (hij : i ≤ j) (hj : j < essN F p q φ) :
    (essσ F p q φ i).1 ≤ (essσ F p q φ j).1 ∧ (essσ F p q φ i).2 ≤ (essσ F p q φ j).2 := by
  rcases hij.lt_or_eq with hij | rfl
  · exact ends_le hS.lt fun y hy ↦ essσ_lt hS hij hj hy
  · exact ⟨le_rfl, le_rfl⟩

/-- **The essential points of the fibre over the open strip are the values of the sorted
essential sections.** -/
lemma ess_eq_image (hS : Strip K F p q) (hφ : IsKLabel K φ) {x : ℝ} (hx : x ∈ Ioo p q) :
    Ess (fun s ↦ φ (pt x s)) = (fun i ↦ lin p q (essσ F p q φ i) x) '' Iio (essN F p q φ) := by
  rw [ess_eq hS hφ hx]
  ext t
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, hi, rfl⟩ := exists_essσ (Finset.mem_coe.1 he)
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, Finset.mem_coe.2 (essσ_mem hi), rfl⟩

lemma cnt_eq_of_B {x x' t t' : ℝ} (h : B F p q x t = B F p q x' t') :
    cnt (fun i ↦ lin p q (essσ F p q φ i) x) (essN F p q φ) t =
      cnt (fun i ↦ lin p q (essσ F p q φ i) x') (essN F p q φ) t' := by
  have hm : ∀ i ∈ Finset.range (essN F p q φ), essσ F p q φ i ∈ Sec F p q := fun i hi ↦
    essA_subset (essσ_mem (Finset.mem_range.1 hi))
  refine Prod.ext ?_ ?_ <;> simp only [cnt] <;>
    refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
  · have := congrArg (essσ F p q φ i ∈ ·.1) h
    simpa only [mem_B_fst, hm i hi, true_and, eq_iff_iff] using this
  · have := congrArg (essσ F p q φ i ∈ ·.2) h
    simpa only [mem_B_snd, hm i hi, true_and, eq_iff_iff] using this

/-- **The label over the open strip only depends on the position relative to the essential
sections.** -/
theorem eq_of_cnt_essσ (hS : Strip K F p q) (hφ : IsKLabel K φ) {x x' t t' : ℝ}
    (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q)
    (h : cnt (fun i ↦ lin p q (essσ F p q φ i) x) (essN F p q φ) t =
      cnt (fun i ↦ lin p q (essσ F p q φ i) x') (essN F p q φ) t') :
    φ (pt x t) = φ (pt x' t') := by
  obtain ⟨t'', ht''⟩ := exists_B_eq hS hx hx' t
  rw [eq_of_B_eq hS hφ hx hx' ht''.symm]
  refine eq_of_cnt_eq (ψ := fun s ↦ φ (pt x' s)) (fun s hs ↦ ?_)
    ((cnt_eq_of_B ht'').trans h)
  rw [ess_eq_image hS hφ hx'] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact ⟨i, hi, rfl⟩

/-- **Every position relative to the essential sections over `x` is realized over `x'`.** -/
lemma exists_cnt_essσ (hS : Strip K F p q) {x x' : ℝ} (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q)
    (t : ℝ) : ∃ t', cnt (fun i ↦ lin p q (essσ F p q φ i) x') (essN F p q φ) t' =
      cnt (fun i ↦ lin p q (essσ F p q φ i) x) (essN F p q φ) t := by
  obtain ⟨t', ht'⟩ := exists_B_eq hS hx hx' t
  exact ⟨t', cnt_eq_of_B ht'⟩

end Essential

/-! ### Finiteness of the essential points over any point -/

section Finite

variable {J : Type*} {K : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)} {φ : (Fin 2 → ℝ) → J}

variable (F : Finset (Finset (Fin 2 → ℝ))) in
/-- The heights over `x` of the vertices and of the non-vertical open edges of the faces in
`F`. -/
def vFin (x : ℝ) : Finset ℝ :=
  ((F.biUnion fun s ↦ (s ×ˢ s).filter fun w ↦ w.1 0 < x ∧ x < w.2 0).image
      fun w ↦ hgt w.1 w.2 x) ∪
    (F.biUnion fun s ↦ s.filter fun w ↦ w 0 = x).image fun w ↦ w 1

/-- **The essential points of every fibre lie in a finite set.** -/
theorem ess_subset_vFin {F : Finset (Finset (Fin 2 → ℝ))} (hF : ∀ s, s ∈ F ↔ s ∈ K.faces)
    (hφ : IsKLabel K φ) (x : ℝ) : Ess (fun s ↦ φ (pt x s)) ⊆ vFin F x := by
  intro t ht
  have hfib : ∀ U ∈ 𝓝 (pt x t), (∀ v ∈ U, φ v = φ (pt x t)) → False := fun U hU hc ↦
    ht ((((continuous_pt continuous_const continuous_id).tendsto t).eventually
      (Filter.mem_of_superset hU hc)))
  rcases hφ (pt x t) with h | ⟨s, hs, hzs, hc⟩
  · exact (hfib _ h fun _ hv ↦ hv).elim
  have hsF := (hF s).2 hs
  have seg : ∀ w₁ ∈ s, ∀ w₂ ∈ s, w₁ 0 < w₂ 0 → pt x t ∈ openSegment ℝ w₁ w₂ → t ∈ vFin F x := by
    intro w₁ hw₁ w₂ hw₂ hlt hz
    obtain ⟨hz0, hz1⟩ := mem_openSegment_lt hlt hz
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(w₁, w₂), ?_, hz1.symm⟩)
    exact Finset.mem_biUnion.2 ⟨s, hsF, Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hw₁, hw₂⟩, hz0.1, hz0.2⟩⟩
  rcases carrier_cases hs hzs with hn | hv | ⟨w₁, hw₁, w₂, hw₂, hne, hseg⟩
  · exact (hfib _ hn hc).elim
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨pt x t, Finset.mem_biUnion.2
      ⟨s, hsF, Finset.mem_filter.2 ⟨hv, rfl⟩⟩, rfl⟩)
  · rw [hseg] at hzs hc
    rcases lt_trichotomy (w₁ 0) (w₂ 0) with hlt | heq | hgt'
    · exact seg w₁ hw₁ w₂ hw₂ hlt hzs
    · obtain ⟨-, hev⟩ := mem_openSegment_eq heq hne hzs
      exact (ht (hev.mono fun s hs ↦ hc _ hs)).elim
    · rw [openSegment_symm] at hzs
      exact seg w₂ hw₂ w₁ hw₁ hgt' hzs

end Finite

end FCT.Mesh.PLStripTwo
