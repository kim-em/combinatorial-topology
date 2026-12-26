module

public import FCT.Alexander.BoxWall
public import FCT.Alexander.LocalCone
public import FCT.Alexander.RimCap

/-!
# Box cut of a stack with one run: cone neighbourhoods and the normal form

Part of the box-cut plan for the thin filling of a stack with one run at its bottom
(`StackRunThinFilling`, `FCT.Alexander.RimRun`; the box cut is `IsPLBallFilling.boxExcision`,
`FCT.Alexander.BoxCut`, and the walled stack is `exists_walledStack_filling`,
`FCT.Alexander.BoxWall`).

* **Faces of planar stacks are polyhedral** (`stackFace`, `isPolyhedralSet_stackFace`): the face
  of a stack over an edge is a planar trapezoid, or two triangles when the edge degenerates inside
  the slab; each is the convex hull of its corners (`stackFace_eq_convexHull`).
* **Capped planar stacks are polyhedral** (`IsStackPlanar.isPolyhedralSet_stackSide`,
  `isPolyhedralSet_stackSphere`), and hence **conical near each of their points**
  (`exists_stackSphere_cone`, by `IsPolyhedralSet.exists_cone_nbhd`). This is the cone hypothesis
  of the box excision at the pinch point of a run. No straightening of the stack is needed.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Faces of planar stacks -/

section Face

/-- The **face of a stack over an edge** `i → j` and the slab `[a, b]`: at each height `t`, the
segment between the vertices `i` and `j` of the level-`t` polygon. -/
def stackFace (p w : ℕ → Fin 2 → ℝ) (a b : ℝ) (i j : ℕ) : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Icc a b ∧
    Fin.tail x ∈ segment ℝ (stackVertex p w (x 0) i) (stackVertex p w (x 0) j)}

/-- The side of a stack is the union of its faces. -/
theorem stackSide_eq_iUnion_stackFace {n : ℕ} (hn : n ≠ 0) (p w : ℕ → Fin 2 → ℝ) (a b : ℝ) :
    stackSide n p w a b = ⋃ i ∈ Finset.range n, stackFace p w a b i (cycSucc n i) := by
  ext x
  simp only [stackSide, stackFace, stackPolygon, polygonSet_map_range _ hn, mem_ofPred_eq,
    mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h0, i, hi, hx⟩
    exact ⟨i, hi, h0, hx⟩
  · rintro ⟨i, hi, h0, hx⟩
    exact ⟨h0, i, hi, hx⟩

/-- A face splits at an intermediate height. -/
theorem stackFace_union {p w : ℕ → Fin 2 → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (i j : ℕ) :
    stackFace p w a b i j = stackFace p w a c i j ∪ stackFace p w c b i j := by
  ext x
  simp only [stackFace, mem_ofPred_eq, mem_union, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    rcases le_total (x 0) c with h' | h'
    · exact Or.inl ⟨⟨h1, h'⟩, h⟩
    · exact Or.inr ⟨⟨h', h2⟩, h⟩
  · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
    · exact ⟨⟨h1, h2.trans hcb⟩, h⟩
    · exact ⟨⟨hac.trans h1, h2⟩, h⟩

theorem stackVertex_lineMap (p w : ℕ → Fin 2 → ℝ) (i : ℕ) {s₁ s₂ a b : ℝ} (hs : s₁ + s₂ = 1) :
    s₁ • stackVertex p w a i + s₂ • stackVertex p w b i =
      stackVertex p w (s₁ * a + s₂ * b) i := by
  simp only [stackVertex, smul_add, add_smul, mul_smul]
  rw [show s₁ • p i + s₁ • a • w i + (s₂ • p i + s₂ • b • w i) =
    (s₁ + s₂) • p i + (s₁ • a • w i + s₂ • b • w i) by module, hs, one_smul]

/-- The corners of a face. -/
def stackFaceCorners (p w : ℕ → Fin 2 → ℝ) (a b : ℝ) (i j : ℕ) : Set (Fin 3 → ℝ) :=
  {Fin.cons a (stackVertex p w a i), Fin.cons a (stackVertex p w a j),
    Fin.cons b (stackVertex p w b i), Fin.cons b (stackVertex p w b j)}

theorem stackFace_subset_convexHull {p w : ℕ → Fin 2 → ℝ} {a b : ℝ} (hab : a ≤ b) (i j : ℕ) :
    stackFace p w a b i j ⊆ convexHull ℝ (stackFaceCorners p w a b i j) := by
  rintro x ⟨hx0, hx⟩
  rw [← segment_eq_Icc hab] at hx0
  obtain ⟨s₁, s₂, hs₁, hs₂, hs, ht⟩ := hx0
  obtain ⟨r₁, r₂, hr₁, hr₂, hr, hy⟩ := hx
  have hconv := convex_convexHull ℝ (stackFaceCorners p w a b i j)
  have hmem : ∀ y ∈ stackFaceCorners p w a b i j, y ∈ convexHull ℝ (stackFaceCorners p w a b i j) :=
    fun y hy => subset_convexHull ℝ _ hy
  simp only [smul_eq_mul] at ht
  have hv : ∀ k : ℕ, s₁ • (Fin.cons a (stackVertex p w a k) : Fin 3 → ℝ) +
      s₂ • (Fin.cons b (stackVertex p w b k) : Fin 3 → ℝ) =
      Fin.cons (x 0) (stackVertex p w (x 0) k) := fun k => by
    have h := congrFun (stackVertex_lineMap p w k (a := a) (b := b) hs)
    rw [ht] at h
    ext m
    refine Fin.cases ?_ (fun m => ?_) m
    · simp [← ht]
    · simp [← h m]
  have hYi : (Fin.cons (x 0) (stackVertex p w (x 0) i) : Fin 3 → ℝ) ∈
      convexHull ℝ (stackFaceCorners p w a b i j) := by
    rw [← hv i]
    exact hconv (hmem _ (by simp [stackFaceCorners])) (hmem _ (by simp [stackFaceCorners]))
      hs₁ hs₂ hs
  have hYj : (Fin.cons (x 0) (stackVertex p w (x 0) j) : Fin 3 → ℝ) ∈
      convexHull ℝ (stackFaceCorners p w a b i j) := by
    rw [← hv j]
    exact hconv (hmem _ (by simp [stackFaceCorners])) (hmem _ (by simp [stackFaceCorners]))
      hs₁ hs₂ hs
  have hx : x = r₁ • (Fin.cons (x 0) (stackVertex p w (x 0) i) : Fin 3 → ℝ) +
      r₂ • (Fin.cons (x 0) (stackVertex p w (x 0) j) : Fin 3 → ℝ) := by
    ext m
    refine Fin.cases ?_ (fun m => ?_) m
    · simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
      rw [← add_mul, hr, one_mul]
    · have := congrFun hy m
      simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul, Fin.tail] at this ⊢
      exact this.symm
  rw [hx]
  exact hconv hYi hYj hr₁ hr₂ hr

/-- **A face whose edge does not change orientation in the slab is convex**: if
`vⱼ(t) - vᵢ(t) = (α + t β) • u` with `α + t β ≥ 0` at both ends. -/
theorem convex_stackFace {p w : ℕ → Fin 2 → ℝ} {a b : ℝ} {i j : ℕ} {u : Fin 2 → ℝ} {α β : ℝ}
    (hp : p j - p i = α • u) (hw : w j - w i = β • u) (ha : 0 ≤ α + a * β)
    (hb : 0 ≤ α + b * β) : Convex ℝ (stackFace p w a b i j) := by
  have hd : ∀ t, stackVertex p w t j - stackVertex p w t i = (α + t * β) • u := fun t => by
    rw [stackVertex_sub, hp, hw, smul_smul, ← add_smul]
  have hf : ∀ t ∈ Icc a b, 0 ≤ α + t * β := fun t ht => by
    rcases le_total 0 β with hβ | hβ
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hseg : ∀ t y, y ∈ segment ℝ (stackVertex p w t i) (stackVertex p w t j) ↔
      ∃ μ ∈ Icc (0 : ℝ) 1, y = stackVertex p w t i + (μ * (α + t * β)) • u := fun t y => by
    rw [segment_eq_image', mem_image, hd]
    simp only [mul_smul]
    exact ⟨fun ⟨μ, hμ, h⟩ => ⟨μ, hμ, h.symm⟩, fun ⟨μ, hμ, h⟩ => ⟨μ, hμ, h.symm⟩⟩
  intro x hx y hy θ θ' hθ hθ' hθθ'
  obtain ⟨hx0, hxs⟩ := hx
  obtain ⟨hy0, hys⟩ := hy
  obtain ⟨μ, hμ, hxμ⟩ := (hseg _ _).1 hxs
  obtain ⟨μ', hμ', hyμ'⟩ := (hseg _ _).1 hys
  have h0 : (θ • x + θ' • y) 0 = θ * x 0 + θ' * y 0 := by simp
  have htail : Fin.tail (θ • x + θ' • y) = θ • Fin.tail x + θ' • Fin.tail y := by
    ext k; simp [Fin.tail]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact convex_Icc a b hx0 hy0 hθ hθ' hθθ'
  rw [hseg, htail, h0, hxμ, hyμ']
  set F := α + (θ * x 0 + θ' * y 0) * β with hF
  set N := θ * (μ * (α + x 0 * β)) + θ' * (μ' * (α + y 0 * β)) with hN
  have hfx := hf _ hx0
  have hfy := hf _ hy0
  have hFN : F = θ * (α + x 0 * β) + θ' * (α + y 0 * β) := by
    rw [hF]; linear_combination (-α) * hθθ'
  have hN0 : 0 ≤ N := by
    have := mul_nonneg hθ (mul_nonneg hμ.1 hfx)
    have := mul_nonneg hθ' (mul_nonneg hμ'.1 hfy)
    linarith
  have hNF : N ≤ F := by
    rw [hFN]
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hfx hμ.2) hθ
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hfy hμ'.2) hθ'
    linarith
  have hlin : θ • (stackVertex p w (x 0) i + (μ * (α + x 0 * β)) • u) +
      θ' • (stackVertex p w (y 0) i + (μ' * (α + y 0 * β)) • u) =
      stackVertex p w (θ * x 0 + θ' * y 0) i + N • u := by
    rw [← stackVertex_lineMap p w i hθθ', hN]
    module
  rw [hlin]
  rcases eq_or_lt_of_le (hN0.trans hNF) with hF0 | hF0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [le_antisymm (hNF.trans hF0.symm.le) hN0, zero_mul]
  · refine ⟨N / F, ⟨div_nonneg hN0 hF0.le, (div_le_one hF0).2 hNF⟩, ?_⟩
    rw [div_mul_cancel₀ _ hF0.ne']

/-- **A face whose edge keeps its orientation is the convex hull of its corners.** -/
theorem stackFace_eq_convexHull {p w : ℕ → Fin 2 → ℝ} {a b : ℝ} (hab : a ≤ b) {i j : ℕ}
    {u : Fin 2 → ℝ} {α β : ℝ} (hp : p j - p i = α • u) (hw : w j - w i = β • u)
    (hs : (0 ≤ α + a * β ∧ 0 ≤ α + b * β) ∨ (α + a * β ≤ 0 ∧ α + b * β ≤ 0)) :
    stackFace p w a b i j = convexHull ℝ (stackFaceCorners p w a b i j) := by
  refine (stackFace_subset_convexHull hab i j).antisymm (convexHull_min ?_ ?_)
  · have hseg : ∀ t, ∀ k ∈ ({i, j} : Set ℕ), (Fin.cons t (stackVertex p w t k) : Fin 3 → ℝ) ∈
        ({x | x 0 = t ∧ Fin.tail x ∈ segment ℝ (stackVertex p w t i) (stackVertex p w t j)} :
          Set (Fin 3 → ℝ)) := by
      rintro t k (rfl | rfl)
      · exact ⟨rfl, by simpa using left_mem_segment ℝ _ _⟩
      · exact ⟨rfl, by simpa using right_mem_segment ℝ _ _⟩
    have hA : ∀ t ∈ Icc a b, ∀ k ∈ ({i, j} : Set ℕ),
        (Fin.cons t (stackVertex p w t k) : Fin 3 → ℝ) ∈ stackFace p w a b i j :=
      fun t ht k hk => by
        obtain ⟨h1, h2⟩ := hseg t k hk
        refine ⟨?_, ?_⟩ <;> rw [h1]
        · exact ht
        · exact h2
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    rintro x (rfl | rfl | rfl | rfl)
    · exact hA a ha i (by simp)
    · exact hA a ha j (by simp)
    · exact hA b hb i (by simp)
    · exact hA b hb j (by simp)
  · rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact convex_stackFace hp hw ha hb
    · refine convex_stackFace (u := -u) (α := -α) (β := -β) (by rw [hp, neg_smul_neg])
        (by rw [hw, neg_smul_neg]) (by linarith) (by linarith)

theorem isConvexPolyhedron_stackFace {p w : ℕ → Fin 2 → ℝ} {a b : ℝ} (hab : a ≤ b) {i j : ℕ}
    {u : Fin 2 → ℝ} {α β : ℝ} (hp : p j - p i = α • u) (hw : w j - w i = β • u)
    (hs : (0 ≤ α + a * β ∧ 0 ≤ α + b * β) ∨ (α + a * β ≤ 0 ∧ α + b * β ≤ 0)) :
    TauCeti.IsConvexPolyhedron (stackFace p w a b i j) := by
  rw [stackFace_eq_convexHull hab hp hw hs]
  exact Set.Finite.isConvexPolyhedron_convexHull (by simp [stackFaceCorners])

/-- **Faces of planar edges are polyhedral**: a trapezoid, or two triangles when the edge
degenerates inside the slab. -/
theorem isPolyhedralSet_stackFace {p w : ℕ → Fin 2 → ℝ} (a b : ℝ) {i j : ℕ}
    {u : Fin 2 → ℝ} {α β : ℝ} (hp : p j - p i = α • u) (hw : w j - w i = β • u) :
    IsPolyhedralSet (stackFace p w a b i j) := by
  rcases lt_or_ge b a with hba | hab
  · have : stackFace p w a b i j = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd (hx.1.1.trans hx.1.2) (not_le.2 hba)
    rw [this]
    exact isPolyhedralSet_empty
  set f : ℝ → ℝ := fun t => α + t * β with hf
  by_cases hs : (0 ≤ f a ∧ 0 ≤ f b) ∨ (f a ≤ 0 ∧ f b ≤ 0)
  · exact (isConvexPolyhedron_stackFace hab hp hw hs).isPolyhedralSet
  -- the edge changes orientation at the root `c` of `f`
  have hβ : β ≠ 0 := by
    rintro rfl
    simp only [hf, mul_zero, add_zero] at hs
    rcases le_total 0 α with h | h
    · exact hs (Or.inl ⟨h, h⟩)
    · exact hs (Or.inr ⟨h, h⟩)
  set c := -α / β with hc
  have hfc : α + c * β = 0 := by rw [hc, div_mul_cancel₀ _ hβ]; ring
  have hac : a ≤ c ∧ c ≤ b := by
    simp only [hf, not_or, not_and_or, not_le] at hs
    obtain ⟨h1, h2⟩ := hs
    constructor
    · by_contra h
      push Not at h
      have : ∀ t, f t = (t - c) * β := fun t => by simp only [hf]; linear_combination hfc
      simp only [hf] at this
      rw [this a, this b] at h1 h2
      rcases lt_or_gt_of_ne hβ with hβ' | hβ'
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
    · by_contra h
      push Not at h
      have : ∀ t, f t = (t - c) * β := fun t => by simp only [hf]; linear_combination hfc
      simp only [hf] at this
      rw [this a, this b] at h1 h2
      rcases lt_or_gt_of_ne hβ with hβ' | hβ'
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
  rw [stackFace_union hac.1 hac.2]
  refine IsPolyhedralSet.union (isConvexPolyhedron_stackFace hac.1 hp hw ?_).isPolyhedralSet
    (isConvexPolyhedron_stackFace hac.2 hp hw ?_).isPolyhedralSet
  · rw [hfc]
    rcases le_total 0 (α + a * β) with h | h
    · exact Or.inl ⟨h, le_rfl⟩
    · exact Or.inr ⟨h, le_rfl⟩
  · rw [hfc]
    rcases le_total 0 (α + b * β) with h | h
    · exact Or.inl ⟨le_rfl, h⟩
    · exact Or.inr ⟨le_rfl, h⟩

end Face

/-! ### Capped planar stacks are polyhedral, hence locally conical -/

section Polyhedral

/-- **The side of a planar stack is polyhedral.** -/
theorem IsStackPlanar.isPolyhedralSet_stackSide {n : ℕ} {p w : ℕ → Fin 2 → ℝ}
    (hpl : IsStackPlanar n p w) (a b : ℝ) : IsPolyhedralSet (stackSide n p w a b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : stackSide 0 p w a b = ∅ := by
      ext x
      simp [stackSide, stackPolygon, polygonSet]
    rw [this]
    exact isPolyhedralSet_empty
  rw [stackSide_eq_iUnion_stackFace hn.ne']
  have key : ∀ m ≤ n, IsPolyhedralSet (⋃ i ∈ Finset.range m, stackFace p w a b i (cycSucc n i)) := by
    intro m
    induction m with
    | zero => intro _; simpa using (isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set (Fin 3 → ℝ)))
    | succ m ih =>
      intro hm
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
      obtain ⟨u, α, β, hp, hw⟩ := hpl m (by omega)
      exact (isPolyhedralSet_stackFace a b hp hw).union (ih (by omega))
  exact key n le_rfl

/-- A level copy of a planar PL disk is polyhedral. -/
theorem IsPLBallFilling.isPolyhedralSet_prism {C D : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C D)
    (c : ℝ) : IsPolyhedralSet (FCT.Geometry.prism {c} D) := by
  obtain ⟨-, Φ, -⟩ := h
  obtain ⟨hD, hDc⟩ := Φ.isPolyhedralSet_of_closedDisk
  exact ((PLHomeo.levelPrism c D).symm.isPolyhedralSet hD hDc).1

/-- **A capped planar stack is polyhedral.** -/
theorem isPolyhedralSet_stackSphere {n : ℕ} {p w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n p w)
    (a b : ℝ) {Ca Cb Da Db : Set (Fin 2 → ℝ)} (hDa : IsPLBallFilling 2 Ca Da)
    (hDb : IsPLBallFilling 2 Cb Db) : IsPolyhedralSet (stackSphere n p w a b Da Db) :=
  ((hDa.isPolyhedralSet_prism a).union (hpl.isPolyhedralSet_stackSide a b)).union
    (hDb.isPolyhedralSet_prism b)

/-- **A capped planar stack is conical near each of its points**: inside every small sup-norm
cube about the point it is the cone over its trace on the cube boundary. At the pinch point of a
run this is the cone hypothesis of the box excision (`IsPLBallFilling.boxExcision`). -/
theorem exists_stackSphere_cone {n : ℕ} {p w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n p w)
    (a b : ℝ) {Ca Cb Da Db : Set (Fin 2 → ℝ)} (hDa : IsPLBallFilling 2 Ca Da)
    (hDb : IsPLBallFilling 2 Cb Db) {z : Fin 3 → ℝ} (hz : z ∈ stackSphere n p w a b Da Db) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, stackSphere n p w a b Da Db ∩ closedBall z δ =
      insert z (convexJoin ℝ {z} (stackSphere n p w a b Da Db ∩ sphere z δ)) :=
  (isPolyhedralSet_stackSphere hpl a b hDa hDb).exists_cone_nbhd hz

end Polyhedral

/-! ### Linear maps of the plane -/

section Plane

theorem linearIndependent_pair_of_det {d e : Fin 2 → ℝ} (h : d 0 * e 1 - d 1 * e 0 ≠ 0) :
    LinearIndependent ℝ ![d, e] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  constructor
  · have : s * (d 0 * e 1 - d 1 * e 0) = 0 := by linear_combination e 1 * h0 - e 0 * h1
    exact (mul_eq_zero.1 this).resolve_right h
  · have : t * (d 0 * e 1 - d 1 * e 0) = 0 := by linear_combination d 0 * h1 - d 1 * h0
    exact (mul_eq_zero.1 this).resolve_right h

/-- Two pairs of independent vectors of the plane are related by a linear automorphism. -/
theorem exists_linearEquiv_pair {d e f g : Fin 2 → ℝ} (hde : d 0 * e 1 - d 1 * e 0 ≠ 0)
    (hfg : f 0 * g 1 - f 1 * g 0 ≠ 0) :
    ∃ A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ), A d = f ∧ A e = g := by
  classical
  set b₁ := basisOfPiSpaceOfLinearIndependent (linearIndependent_pair_of_det hde)
  set b₂ := basisOfPiSpaceOfLinearIndependent (linearIndependent_pair_of_det hfg)
  have h₁ : ⇑b₁ = ![d, e] := coe_basisOfPiSpaceOfLinearIndependent _
  have h₂ : ⇑b₂ = ![f, g] := coe_basisOfPiSpaceOfLinearIndependent _
  refine ⟨b₁.equiv b₂ (Equiv.refl _), ?_, ?_⟩
  · have := b₁.equiv_apply 0 b₂ (Equiv.refl _)
    rw [h₁, h₂] at this
    simpa using this
  · have := b₁.equiv_apply 1 b₂ (Equiv.refl _)
    rw [h₁, h₂] at this
    simpa using this

/-- Dependent plane vectors are proportional. -/
theorem exists_eq_smul_of_det_eq_zero {d e : Fin 2 → ℝ} (hd : d ≠ 0)
    (h : d 0 * e 1 - d 1 * e 0 = 0) : ∃ r : ℝ, e = r • d := by
  by_cases h0 : d 0 = 0
  · have h1 : d 1 ≠ 0 := fun h1 => hd (by ext j; fin_cases j <;> simp [h0, h1])
    refine ⟨e 1 / d 1, ?_⟩
    have he0 : e 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h1
    ext j; fin_cases j
    · simp [he0, h0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨e 0 / d 0, ?_⟩
    ext j; fin_cases j
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

end Plane

/-! ### The normal form of a run -/

section Normal

/-- The plane chart `y ↦ A (y - q)` of the normal form. -/
noncomputable def runChart (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (q : Fin 2 → ℝ) :
    (Fin 2 → ℝ) ≃ᴬ[ℝ] (Fin 2 → ℝ) :=
  (ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (-q)).trans
    A.toContinuousLinearEquiv.toContinuousAffineEquiv

theorem runChart_apply (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (q y : Fin 2 → ℝ) :
    runChart A q y = A (y - q) := by
  change A (-q + y) = A (y - q)
  rw [neg_add_eq_sub]

/-- `(t, y) ↦ (c t, A y)`. -/
noncomputable def levelLinearEquiv (c : ℝ) (hc : c ≠ 0) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  ((prismCLE 2).symm.toLinearEquiv.trans
    ((LinearEquiv.smulOfNeZero ℝ ℝ c hc).prodCongr A)).trans (prismCLE 2).toLinearEquiv

/-- The space chart `(t, y) ↦ (c (t - a), A (y - q))` of the normal form. -/
noncomputable def runChart3 (c : ℝ) (hc : c ≠ 0) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (a : ℝ)
    (q : Fin 2 → ℝ) : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
  (ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-(Fin.cons a q : Fin 3 → ℝ))).trans
    (levelLinearEquiv c hc A).toContinuousLinearEquiv.toContinuousAffineEquiv

theorem runChart3_apply_zero {c : ℝ} (hc : c ≠ 0) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (a : ℝ)
    (q : Fin 2 → ℝ) (x : Fin 3 → ℝ) : runChart3 c hc A a q x 0 = c * (x 0 - a) := by
  change levelLinearEquiv c hc A (-(Fin.cons a q : Fin 3 → ℝ) + x) 0 = _
  simp [levelLinearEquiv, sub_eq_neg_add]

theorem tail_runChart3 {c : ℝ} (hc : c ≠ 0) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (a : ℝ)
    (q : Fin 2 → ℝ) (x : Fin 3 → ℝ) :
    Fin.tail (runChart3 c hc A a q x) = runChart A q (Fin.tail x) := by
  rw [runChart_apply]
  change Fin.tail (levelLinearEquiv c hc A (-(Fin.cons a q : Fin 3 → ℝ) + x)) = _
  simp only [levelLinearEquiv, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    prismCLE_symm_apply, LinearEquiv.prodCongr_apply, prismCLE_apply, Fin.tail_cons]
  congr 1
  ext j
  simp [Fin.tail, sub_eq_neg_add]

/-- The base points of the normal form. -/
noncomputable def runBase (P w : ℕ → Fin 2 → ℝ) (a : ℝ) (q : Fin 2 → ℝ)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (i : ℕ) : Fin 2 → ℝ :=
  A (stackVertex P w a i - q)

/-- The velocities of the normal form. -/
noncomputable def runDir (w : ℕ → Fin 2 → ℝ) (c : ℝ) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
    (i : ℕ) : Fin 2 → ℝ :=
  c⁻¹ • A (w i)

theorem stackVertex_run (P w : ℕ → Fin 2 → ℝ) (a : ℝ) (q : Fin 2 → ℝ)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (c τ : ℝ) (i : ℕ) :
    stackVertex (runBase P w a q A) (runDir w c A) τ i =
      runChart A q (stackVertex P w (a + τ / c) i) := by
  rw [runChart_apply, stackVertex, runBase, runDir, stackVertex, stackVertex,
    show P i + (a + τ / c) • w i - q = (P i + a • w i - q) + (τ / c) • w i by module, map_add,
    map_smul, smul_smul, div_eq_mul_inv]

theorem stackPolygon_run (m : ℕ) (P w : ℕ → Fin 2 → ℝ) (a : ℝ) (q : Fin 2 → ℝ)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (c τ : ℝ) :
    stackPolygon m (runBase P w a q A) (runDir w c A) τ =
      (stackPolygon m P w (a + τ / c)).map (runChart A q) := by
  simp only [stackPolygon, List.map_map]
  exact List.map_congr_left fun i _ => stackVertex_run P w a q A c τ i

theorem polygonSet_map_runChart (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (q : Fin 2 → ℝ)
    (l : List (Fin 2 → ℝ)) :
    polygonSet (l.map (runChart A q)) = runChart A q '' polygonSet l :=
  polygonSet_map (runChart A q).toAffineEquiv.toAffineMap l

theorem IsSimplePolygon.map_runChart {l : List (Fin 2 → ℝ)} (hl : IsSimplePolygon l)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (q : Fin 2 → ℝ) :
    IsSimplePolygon (l.map (runChart A q)) :=
  hl.map_of_injOn (runChart A q).toAffineEquiv.toAffineMap
    (runChart A q).injective.injOn

theorem IsStackPlanar.run {n : ℕ} {P w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w) (a : ℝ)
    (q : Fin 2 → ℝ) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (c : ℝ) :
    IsStackPlanar n (runBase P w a q A) (runDir w c A) := by
  intro i hi
  obtain ⟨u, α, β, hp, hw⟩ := hpl i hi
  refine ⟨A u, α + a * β, c⁻¹ * β, ?_, ?_⟩
  · rw [runBase, runBase, ← map_sub, sub_sub_sub_cancel_right, stackVertex_sub, hp, hw,
      smul_smul, ← add_smul, map_smul]
  · rw [runDir, runDir, ← smul_sub, ← map_sub, hw, map_smul, smul_smul]

/-- **The capped stack in the normal-form coordinates.** -/
theorem stackSphere_eq_preimage_run {c : ℝ} (hc : 0 < c) (n : ℕ) (P w : ℕ → Fin 2 → ℝ)
    (a s : ℝ) (q : Fin 2 → ℝ) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (D Ds : Set (Fin 2 → ℝ)) :
    stackSphere n P w a s D Ds = runChart3 c hc.ne' A a q ⁻¹'
      stackSphere n (runBase P w a q A) (runDir w c A) 0 (c * (s - a)) (runChart A q '' D)
        (runChart A q '' Ds) := by
  ext x
  have h1 : c * (x 0 - a) = 0 ↔ x 0 = a := by
    rw [mul_eq_zero, sub_eq_zero]
    exact ⟨fun h => h.resolve_left hc.ne', Or.inr⟩
  have h2 : c * (x 0 - a) ∈ Icc 0 (c * (s - a)) ↔ x 0 ∈ Icc a s := by
    simp only [mem_Icc]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have h3 : c * (x 0 - a) = c * (s - a) ↔ x 0 = s := by
    rw [mul_right_inj' hc.ne', sub_left_inj]
  have h4 : a + c * (x 0 - a) / c = x 0 := by field_simp; ring
  simp only [stackSphere, stackSide, mem_union, mem_preimage, mem_prism, mem_singleton_iff,
    mem_ofPred_eq, runChart3_apply_zero, tail_runChart3, h1, h2, h3, stackPolygon_run, h4,
    polygonSet_map_runChart, (runChart A q).injective.mem_set_image]

/-- **The normal form of the thin filling of a run** (named Prop): `StackRunThinFilling` with the
bottom at height `0`, the run at the origin, the two bottom edges at the origin in the closed
upper and lower cones `4 |y₀| ≤ ±y₁`, and all velocities small (`4 ‖wᵢ‖ ≤ 1`). These are the
hypotheses of the walled stack (`exists_walledStack_filling`). It implies `StackRunThinFilling`
(`stackRunThinFilling_of_normal`); it is a statement about planar stacks only. -/
def StackRunThinFillingNormal : Prop :=
  ∀ (n k : ℕ) (P w : ℕ → Fin 2 → ℝ) (b : ℝ), k < n → 0 < b → IsStackPlanar n P w →
    (∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t)) →
    (∀ i, k ≤ i → i < n → P i = 0) →
    IsSimplePolygon (stackPolygon (k + 1) P w 0) →
    4 * |P (k - 1) 0| ≤ P (k - 1) 1 → 4 * |P 0 0| ≤ -P 0 1 → (∀ i < n, 4 * ‖w i‖ ≤ 1) →
    ∃ s ∈ Ioc 0 b, ∀ D Ds : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D →
      IsPLBallFilling 2 (polygonSet (stackPolygon n P w s)) Ds →
      ∃ B, IsPLBallFilling 3 (stackSphere n P w 0 s D Ds) B

/-- **The two bottom edges at the pinch of a simple merged polygon do not point the same way.** -/
theorem IsSimplePolygon.ne_smul_of_merged {k : ℕ} {v : ℕ → Fin 2 → ℝ}
    (hM : IsSimplePolygon ((List.range (k + 1)).map v)) {μ : ℝ} (hμ : 0 < μ) :
    v 0 - v k ≠ μ • (v (k - 1) - v k) := by
  intro heq
  have hk3 : 3 ≤ k + 1 := by simpa using hM.three_le_length
  have hinj : ∀ i < k + 1, ∀ j < k + 1, v i = v j → i = j := fun i hi j hj h =>
    List.inj_on_of_nodup_map hM.nodup (List.mem_range.2 hi) (List.mem_range.2 hj) h
  set q := v k
  set d := v (k - 1) - q with hd
  have hd0 : d ≠ 0 := fun h =>
    absurd (hinj (k - 1) (by omega) k (by omega) (sub_eq_zero.1 h)) (by omega)
  have he₁ : (v (k - 1), q) ∈ cycleEdges ((List.range (k + 1)).map v) :=
    (mem_cycleEdges_map_range (by omega)).2 ⟨k - 1, by omega, by
      rw [show cycSucc (k + 1) (k - 1) = k by unfold cycSucc; split_ifs <;> omega]⟩
  have he₂ : (q, v 0) ∈ cycleEdges ((List.range (k + 1)).map v) :=
    (mem_cycleEdges_map_range (by omega)).2 ⟨k, by omega, by simp [cycSucc, q]⟩
  have hne : (v (k - 1), q) ≠ (q, v 0) := fun h => hd0 (by
    rw [hd, (Prod.mk.inj h).1, sub_self])
  set ε := min 1 μ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by have := min_le_left 1 μ; linarith
  have hεμ : ε ≤ μ / 2 := by have := min_le_right 1 μ; linarith
  have hy₁ : q + ε • d ∈ segment ℝ (v (k - 1)) q := by
    rw [segment_symm, segment_eq_image']
    exact ⟨ε, ⟨hε0.le, by linarith⟩, rfl⟩
  have hy₂ : q + ε • d ∈ segment ℝ q (v 0) := by
    rw [segment_eq_image', heq]
    refine ⟨ε / μ, ⟨by positivity, (div_le_one hμ).2 (by linarith)⟩, ?_⟩
    simp only
    rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
  have := (hM.segment_inter_subset _ he₁ _ he₂ hne ⟨hy₁, hy₂⟩).1
  rcases this with h | h
  · have : (ε - 1) • d = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      simp only at h
      rw [hd] at h ⊢
      linear_combination (norm := module) h
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact hd0 h'
  · have : ε • d = 0 := by simpa using h
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact hd0 h'

/-- **Reduction to the normal form.** A linear automorphism of the plane puts the two bottom edges
at the pinch into the closed upper and lower cones, a translation puts the pinch at the origin and
the bottom at height `0`, and a linear rescaling of time makes the velocities small. -/
theorem stackRunThinFilling_of_normal (h : StackRunThinFillingNormal) : StackRunThinFilling := by
  intro n k P w a b hkn hab hpl hsimple hrun hmerged
  have hk3 : 3 ≤ k + 1 := by simpa [stackPolygon] using hmerged.three_le_length
  have hinj : ∀ i < k + 1, ∀ j < k + 1, stackVertex P w a i = stackVertex P w a j → i = j :=
    fun i hi j hj h =>
      List.inj_on_of_nodup_map hmerged.nodup (List.mem_range.2 hi) (List.mem_range.2 hj) h
  set q := stackVertex P w a k with hq
  set d₁ := stackVertex P w a (k - 1) - q with hd₁
  set d₂ := stackVertex P w a 0 - q with hd₂
  have hd₁0 : d₁ ≠ 0 := fun h =>
    absurd (hinj (k - 1) (by omega) k (by omega) (sub_eq_zero.1 h)) (by omega)
  have hd₂0 : d₂ ≠ 0 := fun h =>
    absurd (hinj 0 (by omega) k (by omega) (sub_eq_zero.1 h)) (by omega)
  have hpos : ∀ μ : ℝ, 0 < μ → d₂ ≠ μ • d₁ := fun μ hμ =>
    IsSimplePolygon.ne_smul_of_merged (v := stackVertex P w a) hmerged hμ
  -- the linear automorphism
  obtain ⟨A, hA₁, hA₂⟩ : ∃ A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      A d₁ = ![1 / 4, 1] ∧ 4 * |A d₂ 0| ≤ -A d₂ 1 := by
    by_cases hdet : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 = 0
    · obtain ⟨r, hr⟩ := exists_eq_smul_of_det_eq_zero hd₁0 hdet
      have hr0 : r < 0 := by
        rcases lt_trichotomy r 0 with h | h | h
        · exact h
        · exact absurd (by rw [hr, h, zero_smul]) hd₂0
        · exact absurd hr (hpos r h)
      have hrot : d₁ 0 * d₁ 0 - d₁ 1 * -d₁ 1 ≠ 0 := by
        intro h0
        apply hd₁0
        have h00 : d₁ 0 = 0 := mul_self_eq_zero.1 (by
          nlinarith [mul_self_nonneg (d₁ 0), mul_self_nonneg (d₁ 1)])
        have h11 : d₁ 1 = 0 := mul_self_eq_zero.1 (by
          nlinarith [mul_self_nonneg (d₁ 0), mul_self_nonneg (d₁ 1)])
        ext j; fin_cases j <;> simp [h00, h11]
      obtain ⟨A, h1, -⟩ := exists_linearEquiv_pair (e := ![-d₁ 1, d₁ 0]) (f := ![1 / 4, 1])
        (g := ![1 / 4, -1]) (by simpa using hrot) (by norm_num)
      refine ⟨A, h1, ?_⟩
      rw [hr, map_smul, h1]
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one,
        abs_mul, abs_of_neg hr0]
      norm_num
      linarith
    · obtain ⟨A, h1, h2⟩ := exists_linearEquiv_pair (f := ![1 / 4, 1]) (g := ![1 / 4, -1]) hdet
        (by norm_num)
      refine ⟨A, h1, ?_⟩
      rw [h2]
      norm_num
  -- the time scale
  set c := 4 * (1 + ∑ i ∈ Finset.range n, ‖A (w i)‖) with hc
  have hc0 : 0 < c := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) => norm_nonneg (A (w i))
    positivity
  have hcd : ∀ τ, c * (a + τ / c - a) = τ := fun τ => by field_simp; ring
  obtain ⟨s', hs', hfill⟩ := h n k (runBase P w a q A) (runDir w c A) (c * (b - a)) hkn
    (mul_pos hc0 (by linarith)) (hpl.run a q A c)
    (fun t ht => by
      rw [stackPolygon_run]
      refine (hsimple _ ⟨?_, ?_⟩).map_runChart A q
      · have := div_pos ht.1 hc0
        linarith
      · have := (div_le_iff₀ hc0).2 (ht.2.trans_eq (mul_comm _ _))
        linarith)
    (fun i hki hin => by rw [runBase, ← hrun i hki hin, sub_self, map_zero])
    (by rw [stackPolygon_run, zero_div, add_zero]; exact hmerged.map_runChart A q)
    (by
      rw [runBase, hA₁]
      norm_num)
    (by rw [runBase]; exact hA₂)
    (fun i hi => by
      have hle : ‖A (w i)‖ ≤ ∑ j ∈ Finset.range n, ‖A (w j)‖ :=
        Finset.single_le_sum (f := fun j => ‖A (w j)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 hi)
      rw [runDir, norm_smul, norm_inv, Real.norm_of_nonneg hc0.le,
        show 4 * (c⁻¹ * ‖A (w i)‖) = (4 * ‖A (w i)‖) / c by field_simp]
      exact (div_le_one hc0).2 (by linarith))
  refine ⟨a + s' / c, ⟨by have := div_pos hs'.1 hc0; linarith, ?_⟩, fun D Ds hD hDs => ?_⟩
  · have := (div_le_iff₀ hc0).2 (hs'.2.trans_eq (mul_comm _ _))
    linarith
  obtain ⟨B, hB⟩ := hfill (runChart A q '' D) (runChart A q '' Ds)
    (by
      rw [stackPolygon_run, zero_div, add_zero, polygonSet_map_runChart]
      exact hD.image (runChart A q))
    (by
      rw [stackPolygon_run, polygonSet_map_runChart]
      exact hDs.image (runChart A q))
  refine ⟨(runChart3 c hc0.ne' A a q).symm '' B, ?_⟩
  have hS : (runChart3 c hc0.ne' A a q).symm '' stackSphere n (runBase P w a q A)
      (runDir w c A) 0 s' (runChart A q '' D) (runChart A q '' Ds) =
      stackSphere n P w a (a + s' / c) D Ds := by
    rw [ContinuousAffineEquiv.image_symm,
      stackSphere_eq_preimage_run hc0 n P w a (a + s' / c) q A D Ds, hcd]
  rw [← hS]
  exact hB.image _

end Normal

/-! ### Vertical segments through a capped stack -/

section Vertical

/-- **Near an inner point of a cap, a filling lies on one side of the cap's level.** Let `B`
fill `S`, let `S` be, near `x = (c, y)`, the level disk `{c} × D` (with `y` inside `D`), the rest
`T` of `S` being closed and missing `x`. Then some small ball about `x` has its upper half in the
interior of `B` and its lower half outside `B`, or the other way round. -/
theorem IsPLBallFilling.exists_ball_sides {S B T : Set (Fin 3 → ℝ)} {D : Set (Fin 2 → ℝ)}
    (h : IsPLBallFilling 3 S B) {c : ℝ} {y : Fin 2 → ℝ}
    (hS : S ⊆ FCT.Geometry.prism {c} D ∪ T) (hDS : FCT.Geometry.prism {c} D ⊆ S)
    (hT : IsClosed T) (hxT : (Fin.cons c y : Fin 3 → ℝ) ∉ T) (hy : y ∈ interior D) :
    ∃ ε > 0, ((∀ z ∈ ball (Fin.cons c y : Fin 3 → ℝ) ε, c < z 0 → z ∈ interior B) ∧
        (∀ z ∈ ball (Fin.cons c y : Fin 3 → ℝ) ε, z 0 < c → z ∉ B)) ∨
      ((∀ z ∈ ball (Fin.cons c y : Fin 3 → ℝ) ε, z 0 < c → z ∈ interior B) ∧
        (∀ z ∈ ball (Fin.cons c y : Fin 3 → ℝ) ε, c < z 0 → z ∉ B)) := by
  set x : Fin 3 → ℝ := Fin.cons c y with hx
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hT.isOpen_compl x hxT
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  refine ⟨ε, hε0, ?_⟩
  set U := ball x ε
  set Up := U ∩ {z | c < z 0}
  set Um := U ∩ {z | z 0 < c}
  have hpconv : Convex ℝ Up := (convex_ball x ε).inter (convex_halfSpace_gt
    (f := fun z : Fin 3 → ℝ => z 0) (by constructor <;> intros <;> simp) c)
  have hmconv : Convex ℝ Um := (convex_ball x ε).inter (convex_halfSpace_lt
    (f := fun z : Fin 3 → ℝ => z 0) (by constructor <;> intros <;> simp) c)
  have hUT : ∀ z ∈ U, z ∉ T := fun z hz => h₁ (ball_subset_ball (min_le_left _ _) hz)
  have hmiss : ∀ z ∈ U, z 0 ≠ c → z ∉ S := fun z hz hzc hzS => by
    rcases hS hzS with hz' | hz'
    · exact hzc hz'.1
    · exact hUT z hz hz'
  have hxS : x ∈ S := hDS ⟨by simp [hx], by simpa [hx] using interior_subset hy⟩
  have hcover : U ⊆ Up ∪ Um ∪ S := fun z hz => by
    rcases lt_trichotomy (z 0) c with h' | h' | h'
    · exact Or.inl (Or.inr ⟨hz, h'⟩)
    · refine Or.inr (hDS ⟨h', interior_subset (h₂ ?_)⟩)
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have : Fin.tail z - y = Fin.tail (z - x) := by
        ext j; simp [hx, Fin.tail]
      rw [this]
      exact (norm_tail_le _).trans_lt (hz.trans_le (min_le_right _ _))
    · exact Or.inl (Or.inl ⟨hz, h'⟩)
  rcases h.local_sides isOpen_ball (mem_ball_self hε0) hxS hcover hpconv.isPreconnected
    hmconv.isPreconnected (fun z hz => hmiss z hz.1 (ne_of_gt hz.2))
    (fun z hz => hmiss z hz.1 (ne_of_lt hz.2)) with ⟨hp, hm⟩ | ⟨hm, hp⟩
  · exact Or.inl ⟨fun z hz hzc => hp ⟨hz, hzc⟩, fun z hz hzc => hm ⟨hz, hzc⟩⟩
  · exact Or.inr ⟨fun z hz hzc => hm ⟨hz, hzc⟩, fun z hz hzc => hp ⟨hz, hzc⟩⟩

theorem mem_ball_cons_iff {c t : ℝ} {y : Fin 2 → ℝ} {ε : ℝ} :
    (Fin.cons t y : Fin 3 → ℝ) ∈ ball (Fin.cons c y : Fin 3 → ℝ) ε ↔ |t - c| < ε ∧ 0 < ε := by
  rw [mem_ball, dist_eq_norm]
  have : (Fin.cons t y : Fin 3 → ℝ) - Fin.cons c y = Fin.cons (t - c) 0 := by
    ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [this]
  constructor
  · intro h
    refine ⟨?_, (norm_nonneg _).trans_lt h⟩
    have := norm_le_pi_norm (Fin.cons (t - c) 0 : Fin 3 → ℝ) 0
    simp only [Fin.cons_zero, Real.norm_eq_abs] at this
    linarith
  · rintro ⟨h, hε⟩
    refine (pi_norm_lt_iff hε).2 fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h
    · simpa using hε

/-- **A vertical segment through a capped stack meets both caps or neither.** Let a planar stack
over `[a, b]`, capped by the fillings `Da`, `Db` of its end polygons, bound a ball, and let the
point `y` of the plane lie on no level polygon. Then `y` lies in the bottom filling if and only if
it lies in the top filling: the open vertical segment over `y` misses the sphere, so it lies
inside or outside the ball, and near a cap the ball lies on one side of it. This compares the
sides of a level polygon at the two ends of a slab (the side consistency of the box cut). -/
theorem IsPLBallFilling.mem_iff_mem_of_stackSphere {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {a b : ℝ}
    (hab : a < b) (hpl : IsStackPlanar n P w) {Da Db : Set (Fin 2 → ℝ)} {B : Set (Fin 3 → ℝ)}
    (hDa : IsPLBallFilling 2 (polygonSet (stackPolygon n P w a)) Da)
    (hDb : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Db)
    (hB : IsPLBallFilling 3 (stackSphere n P w a b Da Db) B) {y : Fin 2 → ℝ}
    (hy : ∀ t ∈ Icc a b, y ∉ polygonSet (stackPolygon n P w t)) : y ∈ Da ↔ y ∈ Db := by
  set S := stackSphere n P w a b Da Db with hSdef
  set f : ℝ → Fin 3 → ℝ := fun t => Fin.cons t y with hf
  have hfc : Continuous f := by
    have : f = fun t => prismCLE 2 (t, y) := rfl
    rw [this]
    exact (prismCLE 2).continuous.comp (continuous_id.prodMk continuous_const)
  have hf0 : ∀ t, f t 0 = t := fun t => rfl
  have hft : ∀ t, Fin.tail (f t) = y := fun t => Fin.tail_cons _ _
  have hside : ∀ t ∈ Icc a b, f t ∉ stackSide n P w a b := fun t ht h => by
    have := h.2
    rw [hf0, hft] at this
    exact hy t ht this
  have hmemS : ∀ t ∈ Icc a b, f t ∈ S ↔ (t = a ∧ y ∈ Da) ∨ (t = b ∧ y ∈ Db) := fun t ht => by
    simp only [hSdef, stackSphere, mem_union, mem_prism, mem_singleton_iff, hf0, hft]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact absurd h (hside t ht)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hV : ∀ t ∈ Ioo a b, f t ∉ S := fun t ht h => by
    rcases (hmemS t (Ioo_subset_Icc_self ht)).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact lt_irrefl _ ht.1
    · exact lt_irrefl _ ht.2
  have hdich := hB.subset_or_subset (isPreconnected_Ioo.image f hfc.continuousOn)
    (by rintro _ ⟨t, ht, rfl⟩; exact hV t ht)
  have hSa : ∀ x ∈ S, a ≤ x 0 := by
    rintro x ((hx | hx) | hx)
    · exact (mem_singleton_iff.1 hx.1).ge
    · exact hx.1.1
    · rw [mem_singleton_iff.1 hx.1]; exact hab.le
  have hSb : ∀ x ∈ S, x 0 ≤ b := by
    rintro x ((hx | hx) | hx)
    · rw [mem_singleton_iff.1 hx.1]; exact hab.le
    · exact hx.1.2
    · exact (mem_singleton_iff.1 hx.1).le
  have hBa := hB.ge_of_forall_ge hSa
  have hBb := hB.le_of_forall_le hSb
  have hsideC : IsClosed (stackSide n P w a b) := (hpl.isPolyhedralSet_stackSide a b).isClosed
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  -- the closure of the open segment
  have hcl : f '' Ioo a b ⊆ interior B → f a ∈ B ∧ f b ∈ B := fun h => by
    have hsub : closure (f '' Ioo a b) ⊆ B :=
      closure_minimal (h.trans interior_subset) hB.isClosed
    have himg := image_closure_subset_closure_image (s := Ioo a b) hfc
    rw [closure_Ioo hab.ne] at himg
    exact ⟨hsub (himg ⟨a, haI, rfl⟩), hsub (himg ⟨b, hbI, rfl⟩)⟩
  have hin : ∀ t ∈ Ioo a b, f t ∈ interior B → f '' Ioo a b ⊆ interior B := fun t ht hti => by
    rcases hdich with h | h
    · exact h
    · exact absurd (interior_subset hti) (h ⟨t, ht, rfl⟩)
  constructor
  · intro hya
    have hyint : y ∈ interior Da := by
      rw [hDa.interior_eq]
      exact ⟨hya, hy a haI⟩
    obtain ⟨ε, hε, hsides⟩ := hB.exists_ball_sides (T := stackSide n P w a b ∪
      FCT.Geometry.prism {b} Db) (D := Da) (c := a) (fun x hx => by
        rcases hx with (hx | hx) | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx))
      (fun x hx => Or.inl (Or.inl hx)) (hsideC.union (hDb.isPolyhedralSet_prism b).isClosed)
      (by
        rintro (h | h)
        · exact hside a haI h
        · exact hab.ne (mem_singleton_iff.1 h.1)) hyint
    have hball : ∀ t, |t - a| < ε → f t ∈ ball (Fin.cons a y : Fin 3 → ℝ) ε := fun t ht =>
      mem_ball_cons_iff.2 ⟨ht, hε⟩
    rcases hsides with ⟨hp, -⟩ | ⟨hm, -⟩
    · set t := a + min ε (b - a) / 2 with htd
      have h1 : 0 < min ε (b - a) := lt_min hε (by linarith)
      have h2 := min_le_left ε (b - a)
      have h3 := min_le_right ε (b - a)
      have ht : t ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hti := hp (f t) (hball t (by rw [abs_lt]; constructor <;> linarith))
        (by rw [hf0]; linarith)
      have hfb := (hcl (hin t ht hti)).2
      rcases (hmemS b hbI).1 (hB.mem_of_le hBb hfb (hf0 b)) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hab.ne'
      · exact h
    · have hti := hm (f (a - ε / 2)) (hball _ (by rw [abs_lt]; constructor <;> linarith))
        (by rw [hf0]; linarith)
      have := hBa _ (interior_subset hti)
      rw [hf0] at this
      linarith
  · intro hyb
    have hyint : y ∈ interior Db := by
      rw [hDb.interior_eq]
      exact ⟨hyb, hy b hbI⟩
    obtain ⟨ε, hε, hsides⟩ := hB.exists_ball_sides (T := FCT.Geometry.prism {a} Da ∪
      stackSide n P w a b) (D := Db) (c := b) (fun x hx => by
        rcases hx with (hx | hx) | hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
        · exact Or.inl hx)
      (fun x hx => Or.inr hx) ((hDa.isPolyhedralSet_prism a).isClosed.union hsideC)
      (by
        rintro (h | h)
        · exact hab.ne' (mem_singleton_iff.1 h.1)
        · exact hside b hbI h) hyint
    have hball : ∀ t, |t - b| < ε → f t ∈ ball (Fin.cons b y : Fin 3 → ℝ) ε := fun t ht =>
      mem_ball_cons_iff.2 ⟨ht, hε⟩
    rcases hsides with ⟨hp, -⟩ | ⟨hm, -⟩
    · have hti := hp (f (b + ε / 2)) (hball _ (by rw [abs_lt]; constructor <;> linarith))
        (by rw [hf0]; linarith)
      have := hBb _ (interior_subset hti)
      rw [hf0] at this
      linarith
    · set t := b - min ε (b - a) / 2 with htd
      have h1 : 0 < min ε (b - a) := lt_min hε (by linarith)
      have h2 := min_le_left ε (b - a)
      have h3 := min_le_right ε (b - a)
      have ht : t ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hti := hm (f t) (hball t (by rw [abs_lt]; constructor <;> linarith))
        (by rw [hf0]; linarith)
      have hfa := (hcl (hin t ht hti)).1
      rcases (hmemS a haI).1 (hB.mem_of_ge hBa hfa (hf0 a)) with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hab.ne

end Vertical

end FCT.Geometry
