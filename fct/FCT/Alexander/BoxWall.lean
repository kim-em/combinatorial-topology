module

public import FCT.Alexander.BoxCut

/-!
# The walled stack of a box cut

Part of the box-cut plan for the pinched thin fillings of the saddle case of the native Alexander
theorem (`StackPinchThinFilling`, `FCT.Alexander.BoxCut`). Let a planar stack be pinched at the
origin: its bottom vertices `k, …, n - 1` sit at `0`, the bottom polygon with that run merged to
one vertex is simple, and the two bottom edges at the origin lie in the open upper and lower cones.
Cut the small box `[-δ, δ]²` out of every level and close each level polygon up along the left half
of the box boundary. The result is again a stack, the **walled stack**, and it bounds a ball.

* **Replacing a sub-path of a simple polygon** (`IsSimplePolygon.wallReplace`): cut two edges of a
  simple polygon at interior points `x`, `x'` and join them by a new path that meets the remaining
  outer path only at `x`, `x'`; the result is simple.
* **The walled stack** (`wallBase`, `wallDir`, `stackPolygon_wall`): outer vertices, a crossing
  point on the top side `y₁ = δ`, the two left corners, a crossing point on the bottom side
  `y₁ = -δ`; the crossing points slide along the sides. It is planar (`IsStackPlanar.wall`).
* **Simplicity at every height of the slab** (`exists_wall_isSimplePolygon`), from the wall path
  (`wallPath_facts`) and the outer path meeting the box only in the crossing points
  (`outerPath_inter_box`); including the bottom, where the merged polygon is used. The box
  geometry at each height is recorded in `IsWallBox` (`exists_wallBox`).
* **The walled stack bounds a ball** (`exists_walledStack_filling`, by `exists_stack_filling`).
* **One loop of a stack pinched in several runs** (`IsLoopWallBox`, `exists_loopWallBox`,
  `exists_loopWalledStack_filling`): the same, when only the two bottom vertices `k` and `n - 1`
  next to the loop `0, …, k - 1` sit at the origin; the vertices `k + 1, …, n - 2` are arbitrary.

Own proofs; the picture is that of Hatcher, *Notes on Basic 3-Manifold Topology*, proof of
Theorem 1.1. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology
namespace FCT.Geometry
section Wall
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `x ∈ [p, c]` and `c ∈ [p, x]`, then `x = c`. -/
theorem eq_of_mem_segment_of_mem_segment {p c x : E} (hx : x ∈ segment ℝ p c)
    (hc : c ∈ segment ℝ p x) : x = c := by
  rw [segment_eq_image_lineMap] at hx hc
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨u, hu, hcu⟩ := hc
  simp only [AffineMap.lineMap_apply_module] at hcu ⊢
  have h : (1 - u * s) • (c - p) = 0 := by
    have : c - p = (u * s) • (c - p) := by
      calc c - p = ((1 - u) • p + u • ((1 - s) • p + s • c)) - p := by rw [hcu]
        _ = (u * s) • (c - p) := by module
    rw [sub_smul, one_smul, ← this, sub_self]
  rcases smul_eq_zero.1 h with h1 | h1
  · have : s = 1 := by nlinarith [hs.1, hs.2, hu.1, hu.2]
    rw [this]; module
  · rw [sub_eq_zero] at h1
    rw [h1]; module

/-- The vertices of a path lie on it. -/
theorem mem_pathSet_of_mem : ∀ {l : List E} {y : E}, y ∈ l → y ∈ pathSet l
  | [], _, h => by simp at h
  | [p], y, h => by simpa using h
  | p :: q :: l, y, h => by
    rw [pathSet_cons_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (mem_pathSet_of_mem h)

omit [AddCommGroup E] [Module ℝ E] in
/-- A path starting with `x` has an edge at `x`. -/
theorem exists_mem_pathEdges_head (x : E) {l : List E} (hl : l ≠ []) :
    ∃ z, (x, z) ∈ pathEdges (x :: l) := by
  obtain ⟨z, m, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨z, by simp⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- A path ending with `x` has an edge at `x`. -/
theorem exists_mem_pathEdges_last {l : List E} (hl : l ≠ []) (x : E) :
    ∃ z, (z, x) ∈ pathEdges (l ++ [x]) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, z, rfl⟩
  · exact absurd rfl hl
  refine ⟨z, ?_⟩
  rw [List.concat_eq_append, List.append_assoc, List.singleton_append, pathEdges_append_cons]
  simp

/-- **Replacing a chain of a simple polygon by a wall.** Let `f₀, …, f₁, C` be a simple polygon,
with `C` running from `c₀` to `c₁`. Cut its two edges `[f₁, c₀]` and `[c₁, f₀]` at points `x`,
`x'` (not vertices), drop the chain `C` and close the outer path `x', f₀, …, f₁, x` up by a
simple path `x, W, x'` meeting the outer path only in `x` and `x'`. The result is simple. This is
the walled polygon of a box cut: the outer part of a level polygon, closed up along the box. -/
theorem IsSimplePolygon.wallReplace {f₀ f₁ c₀ c₁ x x' : E} {G C C₀ C₁ W : List E}
    (h : IsSimplePolygon (f₀ :: (G ++ f₁ :: C))) (hC₀ : C = c₀ :: C₀) (hC₁ : C = C₁ ++ [c₁])
    (hx : x ∈ segment ℝ f₁ c₀) (hxf : x ≠ f₁) (hxc : x ≠ c₀)
    (hx' : x' ∈ segment ℝ c₁ f₀) (hx'c : x' ≠ c₁) (hx'f : x' ≠ f₀)
    (hWnd : (x :: (W ++ [x'])).Nodup)
    (hW : ∀ e ∈ pathEdges (x :: (W ++ [x'])), ∀ f ∈ pathEdges (x :: (W ++ [x'])), e ≠ f →
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2})
    (hmeet : pathSet (x :: (W ++ [x'])) ∩ pathSet (x' :: f₀ :: (G ++ [f₁, x])) ⊆ {x, x'}) :
    IsSimplePolygon (f₀ :: (G ++ f₁ :: x :: (W ++ [x']))) := by
  classical
  set F : List E := f₀ :: (G ++ [f₁]) with hF
  have hPi : f₀ :: (G ++ f₁ :: C) = F ++ C := by simp [hF]
  have hnd := h.nodup
  rw [hPi] at hnd
  have hFnd : F.Nodup := hnd.sublist (List.sublist_append_left _ _)
  have hFC : ∀ y ∈ F, y ∉ C := fun y hy hyC => (List.nodup_append.1 hnd).2.2 y hy y hyC rfl
  have hf₁F : f₁ ∈ F := by simp [hF]
  have hf₀F : f₀ ∈ F := by simp [hF]
  have hc₀C : c₀ ∈ C := by simp [hC₀]
  have hc₁C : c₁ ∈ C := by simp [hC₁]
  -- edges of the polygon
  have hcyc : cycleEdges (f₀ :: (G ++ f₁ :: C)) =
      pathEdges (f₀ :: (G ++ [f₁])) ++ pathEdges (f₁ :: (C ++ [f₀])) := by
    rw [cycleEdges_cons, show f₀ :: (G ++ f₁ :: C ++ [f₀]) = (f₀ :: G) ++ f₁ :: (C ++ [f₀]) by
      simp, pathEdges_append_cons]
    simp
  have hPiF : ∀ e ∈ pathEdges F, e ∈ cycleEdges (f₀ :: (G ++ f₁ :: C)) := fun e he => by
    rw [hcyc]; exact List.mem_append_left _ he
  have hPiA : (f₁, c₀) ∈ cycleEdges (f₀ :: (G ++ f₁ :: C)) := by
    rw [hcyc, hC₀]; simp
  have hPiB : (c₁, f₀) ∈ cycleEdges (f₀ :: (G ++ f₁ :: C)) := by
    rw [hcyc, hC₁, show f₁ :: (C₁ ++ [c₁] ++ [f₀]) = (f₁ :: C₁) ++ c₁ :: [f₀] by simp,
      pathEdges_append_cons]
    simp
  have hPF : ∀ e ∈ pathEdges F, e.1 ∈ F ∧ e.2 ∈ F := fun e he =>
    ⟨fst_mem_of_mem_pathEdges he, snd_mem_of_mem_pathEdges he⟩
  have hvert : ∀ y ∈ f₀ :: (G ++ f₁ :: C), y ∈ F ∨ y ∈ C := fun y hy => by
    rw [hPi] at hy; exact List.mem_append.1 hy
  -- `x` and `x'` are not vertices
  have hxPi : x ∉ f₀ :: (G ++ f₁ :: C) := fun hxPi => by
    rcases h.eq_or_eq_of_mem_segment hxPi hPiA hx with e | e
    · exact hxf e
    · exact hxc e
  have hx'Pi : x' ∉ f₀ :: (G ++ f₁ :: C) := fun hxPi => by
    rcases h.eq_or_eq_of_mem_segment hxPi hPiB hx' with e | e
    · exact hx'c e
    · exact hx'f e
  have hFPi : ∀ y ∈ F, y ∈ f₀ :: (G ++ f₁ :: C) := fun y hy => by
    rw [hPi]; exact List.mem_append_left _ hy
  -- the two cut edges
  have hsA : segment ℝ f₁ x ⊆ segment ℝ f₁ c₀ :=
    (convex_segment f₁ c₀).segment_subset (left_mem_segment ℝ _ _) hx
  have hsB : segment ℝ x' f₀ ⊆ segment ℝ c₁ f₀ :=
    (convex_segment c₁ f₀).segment_subset hx' (right_mem_segment ℝ _ _)
  have hc₀A : c₀ ∉ segment ℝ f₁ x := fun h' => hxc (eq_of_mem_segment_of_mem_segment hx h')
  have hc₁B : c₁ ∉ segment ℝ x' f₀ := fun h' => by
    rw [segment_symm] at hx' h'
    exact hx'c (eq_of_mem_segment_of_mem_segment hx' h')
  have hAB : (f₁, c₀) ≠ (c₁, f₀) := fun e => hFC f₁ hf₁F (by rw [(Prod.mk.inj e).1]; exact hc₁C)
  have hFA : ∀ e ∈ pathEdges F, e ≠ (f₁, c₀) := fun e he e' =>
    hFC c₀ (by have := (hPF e he).2; rw [e'] at this; exact this) hc₀C
  have hFB : ∀ e ∈ pathEdges F, e ≠ (c₁, f₀) := fun e he e' =>
    hFC c₁ (by have := (hPF e he).1; rw [e'] at this; exact this) hc₁C
  -- edges of the new polygon
  set WP : List E := x :: (W ++ [x']) with hWP
  have hcycO : ∀ e ∈ cycleEdges (f₀ :: (G ++ f₁ :: x :: (W ++ [x']))),
      e ∈ pathEdges F ∨ e = (f₁, x) ∨ e ∈ pathEdges WP ∨ e = (x', f₀) := by
    intro e he
    have hEq : cycleEdges (f₀ :: (G ++ f₁ :: x :: (W ++ [x']))) =
        pathEdges F ++ ((f₁, x) :: (pathEdges WP ++ [(x', f₀)])) := by
      rw [cycleEdges_cons, show f₀ :: (G ++ f₁ :: x :: (W ++ [x']) ++ [f₀]) =
        (f₀ :: G) ++ f₁ :: x :: (W ++ x' :: [f₀]) by simp, pathEdges_append_cons,
        pathEdges_cons_cons]
      simp only [hF, hWP]
      have := pathEdges_append_cons (x :: W) x' [f₀]
      simp only [List.cons_append, pathEdges_cons_cons, pathEdges_singleton] at this
      simp [this]
    rw [hEq] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    tauto
  -- the outer path
  have hOP : ∀ e, (e ∈ pathEdges F ∨ e = (f₁, x) ∨ e = (x', f₀)) →
      segment ℝ e.1 e.2 ⊆ pathSet (x' :: f₀ :: (G ++ [f₁, x])) := by
    have hpe : pathEdges (x' :: f₀ :: (G ++ [f₁, x])) =
        (x', f₀) :: (pathEdges F ++ [(f₁, x)]) := by
      rw [pathEdges_cons_cons, show f₀ :: (G ++ [f₁, x]) = (f₀ :: G) ++ f₁ :: [x] by simp,
        pathEdges_append_cons]
      simp [hF]
    rintro e (he | rfl | rfl) <;> refine segment_subset_pathSet ?_ <;> rw [hpe]
    · simp [he]
    · simp
    · simp
  have hf₀₁ : f₀ ≠ f₁ := by
    have := (List.nodup_cons.1 hFnd).1
    exact fun e => this (by rw [e]; simp)
  have hsymm : ∀ e f : E × E, segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} →
      segment ℝ f.1 f.2 ∩ segment ℝ e.1 e.2 ⊆ {f.1, f.2} ∩ {e.1, e.2} := by
    intro e f h'
    rw [inter_comm, inter_comm {f.1, f.2}]
    exact h'
  have hSimp := h.segment_inter_subset
  -- two outer edges
  have hFA' : ∀ e ∈ pathEdges F, segment ℝ e.1 e.2 ∩ segment ℝ f₁ x ⊆ {e.1, e.2} ∩ {f₁, x} := by
    rintro e he y ⟨hye, hyf⟩
    obtain ⟨h1, h2⟩ := hSimp e (hPiF e he) (f₁, c₀) hPiA (hFA e he) ⟨hye, hsA hyf⟩
    refine ⟨h1, ?_⟩
    rcases h2 with rfl | rfl
    · exact Or.inl rfl
    · exact absurd hyf hc₀A
  have hFB' : ∀ e ∈ pathEdges F, segment ℝ e.1 e.2 ∩ segment ℝ x' f₀ ⊆ {e.1, e.2} ∩ {x', f₀} := by
    rintro e he y ⟨hye, hyf⟩
    obtain ⟨h1, h2⟩ := hSimp e (hPiF e he) (c₁, f₀) hPiB (hFB e he) ⟨hye, hsB hyf⟩
    refine ⟨h1, ?_⟩
    rcases h2 with rfl | rfl
    · exact absurd hyf hc₁B
    · exact Or.inr rfl
  have hAB' : segment ℝ f₁ x ∩ segment ℝ x' f₀ ⊆ ({f₁, x} : Set E) ∩ {x', f₀} := by
    rintro y ⟨hyA, hyB⟩
    obtain ⟨h1, h2⟩ := hSimp (f₁, c₀) hPiA (c₁, f₀) hPiB hAB ⟨hsA hyA, hsB hyB⟩
    rcases h1 with rfl | rfl
    · rcases h2 with e | e
      · exact absurd (e ▸ hc₁C) (hFC _ hf₁F)
      · exact absurd e.symm hf₀₁
    · exact absurd hyA hc₀A
  -- the outer path meets the wall only in `x` and `x'`
  have hxOut : ∀ e, (e ∈ pathEdges F ∨ e = (f₁, x) ∨ e = (x', f₀)) →
      x ∈ segment ℝ e.1 e.2 → e = (f₁, x) := by
    rintro e (he | rfl | rfl) hxe
    · rcases (hSimp e (hPiF e he) (f₁, c₀) hPiA (hFA e he) ⟨hxe, hx⟩).2 with e' | e'
      · exact absurd e' hxf
      · exact absurd e' hxc
    · rfl
    · rcases (hSimp (c₁, f₀) hPiB (f₁, c₀) hPiA hAB.symm ⟨hsB hxe, hx⟩).2 with e' | e'
      · exact absurd e' hxf
      · exact absurd e' hxc
  have hx'Out : ∀ e, (e ∈ pathEdges F ∨ e = (f₁, x) ∨ e = (x', f₀)) →
      x' ∈ segment ℝ e.1 e.2 → e = (x', f₀) := by
    rintro e (he | rfl | rfl) hxe
    · rcases (hSimp e (hPiF e he) (c₁, f₀) hPiB (hFB e he) ⟨hxe, hx'⟩).2 with e' | e'
      · exact absurd e' hx'c
      · exact absurd e' hx'f
    · rcases (hSimp (f₁, c₀) hPiA (c₁, f₀) hPiB hAB ⟨hsA hxe, hx'⟩).2 with e' | e'
      · exact absurd e' hx'c
      · exact absurd e' hx'f
    · rfl
  obtain ⟨z, hz⟩ := exists_mem_pathEdges_head x (l := W ++ [x']) (by simp)
  obtain ⟨z', hz'⟩ := exists_mem_pathEdges_last (l := x :: W) (by simp) x'
  rw [List.cons_append] at hz'
  have hOW : ∀ e f, (e ∈ pathEdges F ∨ e = (f₁, x) ∨ e = (x', f₀)) → f ∈ pathEdges WP →
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    rintro e f hOe hf y ⟨hye, hyf⟩
    rcases hmeet ⟨segment_subset_pathSet hf hyf, hOP e hOe hye⟩ with rfl | rfl
    · refine ⟨by rw [hxOut e hOe hye]; exact Or.inr rfl, ?_⟩
      by_cases hfz : f = (y, z)
      · rw [hfz]; exact Or.inl rfl
      · exact (hW (y, z) hz f hf (Ne.symm hfz) ⟨left_mem_segment ℝ _ _, hyf⟩).2
    · refine ⟨by rw [hx'Out e hOe hye]; exact Or.inl rfl, ?_⟩
      by_cases hfz : f = (z', y)
      · rw [hfz]; exact Or.inr rfl
      · exact (hW (z', y) hz' f hf (Ne.symm hfz) ⟨right_mem_segment ℝ _ _, hyf⟩).2
  refine ⟨by simp [hWP]; omega, ?_, fun e he f hf hef => ?_⟩
  · rw [show f₀ :: (G ++ f₁ :: x :: (W ++ [x'])) = F ++ WP by simp [hF, hWP]]
    refine List.nodup_append.2 ⟨hFnd, hWnd, fun a ha b hb hab => ?_⟩
    subst hab
    have hOPa : a ∈ pathSet (x' :: f₀ :: (G ++ [f₁, x])) :=
      mem_pathSet_of_mem (by rw [hF] at ha; simp at ha ⊢; tauto)
    rcases hmeet ⟨mem_pathSet_of_mem hb, hOPa⟩ with rfl | rfl
    · exact hxPi (hFPi _ ha)
    · exact hx'Pi (hFPi _ ha)
  · rcases hcycO e he with he' | rfl | he' | rfl <;> rcases hcycO f hf with hf' | rfl | hf' | rfl
    · exact hSimp e (hPiF e he') f (hPiF f hf') hef
    · exact hFA' e he'
    · exact hOW e f (Or.inl he') hf'
    · exact hFB' e he'
    · exact hsymm _ _ (hFA' f hf')
    · exact absurd rfl hef
    · exact hOW _ f (Or.inr (Or.inl rfl)) hf'
    · exact hAB'
    · exact hsymm _ _ (hOW f e (Or.inl hf') he')
    · exact hsymm _ _ (hOW _ e (Or.inr (Or.inl rfl)) he')
    · exact hW e he' f hf' hef
    · exact hsymm _ _ (hOW _ e (Or.inr (Or.inr rfl)) he')
    · exact hsymm _ _ (hFB' f hf')
    · exact hsymm _ _ hAB'
    · exact hOW _ f (Or.inr (Or.inr rfl)) hf'
    · exact absurd rfl hef
end Wall
section Helpers

/-- The sup norm on the plane by coordinates. -/
theorem norm_le_iff_two {y : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖y‖ ≤ δ ↔ |y 0| ≤ δ ∧ |y 1| ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ, Fin.forall_fin_two]
  simp only [Real.norm_eq_abs]

/-- A coordinate is bounded by the sup norm. -/
theorem abs_apply_le_norm_two (y : Fin 2 → ℝ) (j : Fin 2) : |y j| ≤ ‖y‖ := by
  have := norm_le_pi_norm y j
  rwa [Real.norm_eq_abs] at this

/-- A point on the line through `a` with direction `d` whose coordinate `1` lies strictly between
those of `a` and of another point `b` of the line lies in the open segment `(a, b)`. -/
theorem mem_openSegment_of_coord {a b x d : Fin 2 → ℝ} {μ l : ℝ} (hb : b - a = μ • d)
    (hx : x - a = l • d) (hbtw : (a 1 - x 1) * (b 1 - x 1) < 0) : x ∈ openSegment ℝ a b := by
  have hb1 : b 1 - a 1 = μ * d 1 := by simpa using congrFun hb 1
  have hx1 : x 1 - a 1 = l * d 1 := by simpa using congrFun hx 1
  have hμ : μ * d 1 ≠ 0 := by
    intro h
    rw [h] at hb1
    have : b 1 = a 1 := by linarith
    rw [this] at hbtw
    nlinarith [sq_nonneg (a 1 - x 1)]
  have hθ0 : 0 < l / μ := by
    rw [div_eq_mul_inv, show l * μ⁻¹ = (l * d 1) / (μ * d 1) by field_simp [mul_ne_zero_iff.1 hμ]]
    rw [← hx1, ← hb1]
    rcases lt_or_gt_of_ne hμ with h | h
    · rw [← hb1] at h
      exact div_pos_of_neg_of_neg (by nlinarith) h
    · rw [← hb1] at h
      exact div_pos (by nlinarith) h
  have hθ1 : l / μ < 1 := by
    rw [div_eq_mul_inv, show l * μ⁻¹ = (l * d 1) / (μ * d 1) by field_simp [mul_ne_zero_iff.1 hμ]]
    rw [← hx1, ← hb1]
    rcases lt_or_gt_of_ne hμ with h | h
    · rw [← hb1] at h
      rw [div_lt_one_of_neg h]; nlinarith
    · rw [← hb1] at h
      rw [div_lt_one h]; nlinarith
  refine ⟨1 - l / μ, l / μ, by linarith, hθ0, by ring, ?_⟩
  have hμ0 : μ ≠ 0 := (mul_ne_zero_iff.1 hμ).1
  have : x = a + l • d := by rw [← hx]; abel
  rw [this, show b = a + μ • d by rw [← hb]; abel, smul_add, smul_smul,
    div_mul_cancel₀ l hμ0]
  module

end Helpers
section WalledStack

/-- The **base points of the walled stack** at a pinch at the origin (vertex `k` is the first
vertex of the run; the box is `[-δ, δ]²`): the outer vertices `0, …, k - 1`, then the crossing
point on the top side `y₁ = δ`, the two left corners, and the crossing point on the bottom side
`y₁ = -δ`. -/
noncomputable def wallBase (P : ℕ → Fin 2 → ℝ) (k : ℕ) (δ : ℝ) (i : ℕ) : Fin 2 → ℝ :=
  if i < k then P i
  else if i = k then (δ / P (k - 1) 1) • P (k - 1)
  else if i = k + 1 then ![-δ, δ]
  else if i = k + 2 then ![-δ, -δ]
  else (-δ / P 0 1) • P 0

/-- The **velocities of the walled stack**: the crossing points slide along the two box sides,
the corners stay fixed. -/
noncomputable def wallDir (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (i : ℕ) : Fin 2 → ℝ :=
  if i < k then w i
  else if i = k then w k - (w k 1 / P (k - 1) 1) • P (k - 1)
  else if i = k + 1 then 0
  else if i = k + 2 then 0
  else w (n - 1) - (w (n - 1) 1 / P 0 1) • P 0

/-- The outer vertices of the walled stack are those of the stack. -/
theorem stackVertex_wall_of_lt {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} {i : ℕ} (hi : i < k) :
    stackVertex (wallBase P k δ) (wallDir P w k n) t i = stackVertex P w t i := by
  simp [stackVertex, wallBase, wallDir, hi]

/-- The top crossing point of the walled stack slides along the first cut edge. -/
theorem stackVertex_wall_k {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} (hP : P k = 0) :
    stackVertex (wallBase P k δ) (wallDir P w k n) t k = stackVertex P w t k +
      ((δ - stackVertex P w t k 1) / P (k - 1) 1) • P (k - 1) := by
  simp only [stackVertex, wallBase, wallDir, lt_irrefl, ↓reduceIte, hP, zero_add, Pi.smul_apply,
    smul_eq_mul]
  rw [sub_div, sub_smul, smul_sub, mul_div_assoc, mul_smul]
  abel

/-- The upper left corner of the walled stack. -/
theorem stackVertex_wall_k1 {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} :
    stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 1) = ![-δ, δ] := by
  simp [stackVertex, wallBase, wallDir]

/-- The lower left corner of the walled stack. -/
theorem stackVertex_wall_k2 {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} :
    stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 2) = ![-δ, -δ] := by
  simp [stackVertex, wallBase, wallDir]

/-- The bottom crossing point of the walled stack slides along the last cut edge. -/
theorem stackVertex_wall_k3 {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} (hP : P (n - 1) = 0) :
    stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) = stackVertex P w t (n - 1) +
      ((-δ - stackVertex P w t (n - 1) 1) / P 0 1) • P 0 := by
  simp only [stackVertex, wallBase, wallDir, hP, zero_add, Pi.smul_apply, smul_eq_mul,
    show ¬ (k + 3 < k) by omega, show k + 3 ≠ k by omega, show k + 3 ≠ k + 1 by omega,
    show k + 3 ≠ k + 2 by omega, ↓reduceIte]
  rw [sub_div, sub_smul, smul_sub, mul_div_assoc, mul_smul]
  abel

/-- The walled polygon: the outer vertices, then the crossing points and corners. -/
theorem stackPolygon_wall (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ t : ℝ) :
    stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t =
      (List.range k).map (stackVertex P w t) ++
        [stackVertex (wallBase P k δ) (wallDir P w k n) t k, ![-δ, δ], ![-δ, -δ],
          stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)] := by
  rw [stackPolygon, List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => stackVertex_wall_of_lt (List.mem_range.1 hi)
  · simp [List.range_succ, stackVertex_wall_k1, stackVertex_wall_k2]

/-- **The walled stack is planar**: the outer trapezoids are those of the stack, cut at the box,
and the wall trapezoids lie in the box walls. -/
theorem IsStackPlanar.wall {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w)
    (hk : 1 ≤ k) (hkn : k < n) (hPk : P k = 0) (hPn : P (n - 1) = 0) (h₁ : P (k - 1) 1 ≠ 0)
    (h₂ : P 0 1 ≠ 0) (δ : ℝ) :
    IsStackPlanar (k + 4) (wallBase P k δ) (wallDir P w k n) := by
  intro i hi
  have hcyc : ∀ j, j + 1 < k + 4 → cycSucc (k + 4) j = j + 1 := fun j hj => by
    simp [cycSucc, hj]
  have e₀ : ∀ y : Fin 2 → ℝ, y 1 = 0 → y = y 0 • ![1, 0] := fun y hy => by
    ext j; fin_cases j <;> simp [hy]
  rcases Nat.lt_or_ge i (k - 1) with hik | hik
  · obtain ⟨u, α, β, h1, h2⟩ := hpl i (by omega)
    have hcn : cycSucc n i = i + 1 := by simp [cycSucc, show i + 1 < n by omega]
    rw [hcn] at h1 h2
    refine ⟨u, α, β, ?_, ?_⟩ <;> rw [hcyc i (by omega)] <;>
      simp only [wallBase, wallDir, show i + 1 < k by omega, show i < k by omega, ↓reduceIte] <;>
      assumption
  rcases (show i = k - 1 ∨ i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 by omega) with
    h | h | h | h | h <;> subst i
  · obtain ⟨u, α, β, h1, h2⟩ := hpl (k - 1) (by omega)
    have hcn : cycSucc n (k - 1) = k := by
      simp only [cycSucc, show k - 1 + 1 < n by omega, ↓reduceIte]; omega
    rw [hcn, hPk, zero_sub] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply h₁
      have := congrFun h1 1
      simp only [Pi.neg_apply, zero_smul, Pi.zero_apply, neg_eq_zero] at this
      exact this
    have hu : u = (-α⁻¹) • P (k - 1) := by
      rw [neg_smul, ← smul_neg, h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    rw [hcyc (k - 1) (by omega), Nat.sub_add_cancel hk]
    refine ⟨P (k - 1), δ / P (k - 1) 1 - 1, -β / α - w k 1 / P (k - 1) 1, ?_, ?_⟩
    · simp only [wallBase, lt_irrefl, ↓reduceIte, show k - 1 < k by omega]
      rw [sub_smul, one_smul]
    · simp only [wallDir, lt_irrefl, ↓reduceIte, show k - 1 < k by omega]
      calc w k - (w k 1 / P (k - 1) 1) • P (k - 1) - w (k - 1)
          = (w k - w (k - 1)) - (w k 1 / P (k - 1) 1) • P (k - 1) := by abel
        _ = β • ((-α⁻¹) • P (k - 1)) - (w k 1 / P (k - 1) 1) • P (k - 1) := by rw [h2, hu]
        _ = _ := by rw [div_eq_mul_inv (-β)]; module
  · rw [hcyc k (by omega)]
    refine ⟨![1, 0], (wallBase P k δ (k + 1) - wallBase P k δ k) 0,
      (wallDir P w k n (k + 1) - wallDir P w k n k) 0, e₀ _ ?_, e₀ _ ?_⟩
    · simp only [wallBase, lt_irrefl, ↓reduceIte, show ¬ (k + 1 < k) by omega,
        show k + 1 ≠ k by omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [wallDir, lt_irrefl, ↓reduceIte, show ¬ (k + 1 < k) by omega,
        show k + 1 ≠ k by omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp
      ring
  · rw [hcyc (k + 1) (by omega)]
    refine ⟨![0, 1], -2 * δ, 0, ?_, ?_⟩
    · simp only [wallBase, show ¬ (k + 2 < k) by omega, show ¬ (k + 1 < k) by omega,
        show k + 2 ≠ k by omega, show k + 1 ≠ k by omega, show k + 2 ≠ k + 1 by omega,
        ↓reduceIte]
      ext j; fin_cases j <;> simp; ring
    · simp only [wallDir, show ¬ (k + 2 < k) by omega, show ¬ (k + 1 < k) by omega,
        show k + 2 ≠ k by omega, show k + 1 ≠ k by omega, show k + 2 ≠ k + 1 by omega,
        ↓reduceIte, sub_zero, zero_smul]
  · rw [hcyc (k + 2) (by omega)]
    refine ⟨![1, 0], (wallBase P k δ (k + 3) - wallBase P k δ (k + 2)) 0,
      (wallDir P w k n (k + 3) - wallDir P w k n (k + 2)) 0, e₀ _ ?_, e₀ _ ?_⟩
    · simp only [wallBase, show ¬ (k + 3 < k) by omega, show ¬ (k + 2 < k) by omega,
        show k + 3 ≠ k by omega, show k + 2 ≠ k by omega, show k + 3 ≠ k + 1 by omega,
        show k + 2 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega, ↓reduceIte, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [wallDir, show ¬ (k + 3 < k) by omega, show ¬ (k + 2 < k) by omega,
        show k + 3 ≠ k by omega, show k + 2 ≠ k by omega, show k + 3 ≠ k + 1 by omega,
        show k + 2 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega, ↓reduceIte, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp
      ring
  · obtain ⟨u, α, β, h1, h2⟩ := hpl (n - 1) (by omega)
    have hcn : cycSucc n (n - 1) = 0 := by simp [cycSucc, show ¬ (n - 1 + 1 < n) by omega]
    rw [hcn, hPn, sub_zero] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply h₂
      have := congrFun h1 1
      simp only [zero_smul, Pi.zero_apply] at this
      exact this
    have hu : u = α⁻¹ • P 0 := by
      rw [h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hc0 : cycSucc (k + 4) (k + 3) = 0 := by simp [cycSucc]
    rw [hc0]
    refine ⟨P 0, 1 + δ / P 0 1, β / α + w (n - 1) 1 / P 0 1, ?_, ?_⟩
    · simp only [wallBase, show ¬ (k + 3 < k) by omega, show 0 < k by omega,
        show k + 3 ≠ k by omega, show k + 3 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega,
        ↓reduceIte]
      rw [neg_div, neg_smul, sub_neg_eq_add, add_smul, one_smul]
    · simp only [wallDir, show ¬ (k + 3 < k) by omega, show 0 < k by omega,
        show k + 3 ≠ k by omega, show k + 3 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega,
        ↓reduceIte]
      calc w 0 - (w (n - 1) - (w (n - 1) 1 / P 0 1) • P 0)
          = (w 0 - w (n - 1)) + (w (n - 1) 1 / P 0 1) • P 0 := by abel
        _ = β • (α⁻¹ • P 0) + (w (n - 1) 1 / P 0 1) • P 0 := by rw [h2, hu]
        _ = _ := by rw [div_eq_mul_inv β]; module

end WalledStack

section WalledSimple

/-- A coordinate equal at both ends of a segment is constant along it. -/
theorem segment_apply_eq {a b y : Fin 2 → ℝ} {j : Fin 2} {c : ℝ} (ha : a j = c) (hb : b j = c)
    (hy : y ∈ segment ℝ a b) : y j = c := by
  obtain ⟨s, u, -, -, hsu, rfl⟩ := hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb]
  rw [← add_mul, hsu, one_mul]

/-- Splitting off the first and last entries of a mapped range. -/
theorem map_range_eq_cons_append {α : Type*} (f : ℕ → α) (m : ℕ) :
    (List.range (m + 2)).map f = f 0 :: ((List.range m).map (fun i => f (i + 1)) ++ [f (m + 1)]) := by
  rw [List.range_succ, List.range_succ_eq_map]
  simp


/-- **The wall path of the box** `[-δ, δ]²`: from a point `x` of the open top side round the two
left corners to a point `x'` of the open bottom side. It has distinct vertices, its edges meet only
at common endpoints, and it lies in the box. -/
theorem wallPath_facts {x x' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ)
    (hx'1 : x' 1 = -δ) (hx'0 : |x' 0| < δ) :
    (x :: ([![-δ, δ], ![-δ, -δ]] ++ [x'])).Nodup ∧
    (∀ e ∈ pathEdges (x :: ([![-δ, δ], ![-δ, -δ]] ++ [x'])),
      ∀ f ∈ pathEdges (x :: ([![-δ, δ], ![-δ, -δ]] ++ [x'])),
      e ≠ f → segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2}) ∧
    pathSet (x :: ([![-δ, δ], ![-δ, -δ]] ++ [x'])) ⊆ closedBall (0 : Fin 2 → ℝ) δ := by
  set cA : Fin 2 → ℝ := ![-δ, δ] with hcA
  set cB : Fin 2 → ℝ := ![-δ, -δ] with hcB
  have hcA0 : cA 0 = -δ := rfl
  have hcA1 : cA 1 = δ := rfl
  have hcB0 : cB 0 = -δ := rfl
  have hcB1 : cB 1 = -δ := rfl
  have hne : ∀ {y z : Fin 2 → ℝ} (j : Fin 2), y j ≠ z j → y ≠ z := fun j h e => h (e ▸ rfl)
  have hxA : x ≠ cA := hne 0 (by rw [hcA0]; linarith [abs_lt.1 hx0])
  have hxB : x ≠ cB := hne 1 (by rw [hx1, hcB1]; linarith)
  have hxx' : x ≠ x' := hne 1 (by rw [hx1, hx'1]; linarith)
  have hAB : cA ≠ cB := hne 1 (by rw [hcA1, hcB1]; linarith)
  have hAx' : cA ≠ x' := hne 1 (by rw [hcA1, hx'1]; linarith)
  have hBx' : cB ≠ x' := hne 0 (by rw [hcB0]; linarith [abs_lt.1 hx'0])
  have hWnd : (x :: ([cA, cB] ++ [x'])).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_or]
    exact ⟨⟨hxA, hxB, hxx'⟩, ⟨hAB, hAx'⟩, hBx', by simp⟩
  have hWe : pathEdges (x :: ([cA, cB] ++ [x'])) = [(x, cA), (cA, cB), (cB, x')] := by simp
  have hext : ∀ {y z : Fin 2 → ℝ}, y 0 = z 0 → y 1 = z 1 → y = z := fun h0 h1 => by
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hW : ∀ e ∈ pathEdges (x :: ([cA, cB] ++ [x'])), ∀ f ∈ pathEdges (x :: ([cA, cB] ++ [x'])),
      e ≠ f → segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    rw [hWe]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have s1 : ∀ y ∈ segment ℝ x cA, y 1 = δ := fun y hy => segment_apply_eq hx1 hcA1 hy
    have s2 : ∀ y ∈ segment ℝ cA cB, y 0 = -δ := fun y hy => segment_apply_eq hcA0 hcB0 hy
    have s3 : ∀ y ∈ segment ℝ cB x', y 1 = -δ := fun y hy => segment_apply_eq hcB1 hx'1 hy
    rintro e (rfl | rfl | rfl) f (rfl | rfl | rfl) hef y ⟨hy1, hy2⟩ <;>
      simp only [ne_eq, not_true_eq_false] at hef
    · have : y = cA := hext (by rw [s2 y hy2, hcA0]) (by rw [s1 y hy1, hcA1])
      exact ⟨Or.inr this, Or.inl this⟩
    · linarith [s1 y hy1, s3 y hy2]
    · have : y = cA := hext (by rw [s2 y hy1, hcA0]) (by rw [s1 y hy2, hcA1])
      exact ⟨Or.inl this, Or.inr this⟩
    · have : y = cB := hext (by rw [s2 y hy1, hcB0]) (by rw [s3 y hy2, hcB1])
      exact ⟨Or.inr this, Or.inl this⟩
    · linarith [s1 y hy2, s3 y hy1]
    · have : y = cB := hext (by rw [s2 y hy2, hcB0]) (by rw [s3 y hy1, hcB1])
      exact ⟨Or.inl this, Or.inr this⟩
  -- the wall lies in the box
  have hδ0 : (0 : ℝ) ≤ δ := hδ.le
  have hball : ∀ y : Fin 2 → ℝ, |y 0| ≤ δ → |y 1| ≤ δ → y ∈ closedBall (0 : Fin 2 → ℝ) δ :=
    fun y h0 h1 => mem_closedBall_zero_iff.2 ((norm_le_iff_two hδ0).2 ⟨h0, h1⟩)
  have hxQ := hball x hx0.le (by rw [hx1, abs_of_nonneg hδ0])
  have hx'Q := hball x' hx'0.le (by rw [hx'1, abs_neg, abs_of_nonneg hδ0])
  have hAQ := hball cA (by rw [hcA0, abs_neg, abs_of_nonneg hδ0])
    (by rw [hcA1, abs_of_nonneg hδ0])
  have hBQ := hball cB (by rw [hcB0, abs_neg, abs_of_nonneg hδ0])
    (by rw [hcB1, abs_neg, abs_of_nonneg hδ0])
  have hWQ : pathSet (x :: ([cA, cB] ++ [x'])) ⊆ closedBall (0 : Fin 2 → ℝ) δ := by
    have hc := convex_closedBall (0 : Fin 2 → ℝ) δ
    simp only [List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton]
    exact union_subset (hc.segment_subset hxQ hAQ) (union_subset (hc.segment_subset hAQ hBQ)
      (union_subset (hc.segment_subset hBQ hx'Q) (singleton_subset_iff.2 hx'Q)))
  exact ⟨hWnd, hW, hWQ⟩

/-- **The outer path meets the box only in the crossing points.** Let `x` lie on the top side
`y₁ = δ` and `x'` on the bottom side `y₁ = -δ` of the box `[-δ, δ]²`, let `v (k - 1)` lie above and
`v 0` below the box, and let the edges `[v i, v (i + 1)]`, `i + 1 < k`, miss the box. Then the path
`x', v 0, …, v (k - 1), x` meets the box only in `x` and `x'`. -/
theorem outerPath_inter_box {k : ℕ} (hk : 2 ≤ k) {v : ℕ → Fin 2 → ℝ} {x x' : Fin 2 → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hx1 : x 1 = δ) (hx'1 : x' 1 = -δ) (hvA : δ < v (k - 1) 1)
    (hvB : v 0 1 < -δ)
    (hfar : ∀ i, i + 1 < k → ∀ y ∈ segment ℝ (v i) (v (i + 1)), δ < ‖y‖) :
    ∀ y ∈ pathSet (x' :: ((List.range k).map v ++ [x])),
      y ∈ closedBall (0 : Fin 2 → ℝ) δ → y = x ∨ y = x' := by
  classical
  intro y hy hyQ
  have hyQ' := (norm_le_iff_two hδ0).1 (mem_closedBall_zero_iff.1 hyQ)
  let g : ℕ → Fin 2 → ℝ := fun i => if i < k then v i else x
  have hg : (List.range k).map v ++ [x] = (List.range (k + 1)).map g := by
    have h1 : (List.range k).map g = (List.range k).map v :=
      List.map_congr_left fun i hi => by simp [g, List.mem_range.1 hi]
    rw [List.range_succ, List.map_append, h1]
    simp [g]
  have hL0 : (List.range (k + 1)).map g = g 0 :: (List.range k).map (fun i => g (i + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [hg, hL0] at hy
  obtain ⟨e, he, hye⟩ := mem_pathSet_iff.1 hy
  rw [pathEdges_cons_cons, ← hL0, pathEdges_map_range] at he

  rcases List.mem_cons.1 he with rfl | he
  · -- the edge `[x', v 0]`
    right
    have hg0 : g 0 = v 0 := by simp [g, show 0 < k by omega]
    rw [hg0] at hye
    obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hye
    have h1 : (s • x' + u • v 0) 1 = s * (-δ) + u * v 0 1 := by simp [hx'1]
    have hu0 : u = 0 := by
      have := (abs_le.1 hyQ'.2).1
      rw [h1] at this
      nlinarith
    rw [hu0, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi := List.mem_range.1 hi
    rcases Nat.lt_or_ge (i + 1) k with hik | hik
    · -- a far edge
      exfalso
      have hgi : g i = v i := by simp [g, show i < k by omega]
      have hgi' : g (i + 1) = v (i + 1) := by simp [g, hik]
      rw [hgi, hgi'] at hye
      exact absurd (mem_closedBall_zero_iff.1 hyQ) (not_le.2 (hfar i hik y hye))
    · -- the edge `[v (k - 1), x]`
      left
      have hik' : i = k - 1 := by omega
      subst hik'
      have hgi : g (k - 1) = v (k - 1) := by simp [g, show k - 1 < k by omega]
      have hgi' : g (k - 1 + 1) = x := by simp [g, show k - 1 + 1 = k by omega]
      rw [hgi, hgi'] at hye
      obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hye
      have h1 : (s • v (k - 1) + u • x) 1 = s * v (k - 1) 1 + u * δ := by simp [hx1]
      have hs0 : s = 0 := by
        have := (abs_le.1 hyQ'.2).2
        rw [h1] at this
        nlinarith
      rw [hs0, zero_smul, zero_add, show u = 1 by linarith, one_smul]
/-- **The box cut of one loop at one height** (`exists_loopWallBox`): `IsWallBox` without the
bound on the run vertices. The walled polygon at height `t` is simple; its crossing points `x`
(vertex `k`) and `x'` (vertex `k + 3`) lie on the open top and bottom sides of the box `[-δ, δ]²`
and on the two cut edges of the level polygon; the outer path `x', v₀, …, v_{k-1}, x` meets the
box only in `x` and `x'`; and `v_{k-1}` lies above the box and `v₀` below it. Only the vertices
`k` and `n - 1` next to the loop need to start at the origin, so this applies to each loop of a
stack pinched in several runs. -/
structure IsLoopWallBox (n k : ℕ) (P w : ℕ → Fin 2 → ℝ) (δ t : ℝ) : Prop where
  simple : IsSimplePolygon (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t)
  two_le : 2 ≤ k
  lt : k < n
  x_one : stackVertex (wallBase P k δ) (wallDir P w k n) t k 1 = δ
  x_zero : |stackVertex (wallBase P k δ) (wallDir P w k n) t k 0| < δ
  x'_one : stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) 1 = -δ
  x'_zero : |stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) 0| < δ
  mem_seg : stackVertex (wallBase P k δ) (wallDir P w k n) t k ∈
    segment ℝ (stackVertex P w t (k - 1)) (stackVertex P w t k)
  mem_seg' : stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) ∈
    segment ℝ (stackVertex P w t (n - 1)) (stackVertex P w t 0)
  outer : ∀ y ∈ pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) ::
      ((List.range k).map (stackVertex P w t) ++
        [stackVertex (wallBase P k δ) (wallDir P w k n) t k])),
    y ∈ closedBall (0 : Fin 2 → ℝ) δ → y = stackVertex (wallBase P k δ) (wallDir P w k n) t k ∨
      y = stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)
  above : δ < stackVertex P w t (k - 1) 1
  below : stackVertex P w t 0 1 < -δ

/-- **The box cut of one loop in a thin slab.** Let a planar stack with polygons simple on `(0, b]`
have its bottom vertices `k` and `n - 1` at the origin, the loop polygon `P 0, …, P k` simple, the
two bottom edges at the origin in the closed upper and lower cones (`4 |y₀| ≤ ±y₁`) and all
velocities small (`4 ‖wᵢ‖ ≤ 1`). Then for all small `δ` the box `[-δ, δ]²` cuts every level
polygon of `[0, δ]` as in `IsLoopWallBox`; in particular the walled polygon of the loop
(`stackPolygon_wall`) is simple at every height in `[0, δ]`, including the bottom. The other
bottom vertices `k + 1, …, n - 2` are arbitrary. -/
theorem exists_loopWallBox {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ Icc 0 δ, IsLoopWallBox n k P w δ t := by
  classical
  have hk3 : 3 ≤ k + 1 := by simpa [stackPolygon] using hM.three_le_length
  have hinjM : ∀ i < k + 1, ∀ j < k + 1, P i = P j → i = j := fun i hi j hj h =>
    List.inj_on_of_nodup_map hM.nodup (List.mem_range.2 hi) (List.mem_range.2 hj)
      (by simpa [stackVertex] using h)
  have hd₁0 : P (k - 1) ≠ 0 := fun h =>
    absurd (hinjM (k - 1) (by omega) k (by omega) (h.trans hPk.symm)) (by omega)
  have hd₂0 : P 0 ≠ 0 := fun h =>
    absurd (hinjM 0 (by omega) k (by omega) (h.trans hPk.symm)) (by omega)
  have ha₁ : 0 < P (k - 1) 1 := by
    by_contra hle
    push Not at hle
    apply hd₁0
    have h0 : |P (k - 1) 0| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    ext j; fin_cases j
    · simpa using abs_eq_zero.1 h0
    · simp only [Fin.mk_one, Pi.zero_apply]; linarith [abs_nonneg (P (k - 1) 0)]
  have ha₂ : 0 < -P 0 1 := by
    by_contra hle
    push Not at hle
    apply hd₂0
    have h0 : |P 0 0| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    ext j; fin_cases j
    · simpa using abs_eq_zero.1 h0
    · simp only [Fin.mk_one, Pi.zero_apply]; linarith [abs_nonneg (P 0 0)]
  -- the far edges of the merged polygon miss a ball about the origin
  set K := ⋃ i ∈ Finset.range (k - 1), segment ℝ (P i) (P (i + 1)) with hKdef
  have hK : IsCompact K :=
    (Finset.range (k - 1)).isCompact_biUnion fun i _ => isCompact_segment (P i) (P (i + 1))
  have h0K : (0 : Fin 2 → ℝ) ∉ K := by
    simp only [hKdef, mem_iUnion, Finset.mem_range, exists_prop]
    rintro ⟨i, hi, h0⟩
    have hedge : (stackVertex P w 0 i, stackVertex P w 0 (cycSucc (k + 1) i)) ∈
        cycleEdges (stackPolygon (k + 1) P w 0) :=
      (mem_cycleEdges_map_range (by omega)).2 ⟨i, by omega, rfl⟩
    rw [show cycSucc (k + 1) i = i + 1 by simp [cycSucc, show i + 1 < k + 1 by omega]] at hedge
    have h0mem : (0 : Fin 2 → ℝ) ∈ stackPolygon (k + 1) P w 0 :=
      List.mem_map.2 ⟨k, List.mem_range.2 (by omega), by simp [stackVertex, hPk]⟩
    rcases hM.eq_or_eq_of_mem_segment h0mem hedge (by simpa [stackVertex] using h0) with h | h
    · simp only [stackVertex, zero_smul, add_zero] at h
      exact absurd (hinjM k (by omega) i (by omega) (hPk.trans h)) (by omega)
    · simp only [stackVertex, zero_smul, add_zero] at h
      exact absurd (hinjM k (by omega) (i + 1) (by omega) (hPk.trans h)) (by omega)
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ y ∈ K, ρ ≤ ‖y‖ := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0K
    exact ⟨ρ, hρ, fun y hy => not_lt.1 fun h => hball (mem_ball_zero_iff.2 h) hy⟩
  refine ⟨min (b / 2) (min (P (k - 1) 1 / 8) (min (-P 0 1 / 8) (ρ / 8))),
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith))),
    (min_le_left _ _).trans_lt (by linarith), fun δ hδ hδ₀ t ht => ?_⟩
  have hδb : δ < b := by linarith [min_le_left (b / 2) (min (P (k - 1) 1 / 8) (min (-P 0 1 / 8) (ρ / 8)))]
  have hδ₀' := min_le_right (b / 2) (min (P (k - 1) 1 / 8) (min (-P 0 1 / 8) (ρ / 8)))
  have hδa₁ : 8 * δ ≤ P (k - 1) 1 := by linarith [min_le_left (P (k - 1) 1 / 8) (min (-P 0 1 / 8) (ρ / 8))]
  have hδa₂ : 8 * δ ≤ -P 0 1 := by
    linarith [min_le_right (P (k - 1) 1 / 8) (min (-P 0 1 / 8) (ρ / 8)),
      min_le_left (-P 0 1 / 8) (ρ / 8)]
  have hδρ : 8 * δ ≤ ρ := by
    linarith [min_le_right (P (k - 1) 1 / 8) (min (-P 0 1 / 8) (ρ / 8)),
      min_le_right (-P 0 1 / 8) (ρ / 8)]
  obtain ⟨ht0, htδ⟩ := ht
  set v := stackVertex P w t with hv
  -- small motions
  have htw : ∀ i < n, ‖t • w i‖ ≤ δ / 4 := fun i hi => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have := hw i hi
    nlinarith [norm_nonneg (w i)]
  have htwj : ∀ i < n, ∀ j, |(t • w i) j| ≤ δ / 4 := fun i hi j =>
    (abs_apply_le_norm_two _ j).trans (htw i hi)
  have hvrun : ∀ i, (i = k ∨ i = n - 1) → v i = t • w i := fun i hi => by
    rcases hi with rfl | rfl
    · simp [hv, stackVertex, hPk]
    · simp [hv, stackVertex, hPn]
  have hvk1 : |v k 1| ≤ δ / 4 := by rw [hvrun k (Or.inl rfl)]; exact htwj k hkn 1
  have hvk0 : |v k 0| ≤ δ / 4 := by rw [hvrun k (Or.inl rfl)]; exact htwj k hkn 0
  have hvn1 : |v (n - 1) 1| ≤ δ / 4 := by
    rw [hvrun (n - 1) (Or.inr rfl)]; exact htwj (n - 1) (by omega) 1
  have hvn0 : |v (n - 1) 0| ≤ δ / 4 := by
    rw [hvrun (n - 1) (Or.inr rfl)]; exact htwj (n - 1) (by omega) 0
  have hvA : δ < v (k - 1) 1 := by
    have : v (k - 1) 1 = P (k - 1) 1 + (t • w (k - 1)) 1 := by simp [hv, stackVertex]
    have := abs_le.1 (htwj (k - 1) (by omega) 1)
    linarith
  have hvB : v 0 1 < -δ := by
    have : v 0 1 = P 0 1 + (t • w 0) 1 := by simp [hv, stackVertex]
    have := abs_le.1 (htwj 0 (by omega) 1)
    linarith
  -- the crossing points
  set x := stackVertex (wallBase P k δ) (wallDir P w k n) t k with hxdef
  set x' := stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) with hx'def
  have hx : x = v k + ((δ - v k 1) / P (k - 1) 1) • P (k - 1) := stackVertex_wall_k hPk
  have hx' : x' = v (n - 1) + ((-δ - v (n - 1) 1) / P 0 1) • P 0 :=
    stackVertex_wall_k3 hPn
  have hx1 : x 1 = δ := by
    rw [hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have hx'1 : x' 1 = -δ := by
    rw [hx']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [show P 0 1 ≠ 0 by linarith]; ring
  have hx0 : |x 0| < δ := by
    rw [hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hl : 0 ≤ (δ - v k 1) / P (k - 1) 1 := div_nonneg (by linarith [abs_le.1 hvk1]) ha₁.le
    have h2 : |(δ - v k 1) / P (k - 1) 1 * P (k - 1) 0| ≤ (δ - v k 1) / 4 := by
      rw [abs_mul, abs_of_nonneg hl]
      calc (δ - v k 1) / P (k - 1) 1 * |P (k - 1) 0|
          ≤ (δ - v k 1) / P (k - 1) 1 * (P (k - 1) 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) hl
        _ = (δ - v k 1) / 4 := by field_simp
    calc |v k 0 + (δ - v k 1) / P (k - 1) 1 * P (k - 1) 0|
        ≤ |v k 0| + |(δ - v k 1) / P (k - 1) 1 * P (k - 1) 0| := abs_add_le _ _
      _ < δ := by linarith [abs_le.1 hvk1]
  have hx'0 : |x' 0| < δ := by
    rw [hx']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hl : 0 ≤ (-δ - v (n - 1) 1) / P 0 1 :=
      div_nonneg_of_nonpos (by linarith [abs_le.1 hvn1]) (by linarith)
    have h2 : |(-δ - v (n - 1) 1) / P 0 1 * P 0 0| ≤ (δ + v (n - 1) 1) / 4 := by
      rw [abs_mul, abs_of_nonneg hl]
      calc (-δ - v (n - 1) 1) / P 0 1 * |P 0 0|
          ≤ (-δ - v (n - 1) 1) / P 0 1 * (-P 0 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) hl
        _ = (δ + v (n - 1) 1) / 4 := by
          field_simp [show P 0 1 ≠ 0 by linarith]; ring
    calc |v (n - 1) 0 + (-δ - v (n - 1) 1) / P 0 1 * P 0 0|
        ≤ |v (n - 1) 0| + |(-δ - v (n - 1) 1) / P 0 1 * P 0 0| := abs_add_le _ _
      _ < δ := by linarith [abs_le.1 hvn1]
  -- the crossing points lie on the two cut edges
  have hA : x ∈ segment ℝ (v (k - 1)) (v k) ∧ x ≠ v (k - 1) ∧ x ≠ v k := by
    obtain ⟨u, α, β, h1, h2⟩ := hpl (k - 1) (by omega)
    have hcn : cycSucc n (k - 1) = k := by
      simp only [cycSucc, show k - 1 + 1 < n by omega, ↓reduceIte]; omega
    rw [hcn, hPk, zero_sub] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply hd₁0
      simpa using h1
    have hu : u = (-α⁻¹) • P (k - 1) := by
      rw [neg_smul, ← smul_neg, h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hμ : v (k - 1) - v k = (-(α + t * β) * (-α⁻¹)) • P (k - 1) := by
      have : v k - v (k - 1) = (α + t * β) • u := by
        rw [hv, stackVertex_sub, hPk, zero_sub, h1, h2, add_smul, mul_smul]
      rw [← neg_sub, this, hu, smul_smul, ← neg_smul, neg_mul]
    have hxl : x - v k = ((δ - v k 1) / P (k - 1) 1) • P (k - 1) := by rw [hx]; abel
    have hbtw : (v k 1 - x 1) * (v (k - 1) 1 - x 1) < 0 := by
      rw [hx1]; exact mul_neg_of_neg_of_pos (by linarith [abs_le.1 hvk1]) (by linarith)
    have hmem := mem_openSegment_of_coord hμ hxl hbtw
    refine ⟨segment_symm ℝ (v (k - 1)) (v k) ▸ openSegment_subset_segment ℝ _ _ hmem, ?_, ?_⟩
    · intro h; have := congrFun h 1; rw [hx1] at this; linarith
    · intro h; have := congrFun h 1; rw [hx1] at this; linarith [abs_le.1 hvk1]
  have hB : x' ∈ segment ℝ (v (n - 1)) (v 0) ∧ x' ≠ v (n - 1) ∧ x' ≠ v 0 := by
    obtain ⟨u, α, β, h1, h2⟩ := hpl (n - 1) (by omega)
    have hcn : cycSucc n (n - 1) = 0 := by simp [cycSucc, show ¬ (n - 1 + 1 < n) by omega]
    rw [hcn, hPn, sub_zero] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply hd₂0
      simpa using h1
    have hu : u = α⁻¹ • P 0 := by rw [h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hμ : v 0 - v (n - 1) = ((α + t * β) * α⁻¹) • P 0 := by
      rw [hv, stackVertex_sub, hPn, sub_zero, h2, ← smul_smul, ← hu, add_smul, mul_smul, ← h1]
    have hxl : x' - v (n - 1) = ((-δ - v (n - 1) 1) / P 0 1) • P 0 := by rw [hx']; abel
    have hbtw : (v (n - 1) 1 - x' 1) * (v 0 1 - x' 1) < 0 := by
      rw [hx'1]; exact mul_neg_of_pos_of_neg (by linarith [abs_le.1 hvn1]) (by linarith)
    have hmem := mem_openSegment_of_coord hμ hxl hbtw
    refine ⟨openSegment_subset_segment ℝ _ _ hmem, ?_, ?_⟩
    · intro h; have := congrFun h 1; rw [hx'1] at this; linarith [abs_le.1 hvn1]
    · intro h; have := congrFun h 1; rw [hx'1] at this; linarith
  obtain ⟨hWnd, hW, hWQ⟩ := wallPath_facts hδ hx1 hx0 hx'1 hx'0
  have hfar : ∀ i, i + 1 < k → ∀ y ∈ segment ℝ (v i) (v (i + 1)), δ < ‖y‖ := by
    intro i hik y hye
    obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hye
    have hzK : s • P i + u • P (i + 1) ∈ K :=
      mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), ⟨s, u, hs, hu, hsu, rfl⟩⟩
    have hz := hρK _ hzK
    have hdiff : s • v i + u • v (i + 1) - (s • P i + u • P (i + 1)) =
        s • (t • w i) + u • (t • w (i + 1)) := by
      simp only [hv, stackVertex]; module
    have hdn : ‖s • (t • w i) + u • (t • w (i + 1))‖ ≤ δ / 4 := by
      have h1 := htw i (by omega)
      have h2 := htw (i + 1) (by omega)
      calc ‖s • (t • w i) + u • (t • w (i + 1))‖
          ≤ ‖s • (t • w i)‖ + ‖u • (t • w (i + 1))‖ := norm_add_le _ _
        _ = s * ‖t • w i‖ + u * ‖t • w (i + 1)‖ := by
          rw [norm_smul s, norm_smul u, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
            abs_of_nonneg hu]
        _ ≤ δ / 4 := by nlinarith
    have := norm_sub_norm_le (s • P i + u • P (i + 1)) (s • v i + u • v (i + 1))
    rw [norm_sub_rev, hdiff] at this
    linarith
  have hOut := outerPath_inter_box (by omega) hδ.le hx1 hx'1 hvA hvB hfar
  set G := (List.range (k - 2)).map (fun i => v (i + 1)) with hG
  have hF : (List.range k).map v = v 0 :: (G ++ [v (k - 1)]) := by
    have := map_range_eq_cons_append v (k - 2)
    rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at this
    exact this
  have hmeet : pathSet (x :: ([![-δ, δ], ![-δ, -δ]] ++ [x'])) ∩
      pathSet (x' :: v 0 :: (G ++ [v (k - 1), x])) ⊆ {x, x'} := by
    rintro y ⟨hy1, hy2⟩
    have hy2' : y ∈ pathSet (x' :: ((List.range k).map v ++ [x])) := by
      rw [hF]; simpa using hy2
    rcases hOut y hy2' (hWQ hy1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have key : ∀ (C C₀ C₁ : List (Fin 2 → ℝ)) (c₀ c₁ : Fin 2 → ℝ),
      IsSimplePolygon (v 0 :: (G ++ v (k - 1) :: C)) → C = c₀ :: C₀ → C = C₁ ++ [c₁] →
      x ∈ segment ℝ (v (k - 1)) c₀ → x ≠ c₀ → x' ∈ segment ℝ c₁ (v 0) → x' ≠ c₁ →
      IsSimplePolygon (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t) := by
    intro C C₀ C₁ c₀ c₁ hPi hC₀ hC₁ hxs hxc hx's hx'c
    have := hPi.wallReplace hC₀ hC₁ hxs hA.2.1 hxc hx's hx'c hB.2.2 hWnd hW hmeet
    rw [stackPolygon_wall, ← hv, hF]
    simpa using this
  refine ⟨?_, by omega, hkn, hx1, hx0, hx'1, hx'0, hA.1, hB.1, hOut, hvA, hvB⟩
  rcases ht0.eq_or_lt with h0 | h0
  · -- the bottom: the merged polygon
    subst h0
    have hvk : v k = 0 := by rw [hvrun k (Or.inl rfl), zero_smul]
    have hvn : v (n - 1) = v k := by rw [hvrun (n - 1) (Or.inr rfl), zero_smul, hvk]
    have hPi : stackPolygon (k + 1) P w 0 = v 0 :: (G ++ v (k - 1) :: [v k]) := by
      rw [stackPolygon, List.range_succ, List.map_append, ← hv, hF]; simp
    rw [hPi] at hM
    exact key [v k] [] [] (v k) (v k) hM rfl rfl hA.1 hA.2.2 (hvn ▸ hB.1) (hvn ▸ hB.2.1)
  · -- positive heights: the stack polygon
    have hPt := hsimple t ⟨h0, htδ.trans hδb.le⟩
    set C := (List.range (n - k)).map (fun i => v (k + i)) with hC
    have hPi : stackPolygon n P w t = v 0 :: (G ++ v (k - 1) :: C) := by
      rw [stackPolygon, show n = k + (n - k) by omega, List.range_add, List.map_append, ← hv,
        hF, List.map_map]
      simp [hC, Function.comp_def]
    rw [hPi] at hPt
    have hC₀ : C = v k :: (List.range (n - k - 1)).map (fun i => v (k + (i + 1))) := by
      rw [hC, show n - k = n - k - 1 + 1 by omega, List.range_succ_eq_map]
      simp [Function.comp_def]
    have hC₁ : C = (List.range (n - k - 1)).map (fun i => v (k + i)) ++ [v (n - 1)] := by
      rw [hC, show n - k = n - k - 1 + 1 by omega, List.range_succ]
      simp [show k + (n - k - 1) = n - 1 by omega]
    exact key C _ _ _ _ hPt hC₀ hC₁ hA.1 hA.2.2 hB.1 hB.2.1

/-- **The box cut at one height** (`exists_wallBox`): the walled polygon at height `t` is simple;
its crossing points `x` (vertex `k`) and `x'` (vertex `k + 3`) lie on the open top and bottom
sides of the box `[-δ, δ]²` and on the two cut edges of the level polygon; the outer path
`x', v₀, …, v_{k-1}, x` meets the box only in `x` and `x'`; the run vertices `k, …, n - 1` lie in
the box of radius `δ / 4`; and `v_{k-1}` lies above the box and `v₀` below it. -/
structure IsWallBox (n k : ℕ) (P w : ℕ → Fin 2 → ℝ) (δ t : ℝ) : Prop where
  simple : IsSimplePolygon (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t)
  two_le : 2 ≤ k
  lt : k < n
  x_one : stackVertex (wallBase P k δ) (wallDir P w k n) t k 1 = δ
  x_zero : |stackVertex (wallBase P k δ) (wallDir P w k n) t k 0| < δ
  x'_one : stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) 1 = -δ
  x'_zero : |stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) 0| < δ
  mem_seg : stackVertex (wallBase P k δ) (wallDir P w k n) t k ∈
    segment ℝ (stackVertex P w t (k - 1)) (stackVertex P w t k)
  mem_seg' : stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) ∈
    segment ℝ (stackVertex P w t (n - 1)) (stackVertex P w t 0)
  outer : ∀ y ∈ pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) ::
      ((List.range k).map (stackVertex P w t) ++
        [stackVertex (wallBase P k δ) (wallDir P w k n) t k])),
    y ∈ closedBall (0 : Fin 2 → ℝ) δ → y = stackVertex (wallBase P k δ) (wallDir P w k n) t k ∨
      y = stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)
  run : ∀ i, k ≤ i → i < n → ‖stackVertex P w t i‖ ≤ δ / 4
  above : δ < stackVertex P w t (k - 1) 1
  below : stackVertex P w t 0 1 < -δ

/-- **The box cut of a thin slab.** Let a planar stack with polygons simple on `(0, b]` have its
bottom vertices `k, …, n - 1` at the origin, the merged bottom polygon `P 0, …, P k` simple, the
two bottom edges at the origin in the closed upper and lower cones (`4 |y₀| ≤ ±y₁`) and all
velocities small (`4 ‖wᵢ‖ ≤ 1`). Then for all small `δ` the box `[-δ, δ]²` cuts every level
polygon of `[0, δ]` as in `IsWallBox`; in particular the walled polygon (`stackPolygon_wall`) is
simple at every height in `[0, δ]`, including the bottom. -/
theorem exists_wallBox {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → P i = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ Icc 0 δ, IsWallBox n k P w δ t := by
  obtain ⟨δ₀, hδ₀, hδb, h⟩ := exists_loopWallBox hb hkn hpl hsimple (hrun k le_rfl hkn)
    (hrun (n - 1) (by omega) (by omega)) hM hd₁ hd₂ hw
  refine ⟨δ₀, hδ₀, hδb, fun δ hδ hδδ₀ t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h δ hδ hδδ₀ t ht
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun i hki hin => ?_, h11, h12⟩
  rw [stackVertex, hrun i hki hin, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have := hw i hin
  nlinarith [norm_nonneg (w i), ht.2]

/-- **The walled polygons are simple at every height of a thin slab** (`exists_wallBox`). -/
theorem exists_wall_isSimplePolygon {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → P i = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ Icc 0 δ,
      IsSimplePolygon (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t) := by
  obtain ⟨δ₀, hδ₀, -, h⟩ := exists_wallBox hb hkn hpl hsimple hrun hM hd₁ hd₂ hw
  exact ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t ht => (h δ hδ hδδ₀ t ht).simple⟩

/-- **The walled stack of one loop bounds a ball.** Under the hypotheses of
`exists_loopWallBox`, for all small `δ` the walled stack of the loop over `[0, δ]` is planar with
simple polygons at every height, so its sphere, with any fillings of the bottom and top polygons,
bounds a PL 3-ball (`exists_stack_filling`). -/
theorem exists_loopWalledStack_filling {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) 0)) Da →
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) δ)) Db →
      ∃ B, IsPLBallFilling 3
        (stackSphere (k + 4) (wallBase P k δ) (wallDir P w k n) 0 δ Da Db) B := by
  obtain ⟨δ₀, hδ₀, -, hbox⟩ := exists_loopWallBox hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ Da Db hDa hDb => ?_⟩
  have hk3 : 3 ≤ k + 1 := by simpa [stackPolygon] using hM.three_le_length
  have hinjM : ∀ i < k + 1, ∀ j < k + 1, P i = P j → i = j := fun i hi j hj h =>
    List.inj_on_of_nodup_map hM.nodup (List.mem_range.2 hi) (List.mem_range.2 hj)
      (by simpa [stackVertex] using h)
  have h₁ : P (k - 1) 1 ≠ 0 := fun h => by
    have : P (k - 1) = 0 := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Pi.zero_apply]
        exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      · exact h
    exact absurd (hinjM (k - 1) (by omega) k (by omega) (this.trans hPk.symm)) (by omega)
  have h₂ : P 0 1 ≠ 0 := fun h => by
    have : P 0 = 0 := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Pi.zero_apply]
        exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      · exact h
    exact absurd (hinjM 0 (by omega) k (by omega) (this.trans hPk.symm)) (by omega)
  exact exists_stack_filling hδ (fun t ht => (hbox δ hδ hδδ₀ t ht).simple)
    (hpl.wall (by omega) hkn hPk hPn h₁ h₂ δ) hDa hDb

/-- **The walled stack bounds a ball.** Under the hypotheses of `exists_wall_isSimplePolygon`, for
all small `δ` the walled stack over `[0, δ]` is planar with simple polygons at every height, so its
sphere, with any fillings of the bottom and top polygons, bounds a PL 3-ball
(`exists_stack_filling`). -/
theorem exists_walledStack_filling {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → P i = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) 0)) Da →
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) δ)) Db →
      ∃ B, IsPLBallFilling 3
        (stackSphere (k + 4) (wallBase P k δ) (wallDir P w k n) 0 δ Da Db) B :=
  exists_loopWalledStack_filling hb hkn hpl hsimple (hrun k le_rfl hkn)
    (hrun (n - 1) (by omega) (by omega)) hM hd₁ hd₂ hw

end WalledSimple

end FCT.Geometry
