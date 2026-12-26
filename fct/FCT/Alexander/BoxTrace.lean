module

public import FCT.Alexander.BoxSide

/-!
# The trace of a run on a small cube is a PL circle

Part of the box cut of a stack with one run (`StackRunThinFillingNormal`,
`FCT.Alexander.BoxRun`), step 1 of the plan of the W3 brief §37a. Near the pinch the capped stack
meets the boundary of a small cube in a closed polygon: the left arc of the bottom box, the two
vertical segments traced by the crossing points, and the run chain at the top. This file shows
that this polygon is simple, by pulling simplicity back along a shear that flattens it into the
plane.

* **Pulling back simple polygons** (`IsSimplePolygon.of_map`): if the image of a vertex cycle
  under an affine map is a simple polygon, so is the cycle.
* **Simple paths** (`IsSimplePath`): distinct vertices, distinct edges meeting only in common
  ends. The chain of a polygon cut at two edge points is a simple path
  (`IsSimplePolygon.isSimplePath_chain`), and two simple paths with common ends and no other
  common point close up to a simple polygon (`IsSimplePolygon.of_join`).
* **The frame** (`isSimplePath_frame`): the path round the left of a box, outside it but for its
  ends.
* **The trace polygon** (`traceList`, `IsWallBox.isSimplePolygon_traceList`,
  `IsWallBox.polygonSet_traceList`): the trace of a run in normal form on the cube boundary, as a
  simple polygon of `ℝ³`, with its points by levels.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### Pulling back simple polygons -/

section Pullback

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine map separating the ends of a segment is injective on it: a point of the segment with
the image of the first end is the first end. -/
theorem eq_left_of_mem_segment_of_map_eq (f : E →ᵃ[ℝ] F) {a b y : E} (hab : f a ≠ f b)
    (hy : y ∈ segment ℝ a b) (h : f y = f a) : y = a := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨θ, -, rfl⟩ := hy
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at h
  have h' : θ • (f b - f a) = 0 := by
    rw [smul_sub, sub_eq_zero]
    calc θ • f b = (1 - θ) • f a + θ • f b - (1 - θ) • f a := by abel
      _ = θ • f a := by rw [h]; module
  rcases smul_eq_zero.1 h' with hθ | hθ
  · rw [hθ, AffineMap.lineMap_apply_zero]
  · exact absurd (sub_eq_zero.1 hθ).symm hab

/-- The same at the second end. -/
theorem eq_right_of_mem_segment_of_map_eq (f : E →ᵃ[ℝ] F) {a b y : E} (hab : f a ≠ f b)
    (hy : y ∈ segment ℝ a b) (h : f y = f b) : y = b :=
  eq_left_of_mem_segment_of_map_eq f (Ne.symm hab) (segment_symm ℝ a b ▸ hy) h

/-- **Pulling back simple polygons.** If the image of a vertex cycle under an affine map is a
simple polygon, so is the cycle: the map is injective on the vertices, and on each edge. -/
theorem IsSimplePolygon.of_map {l : List E} (f : E →ᵃ[ℝ] F) (h : IsSimplePolygon (l.map f)) :
    IsSimplePolygon l where
  three_le_length := by simpa using h.three_le_length
  nodup := h.nodup.of_map f
  segment_inter_subset := by
    intro e he e' he' hee' y ⟨hy, hy'⟩
    have hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := fun a ha b hb hab =>
      List.inj_on_of_nodup_map h.nodup ha hb hab
    have hfe : (f e.1, f e.2) ∈ cycleEdges (l.map f) := by
      rw [cycleEdges_map]; exact List.mem_map.2 ⟨e, he, rfl⟩
    have hfe' : (f e'.1, f e'.2) ∈ cycleEdges (l.map f) := by
      rw [cycleEdges_map]; exact List.mem_map.2 ⟨e', he', rfl⟩
    have hne : (f e.1, f e.2) ≠ (f e'.1, f e'.2) := fun heq => hee' (Prod.ext
      (hinj _ (fst_mem_of_mem_cycleEdges he) _ (fst_mem_of_mem_cycleEdges he') (Prod.mk.inj heq).1)
      (hinj _ (snd_mem_of_mem_cycleEdges he) _ (snd_mem_of_mem_cycleEdges he')
        (Prod.mk.inj heq).2))
    have hfy : f y ∈ segment ℝ (f e.1) (f e.2) := by
      rw [← image_segment]; exact mem_image_of_mem f hy
    have hfy' : f y ∈ segment ℝ (f e'.1) (f e'.2) := by
      rw [← image_segment]; exact mem_image_of_mem f hy'
    obtain ⟨hA, hB⟩ := h.segment_inter_subset _ hfe _ hfe' hne ⟨hfy, hfy'⟩
    have key : ∀ {a b : E}, y ∈ segment ℝ a b → f a ≠ f b → (f y = f a ∨ f y = f b) →
        y = a ∨ y = b := fun hy hab h => by
      rcases h with h | h
      · exact Or.inl (eq_left_of_mem_segment_of_map_eq f hab hy h)
      · exact Or.inr (eq_right_of_mem_segment_of_map_eq f hab hy h)
    exact ⟨key hy (h.fst_ne_snd hfe) hA, key hy' (h.fst_ne_snd hfe') hB⟩

end Pullback

/-! ### Simple paths -/

section Path

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A **simple path**: its vertices are distinct, and two distinct edges meet at most in common
ends. -/
def IsSimplePath (l : List E) : Prop :=
  l.Nodup ∧ ∀ e ∈ pathEdges l, ∀ f ∈ pathEdges l, e ≠ f →
    segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2}

/-- The first vertex of a simple path lies on an edge only as one of its ends. -/
theorem IsSimplePath.head_mem {x : E} {l : List E} (h : IsSimplePath (x :: l)) (hl : l ≠ [])
    {e : E × E} (he : e ∈ pathEdges (x :: l)) (hx : x ∈ segment ℝ e.1 e.2) : x = e.1 ∨ x = e.2 := by
  obtain ⟨z, hz⟩ := exists_mem_pathEdges_head x hl
  by_cases hez : e = (x, z)
  · rw [hez]; exact Or.inl rfl
  · exact (h.2 e he (x, z) hz hez ⟨hx, left_mem_segment ℝ _ _⟩).1

/-- The last vertex of a simple path lies on an edge only as one of its ends. -/
theorem IsSimplePath.last_mem {x : E} {l : List E} (h : IsSimplePath (l ++ [x])) (hl : l ≠ [])
    {e : E × E} (he : e ∈ pathEdges (l ++ [x])) (hx : x ∈ segment ℝ e.1 e.2) :
    x = e.1 ∨ x = e.2 := by
  obtain ⟨z, hz⟩ := exists_mem_pathEdges_last hl x
  by_cases hez : e = (z, x)
  · rw [hez]; exact Or.inr rfl
  · exact (h.2 e he (z, x) hz hez ⟨hx, right_mem_segment ℝ _ _⟩).1

/-- **The chain of a polygon cut at two edge points is a simple path.** Cut the edges `[f₁, c₀]`
and `[c₁, f₀]` of the simple polygon `f₀, G, f₁, C` (with `C` running from `c₀` to `c₁`) at
points `x` and `x'` that are not vertices: the chain `x, C, x'` is a simple path. Each of its
edges lies in an edge of the polygon, and contains a vertex of the polygon only as an end. -/
theorem IsSimplePolygon.isSimplePath_chain {f₀ f₁ c₀ c₁ x x' : E} {G C C₀ C₁ : List E}
    (h : IsSimplePolygon (f₀ :: (G ++ f₁ :: C))) (hC₀ : C = c₀ :: C₀) (hC₁ : C = C₁ ++ [c₁])
    (hx : x ∈ segment ℝ f₁ c₀) (hxf : x ≠ f₁) (hxc : x ≠ c₀)
    (hx' : x' ∈ segment ℝ c₁ f₀) (hx'c : x' ≠ c₁) (hx'f : x' ≠ f₀) :
    IsSimplePath (x :: (C ++ [x'])) := by
  classical
  set Pl := f₀ :: (G ++ f₁ :: C) with hPl
  set F : List E := f₀ :: (G ++ [f₁]) with hF
  have hPi : Pl = F ++ C := by simp [hPl, hF]
  have hnd := h.nodup
  rw [hPi] at hnd
  have hCnd : C.Nodup := hnd.sublist (List.sublist_append_right _ _)
  have hFC : ∀ y ∈ F, y ∉ C := fun y hy hyC => (List.nodup_append.1 hnd).2.2 y hy y hyC rfl
  have hf₁F : f₁ ∈ F := by simp [hF]
  have hf₀F : f₀ ∈ F := by simp [hF]
  have hc₀C : c₀ ∈ C := by simp [hC₀]
  have hc₁C : c₁ ∈ C := by simp [hC₁]
  have hCPl : ∀ y ∈ C, y ∈ Pl := fun y hy => by rw [hPi]; exact List.mem_append_right _ hy
  -- the edges of the polygon
  have hCe : ∀ y : E, pathEdges (C ++ [y]) = pathEdges C ++ [(c₁, y)] := fun y => by
    have h1 : C ++ [y] = C₁ ++ c₁ :: [y] := by rw [hC₁]; simp
    rw [h1, pathEdges_append_cons, ← hC₁]
    rfl
  have hCe' : ∀ y z : E, pathEdges (y :: (C ++ [z])) = (y, c₀) :: (pathEdges C ++ [(c₁, z)]) :=
    fun y z => by
      have h1 : y :: (C ++ [z]) = y :: c₀ :: (C₀ ++ [z]) := by rw [hC₀]; rfl
      have h2 : c₀ :: (C₀ ++ [z]) = C ++ [z] := by rw [hC₀]; rfl
      rw [h1, pathEdges_cons_cons, h2, hCe]
  have hcyc : cycleEdges Pl = pathEdges F ++ pathEdges (f₁ :: (C ++ [f₀])) := by
    rw [hPl, cycleEdges_cons, show f₀ :: (G ++ f₁ :: C ++ [f₀]) = (f₀ :: G) ++ f₁ :: (C ++ [f₀]) by
      simp, pathEdges_append_cons]
    simp [hF]
  have hPiA : (f₁, c₀) ∈ cycleEdges Pl := by
    rw [hcyc, hCe']; simp
  have hPiB : (c₁, f₀) ∈ cycleEdges Pl := by
    rw [hcyc, hCe']; simp
  have hPiC : ∀ e ∈ pathEdges C, e ∈ cycleEdges Pl := fun e he => by
    rw [hcyc, hCe']; simp [he]
  have hCfst : ∀ e ∈ pathEdges C, e.1 ∈ C := fun e he => fst_mem_of_mem_pathEdges he
  have hCsnd : ∀ e ∈ pathEdges C, e.2 ∈ C := fun e he => snd_mem_of_mem_pathEdges he
  have hAB : (f₁, c₀) ≠ (c₁, f₀) := fun e => hFC f₁ hf₁F (by rw [(Prod.mk.inj e).1]; exact hc₁C)
  -- the cut points are not vertices
  have hxPl : x ∉ Pl := fun hxPl => by
    rcases h.eq_or_eq_of_mem_segment hxPl hPiA hx with e | e
    · exact hxf e
    · exact hxc e
  have hx'Pl : x' ∉ Pl := fun hxPl => by
    rcases h.eq_or_eq_of_mem_segment hxPl hPiB hx' with e | e
    · exact hx'c e
    · exact hx'f e
  have hxx' : x ≠ x' := fun e => by
    obtain ⟨h1, -⟩ := h.segment_inter_subset _ hPiA _ hPiB hAB ⟨hx, e ▸ hx'⟩
    rcases h1 with e' | e'
    · exact hxf e'
    · exact hxc e'
  -- the two cut edges
  have hsA : segment ℝ x c₀ ⊆ segment ℝ f₁ c₀ :=
    (convex_segment f₁ c₀).segment_subset hx (right_mem_segment ℝ _ _)
  have hsB : segment ℝ c₁ x' ⊆ segment ℝ c₁ f₀ :=
    (convex_segment c₁ f₀).segment_subset (left_mem_segment ℝ _ _) hx'
  have hvA : ∀ v ∈ Pl, v ∈ segment ℝ x c₀ → v = x ∨ v = c₀ := fun v hv hvs => by
    rcases h.eq_or_eq_of_mem_segment hv hPiA (hsA hvs) with rfl | rfl
    · rw [segment_symm] at hx hvs
      exact absurd (eq_of_mem_segment_of_mem_segment hx hvs) hxf
    · exact Or.inr rfl
  have hvB : ∀ v ∈ Pl, v ∈ segment ℝ c₁ x' → v = c₁ ∨ v = x' := fun v hv hvs => by
    rcases h.eq_or_eq_of_mem_segment hv hPiB (hsB hvs) with rfl | rfl
    · exact Or.inl rfl
    · exact absurd (eq_of_mem_segment_of_mem_segment hx' hvs) hx'f
  have hvC : ∀ e ∈ pathEdges C, ∀ v ∈ Pl, v ∈ segment ℝ e.1 e.2 → v = e.1 ∨ v = e.2 :=
    fun e he v hv hvs => h.eq_or_eq_of_mem_segment hv (hPiC e he) hvs
  have close : ∀ (e f E' F' : E × E), E' ∈ cycleEdges Pl → F' ∈ cycleEdges Pl → E' ≠ F' →
      segment ℝ e.1 e.2 ⊆ segment ℝ E'.1 E'.2 → segment ℝ f.1 f.2 ⊆ segment ℝ F'.1 F'.2 →
      (∀ v ∈ Pl, v ∈ segment ℝ e.1 e.2 → v = e.1 ∨ v = e.2) →
      (∀ v ∈ Pl, v ∈ segment ℝ f.1 f.2 → v = f.1 ∨ v = f.2) →
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    intro e f E' F' hE hF' hEF hse hsf hve hvf y ⟨hye, hyf⟩
    obtain ⟨h1, -⟩ := h.segment_inter_subset E' hE F' hF' hEF ⟨hse hye, hsf hyf⟩
    have hyPl : y ∈ Pl := by
      rcases h1 with rfl | rfl
      · exact fst_mem_of_mem_cycleEdges hE
      · exact snd_mem_of_mem_cycleEdges hE
    exact ⟨hve y hyPl hye, hvf y hyPl hyf⟩
  refine ⟨?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hCnd, List.nodup_singleton _, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hxC => hxPl (hCPl x hxC), hxx'⟩
    · intro a ha b hb hab
      rw [List.mem_singleton.1 hb] at hab
      exact hx'Pl (hab ▸ hCPl a ha)
  · rw [hCe']
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro e (rfl | he | rfl) f (rfl | hf | rfl) hef
    · exact absurd rfl hef
    · exact close _ _ _ _ hPiA (hPiC f hf) (fun e' => hFC f₁ hf₁F (by
        rw [(Prod.mk.inj e').1]; exact hCfst f hf)) hsA subset_rfl hvA (hvC f hf)
    · exact close _ _ _ _ hPiA hPiB hAB hsA hsB hvA hvB
    · exact close _ _ _ _ (hPiC e he) hPiA (fun e' => hFC f₁ hf₁F (by
        rw [← (Prod.mk.inj e').1]; exact hCfst e he)) subset_rfl hsA (hvC e he) hvA
    · exact h.segment_inter_subset e (hPiC e he) f (hPiC f hf) hef
    · exact close _ _ _ _ (hPiC e he) hPiB (fun e' => hFC f₀ hf₀F (by
        rw [← (Prod.mk.inj e').2]; exact hCsnd e he)) subset_rfl hsB (hvC e he) hvB
    · exact close _ _ _ _ hPiB hPiA hAB.symm hsB hsA hvB hvA
    · exact close _ _ _ _ hPiB (hPiC f hf) (fun e' => hFC f₀ hf₀F (by
        rw [(Prod.mk.inj e').2]; exact hCsnd f hf)) hsB subset_rfl hvB (hvC f hf)
    · exact absurd rfl hef

/-- **Two simple paths with common ends and no other common point close up to a simple
polygon.** -/
theorem IsSimplePolygon.of_join {x x' : E} {A B : List E} (hA : IsSimplePath (x :: (A ++ [x'])))
    (hB : IsSimplePath (x' :: (B ++ [x])))
    (hmeet : pathSet (x :: (A ++ [x'])) ∩ pathSet (x' :: (B ++ [x])) ⊆ {x, x'})
    (h3 : 1 ≤ A.length + B.length) : IsSimplePolygon (x :: (A ++ x' :: B)) := by
  classical
  have hcyc : cycleEdges (x :: (A ++ x' :: B)) =
      pathEdges (x :: (A ++ [x'])) ++ pathEdges (x' :: (B ++ [x])) := by
    rw [cycleEdges_cons, show x :: (A ++ x' :: B ++ [x]) = (x :: A) ++ x' :: (B ++ [x]) by simp,
      pathEdges_append_cons]
    simp
  have hAx : (x :: (A ++ [x'])) = (x :: A) ++ [x'] := by simp
  have hBx : (x' :: (B ++ [x])) = (x' :: B) ++ [x] := by simp
  have hBnd : (x' :: (B ++ [x])).Nodup := hB.1
  have hBx' : ∀ b ∈ B, b ≠ x ∧ b ≠ x' := fun b hb => by
    simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or] at hBnd
    refine ⟨fun e => ?_, fun e => hBnd.1.1 (e ▸ hb)⟩
    rw [List.nodup_append] at hBnd
    exact hBnd.2.2.2 b hb x (List.mem_singleton_self _) e
  -- the ends lie on edges only as ends
  have hxA : ∀ e ∈ pathEdges (x :: (A ++ [x'])), x ∈ segment ℝ e.1 e.2 → x = e.1 ∨ x = e.2 :=
    fun e he hxe => hA.head_mem (by simp) he hxe
  have hx'A : ∀ e ∈ pathEdges (x :: (A ++ [x'])), x' ∈ segment ℝ e.1 e.2 →
      x' = e.1 ∨ x' = e.2 := fun e he hxe => by
    rw [hAx] at hA he
    exact hA.last_mem (by simp) he hxe
  have hx'B : ∀ e ∈ pathEdges (x' :: (B ++ [x])), x' ∈ segment ℝ e.1 e.2 →
      x' = e.1 ∨ x' = e.2 := fun e he hxe => hB.head_mem (by simp) he hxe
  have hxB : ∀ e ∈ pathEdges (x' :: (B ++ [x])), x ∈ segment ℝ e.1 e.2 → x = e.1 ∨ x = e.2 :=
    fun e he hxe => by
      rw [hBx] at hB he
      exact hB.last_mem (by simp) he hxe
  have cross : ∀ e ∈ pathEdges (x :: (A ++ [x'])), ∀ f ∈ pathEdges (x' :: (B ++ [x])),
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    intro e he f hf y ⟨hye, hyf⟩
    rcases hmeet ⟨segment_subset_pathSet he hye, segment_subset_pathSet hf hyf⟩ with rfl | rfl
    · exact ⟨hxA e he hye, hxB f hf hyf⟩
    · exact ⟨hx'A e he hye, hx'B f hf hyf⟩
  refine ⟨by simp; omega, ?_, fun e he f hf hef => ?_⟩
  · rw [show x :: (A ++ x' :: B) = (x :: (A ++ [x'])) ++ B by simp, List.nodup_append]
    refine ⟨hA.1, (List.nodup_cons.1 (hBx ▸ hBnd |>.sublist
      (List.sublist_append_left _ _))).2, fun a ha b hb hab => ?_⟩
    subst hab
    rcases hmeet ⟨mem_pathSet_of_mem ha, mem_pathSet_of_mem (by simp [hb])⟩ with e | e
    · exact (hBx' a hb).1 e
    · exact (hBx' a hb).2 e
  · rw [hcyc, List.mem_append] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hA.2 e he f hf hef
    · exact cross e he f hf
    · rw [inter_comm, inter_comm {e.1, e.2}]; exact cross f hf e he
    · exact hB.2 e he f hf hef

end Path

/-! ### The frame of the box -/

section Frame

/-- **The frame round the left of the box** `[-δ, δ]²`: from a point `X'` of the open bottom side
left along the bottom line through `F₁` to the corner `F₂ = (-3δ, -δ)`, up to `F₃ = (-3δ, δ)`,
and right along the top line through `F₄` to a point `X` of the open top side. It is a simple
path, and it meets the closed box only on the box boundary. -/
theorem isSimplePath_frame {X X' F₁ F₂ F₃ F₄ : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hX1 : X 1 = δ)
    (hX0 : |X 0| < δ) (hX'1 : X' 1 = -δ) (hX'0 : |X' 0| < δ) (hF₁1 : F₁ 1 = -δ)
    (hF₁0 : -(3 * δ) < F₁ 0) (hF₁0' : F₁ 0 < -δ) (hF₂0 : F₂ 0 = -(3 * δ)) (hF₂1 : F₂ 1 = -δ)
    (hF₃0 : F₃ 0 = -(3 * δ)) (hF₃1 : F₃ 1 = δ) (hF₄1 : F₄ 1 = δ) (hF₄0 : -(3 * δ) < F₄ 0)
    (hF₄0' : F₄ 0 < -δ) :
    IsSimplePath (X' :: ([F₁, F₂, F₃, F₄] ++ [X])) ∧
      ∀ y ∈ pathSet (X' :: ([F₁, F₂, F₃, F₄] ++ [X])), y ∈ closedBall (0 : Fin 2 → ℝ) δ →
        y ∈ sphere (0 : Fin 2 → ℝ) δ := by
  have hX0' := abs_lt.1 hX0
  have hX'0' := abs_lt.1 hX'0
  have hne : ∀ {y z : Fin 2 → ℝ} (j : Fin 2), y j ≠ z j → y ≠ z := fun j h e => h (e ▸ rfl)
  have hext : ∀ {y z : Fin 2 → ℝ}, y 0 = z 0 → y 1 = z 1 → y = z := fun h0 h1 => by
    ext j; fin_cases j
    · exact h0
    · exact h1
  have he : pathEdges (X' :: ([F₁, F₂, F₃, F₄] ++ [X])) =
      [(X', F₁), (F₁, F₂), (F₂, F₃), (F₃, F₄), (F₄, X)] := by simp
  -- the five edges by coordinates
  have s1 : ∀ y ∈ segment ℝ X' F₁, y 1 = -δ ∧ F₁ 0 ≤ y 0 := fun y hy => by
    refine ⟨segment_apply_eq hX'1 hF₁1 hy, ?_⟩
    rw [segment_symm] at hy
    exact (apply_mem_Icc_of_mem_segment hy 0 (by linarith)).1
  have s2 : ∀ y ∈ segment ℝ F₁ F₂, y 1 = -δ ∧ y 0 ≤ F₁ 0 := fun y hy => by
    refine ⟨segment_apply_eq hF₁1 hF₂1 hy, ?_⟩
    rw [segment_symm] at hy
    exact (apply_mem_Icc_of_mem_segment hy 0 (by linarith)).2
  have s3 : ∀ y ∈ segment ℝ F₂ F₃, y 0 = -(3 * δ) := fun y hy => segment_apply_eq hF₂0 hF₃0 hy
  have s4 : ∀ y ∈ segment ℝ F₃ F₄, y 1 = δ ∧ y 0 ≤ F₄ 0 := fun y hy =>
    ⟨segment_apply_eq hF₃1 hF₄1 hy, (apply_mem_Icc_of_mem_segment hy 0 (by linarith)).2⟩
  have s5 : ∀ y ∈ segment ℝ F₄ X, y 1 = δ ∧ F₄ 0 ≤ y 0 := fun y hy =>
    ⟨segment_apply_eq hF₄1 hX1 hy, (apply_mem_Icc_of_mem_segment hy 0 (by linarith)).1⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_or]
    repeat' constructor
    all_goals first
      | exact hne 0 (by linarith)
      | exact hne 1 (by linarith)
      | exact not_false
  · rw [he]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl | rfl) f (rfl | rfl | rfl | rfl | rfl) hef y ⟨hy1, hy2⟩ <;>
      simp only [ne_eq, not_true_eq_false] at hef
    · have := s1 y hy1; have := s2 y hy2
      have e : y = F₁ := hext (by linarith) (by linarith)
      exact ⟨Or.inr e, Or.inl e⟩
    · have := s1 y hy1; have := s3 y hy2; linarith
    · have := s1 y hy1; have := s4 y hy2; linarith
    · have := s1 y hy1; have := s5 y hy2; linarith
    · have := s2 y hy1; have := s1 y hy2
      have e : y = F₁ := hext (by linarith) (by linarith)
      exact ⟨Or.inl e, Or.inr e⟩
    · have := s2 y hy1; have := s3 y hy2
      have e : y = F₂ := hext (by linarith) (by linarith)
      exact ⟨Or.inr e, Or.inl e⟩
    · have := s2 y hy1; have := s4 y hy2; linarith
    · have := s2 y hy1; have := s5 y hy2; linarith
    · have := s3 y hy1; have := s1 y hy2; linarith
    · have := s3 y hy1; have := s2 y hy2
      have e : y = F₂ := hext (by linarith) (by linarith)
      exact ⟨Or.inl e, Or.inr e⟩
    · have := s3 y hy1; have := s4 y hy2
      have e : y = F₃ := hext (by linarith) (by linarith)
      exact ⟨Or.inr e, Or.inl e⟩
    · have := s3 y hy1; have := s5 y hy2; linarith
    · have := s4 y hy1; have := s1 y hy2; linarith
    · have := s4 y hy1; have := s2 y hy2; linarith
    · have := s4 y hy1; have := s3 y hy2
      have e : y = F₃ := hext (by linarith) (by linarith)
      exact ⟨Or.inl e, Or.inr e⟩
    · have := s4 y hy1; have := s5 y hy2
      have e : y = F₄ := hext (by linarith) (by linarith)
      exact ⟨Or.inr e, Or.inl e⟩
    · have := s5 y hy1; have := s1 y hy2; linarith
    · have := s5 y hy1; have := s2 y hy2; linarith
    · have := s5 y hy1; have := s3 y hy2; linarith
    · have := s5 y hy1; have := s4 y hy2
      have e : y = F₄ := hext (by linarith) (by linarith)
      exact ⟨Or.inl e, Or.inr e⟩
  · intro y hy hyQ
    have hyQ' := (norm_le_iff_two hδ.le).1 (mem_closedBall_zero_iff.1 hyQ)
    have hab : |δ| = δ := abs_of_pos hδ
    have hon : |y 1| = δ → y ∈ sphere (0 : Fin 2 → ℝ) δ := fun h =>
      (mem_sphere_zero_two hδ).2 ⟨hyQ', Or.inr h⟩
    simp only [List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton,
      mem_union, mem_singleton_iff] at hy
    rcases hy with hy | hy | hy | hy | hy | rfl
    · exact hon (by rw [(s1 y hy).1, abs_neg, hab])
    · exact hon (by rw [(s2 y hy).1, abs_neg, hab])
    · exfalso
      have := (abs_le.1 hyQ'.1).1
      rw [s3 y hy] at this
      linarith
    · exact hon (by rw [(s4 y hy).1, hab])
    · exact hon (by rw [(s5 y hy).1, hab])
    · exact hon (by rw [hX1, hab])

end Frame

/-! ### The trace polygon -/

section Trace

/-- The plane at height `t` in `ℝ³`, as the affine map `y ↦ (t, y)`. -/
noncomputable def levelAffine (t : ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun y := Fin.cons t y
  linear := (prismCLE 2).toLinearMap ∘ₗ LinearMap.inr ℝ ℝ (Fin 2 → ℝ)
  map_vadd' p v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem levelAffine_apply (t : ℝ) (y : Fin 2 → ℝ) :
    levelAffine t y = (Fin.cons t y : Fin 3 → ℝ) := rfl

theorem mem_image_levelAffine {t : ℝ} {Y : Set (Fin 2 → ℝ)} {p : Fin 3 → ℝ} :
    p ∈ levelAffine t '' Y ↔ p 0 = t ∧ Fin.tail p ∈ Y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [levelAffine_apply] using hy
  · rintro ⟨h0, hy⟩
    refine ⟨Fin.tail p, hy, ?_⟩
    rw [levelAffine_apply, ← h0, Fin.cons_self_tail]

/-- A segment of a level. -/
theorem mem_segment_levelAffine_iff {t : ℝ} {a b : Fin 2 → ℝ} {p : Fin 3 → ℝ} :
    p ∈ segment ℝ (levelAffine t a) (levelAffine t b) ↔ p 0 = t ∧ Fin.tail p ∈ segment ℝ a b := by
  rw [← image_segment, mem_image_levelAffine]

/-- **A segment between two levels traced by a point moving affinely**: if `x t = a + t • u`, the
segment from `(0, x 0)` to `(δ, x δ)` is the set of points `(t, x t)`, `t ∈ [0, δ]`. -/
theorem mem_segment_levelAffine_iff_of_affine {δ : ℝ} (hδ : 0 < δ) {x : ℝ → Fin 2 → ℝ}
    {a u : Fin 2 → ℝ} (hx : ∀ t, x t = a + t • u) (p : Fin 3 → ℝ) :
    p ∈ segment ℝ (levelAffine 0 (x 0)) (levelAffine δ (x δ)) ↔
      p 0 ∈ Icc 0 δ ∧ Fin.tail p = x (p 0) := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    simp only [AffineMap.lineMap_apply_module, levelAffine_apply, hx]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp; nlinarith [hθ.1]
    · simp; nlinarith [hθ.2]
    · ext j
      simp [Fin.tail]
      ring
  · rintro ⟨hp0, hpt⟩
    refine ⟨p 0 / δ, ⟨div_nonneg hp0.1 hδ.le, (div_le_one hδ).2 hp0.2⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, levelAffine_apply]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      field_simp
    · have := congrFun hpt j
      simp only [Fin.tail, hx] at this
      simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul, hx, this]
      field_simp
      ring

/-- The **shear flattening the trace**: `(t, y) ↦ y + (2t - 2δ) e₀`. It is the identity on the
level `δ` and moves the level `0` by `-2δ` along the first axis. -/
noncomputable def traceShear (δ : ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p 1 + 2 * p 0 - 2 * δ, p 2]
  linear :=
    { toFun := fun p => ![p 1 + 2 * p 0, p 2]
      map_add' := fun p q => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c p => by ext j; fin_cases j <;> simp; ring }
  map_vadd' p v := by ext j; fin_cases j <;> simp; ring

theorem traceShear_levelAffine_self (δ : ℝ) (y : Fin 2 → ℝ) :
    traceShear δ (levelAffine δ y) = y := by
  ext j; fin_cases j <;> simp [traceShear, levelAffine_apply, Fin.cons_one]
  rfl

theorem traceShear_levelAffine_zero (δ : ℝ) (y : Fin 2 → ℝ) :
    traceShear δ (levelAffine 0 y) = ![y 0 - 2 * δ, y 1] := by
  ext j; fin_cases j <;> simp [traceShear, levelAffine_apply, Fin.cons_one]
  rfl

/-- The **trace polygon** of the box cut of a run in normal form on the boundary of the cube
`[-δ, δ]³`: the crossing point `(δ, x_δ)`, the run chain at height `δ`, the crossing point
`(δ, x'_δ)`, down the vertical segment to `(0, x'_0)`, the left arc of the bottom box at height
`0`, and up the other vertical segment from `(0, x_0)`. -/
noncomputable def traceList (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ : ℝ) : List (Fin 3 → ℝ) :=
  levelAffine δ (wallCross P w k n δ δ) ::
    (((List.range (n - k)).map (fun i => stackVertex P w δ (k + i))).map (levelAffine δ) ++
      levelAffine δ (wallCross' P w k n δ δ) ::
        [levelAffine 0 (wallCross' P w k n δ 0), levelAffine 0 ![-δ, -δ],
          levelAffine 0 ![-δ, δ], levelAffine 0 (wallCross P w k n δ 0)])

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ : ℝ}

theorem wallCross_eq (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ t : ℝ) :
    wallCross P w k n δ t = wallBase P k δ k + t • wallDir P w k n k := rfl

theorem wallCross'_eq (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ t : ℝ) :
    wallCross' P w k n δ t = wallBase P k δ (k + 3) + t • wallDir P w k n (k + 3) := rfl

/-- **The points of the trace polygon, by levels**: at height `δ` the run chain, at height `0` the
left arc of the box, and in between the two crossing points. -/
theorem mem_polygonSet_traceList (hδ : 0 < δ) (p : Fin 3 → ℝ) :
    p ∈ polygonSet (traceList P w k n δ) ↔ (p 0 = δ ∧ Fin.tail p ∈
        pathSet (wallCross P w k n δ δ :: ((List.range (n - k)).map
          (fun i => stackVertex P w δ (k + i)) ++ [wallCross' P w k n δ δ]))) ∨
      (p 0 = 0 ∧ Fin.tail p ∈ boxArc (wallCross P w k n δ 0) (wallCross' P w k n δ 0) (-δ) δ) ∨
      (p 0 ∈ Icc 0 δ ∧ (Fin.tail p = wallCross P w k n δ (p 0) ∨
        Fin.tail p = wallCross' P w k n δ (p 0))) := by
  have hx := mem_segment_levelAffine_iff_of_affine hδ (wallCross_eq P w k n δ) p
  have hx' := mem_segment_levelAffine_iff_of_affine hδ (wallCross'_eq P w k n δ) p
  set x := wallCross P w k n δ
  set x' := wallCross' P w k n δ
  set C := (List.range (n - k)).map (fun i => stackVertex P w δ (k + i))
  have hsplit : polygonSet (traceList P w k n δ) =
      pathSet ((x δ :: (C ++ [x' δ])).map (levelAffine δ)) ∪
        (segment ℝ (levelAffine 0 (x' 0)) (levelAffine δ (x' δ)) ∪
          (segment ℝ (levelAffine 0 (x' 0)) (levelAffine 0 ![-δ, -δ]) ∪
            segment ℝ (levelAffine 0 ![-δ, -δ]) (levelAffine 0 ![-δ, δ]) ∪
            segment ℝ (levelAffine 0 ![-δ, δ]) (levelAffine 0 (x 0)) ∪
            segment ℝ (levelAffine 0 (x 0)) (levelAffine δ (x δ)))) := by
    rw [traceList, polygonSet, show levelAffine δ (x δ) :: (C.map (levelAffine δ) ++
        levelAffine δ (x' δ) :: [levelAffine 0 (x' 0), levelAffine 0 ![-δ, -δ],
          levelAffine 0 ![-δ, δ], levelAffine 0 (x 0)] ++ [levelAffine δ (x δ)]) =
        (levelAffine δ (x δ) :: C.map (levelAffine δ)) ++ levelAffine δ (x' δ) ::
          [levelAffine 0 (x' 0), levelAffine 0 ![-δ, -δ], levelAffine 0 ![-δ, δ],
            levelAffine 0 (x 0), levelAffine δ (x δ)] by simp,
      pathSet_append_cons]
    congr 1
    · congr 1
      simp
    · simp only [pathSet_cons_cons, pathSet_singleton, segment_symm ℝ (levelAffine δ (x' δ))]
      ext p
      simp only [mem_union, mem_singleton_iff]
      constructor
      · rintro (h | h | h | h | h | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inr (right_mem_segment ℝ _ _))
      · rintro (h | ((h | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rw [hsplit, pathSet_map]
  simp only [mem_union, mem_image_levelAffine, mem_segment_levelAffine_iff, hx, hx', boxArc_eq]
  rw [segment_symm ℝ (x' 0), segment_symm ℝ ![-δ, -δ] ![-δ, δ], segment_symm ℝ ![-δ, δ] (x 0)]
  constructor
  · rintro (h | h | ((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.1, Or.inr h.2⟩)
    · exact Or.inr (Or.inl ⟨h.1, Or.inr h.2⟩)
    · exact Or.inr (Or.inl ⟨h.1, Or.inl (Or.inr h.2)⟩)
    · exact Or.inr (Or.inl ⟨h.1, Or.inl (Or.inl h.2)⟩)
    · exact Or.inr (Or.inr ⟨h.1, Or.inl h.2⟩)
  · rintro (h | ⟨h0, (h | h) | h⟩ | ⟨h0, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h0, h⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨h0, h⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨h0, h⟩))))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, h⟩))
    · exact Or.inr (Or.inl ⟨h0, h⟩)

/-- The run chain `v_k, …, v_{n-1}` from its first vertex. -/
theorem runChain_eq_cons (v : ℕ → Fin 2 → ℝ) (hkn : k < n) :
    (List.range (n - k)).map (fun i => v (k + i)) =
      v k :: (List.range (n - k - 1)).map (fun i => v (k + (i + 1))) := by
  rw [show n - k = n - k - 1 + 1 by omega, List.range_succ_eq_map]
  simp [Function.comp_def]

/-- The run chain `v_k, …, v_{n-1}` up to its last vertex. -/
theorem runChain_eq_append (v : ℕ → Fin 2 → ℝ) (hkn : k < n) :
    (List.range (n - k)).map (fun i => v (k + i)) =
      (List.range (n - k - 1)).map (fun i => v (k + i)) ++ [v (n - 1)] := by
  rw [show n - k = n - k - 1 + 1 by omega, List.range_succ]
  simp [show k + (n - k - 1) = n - 1 by omega]

/-- The level polygon of a box cut, split into the outer vertices and the run chain. -/
theorem IsWallBox.stackPolygon_eq {t : ℝ} (h : IsWallBox n k P w δ t) :
    stackPolygon n P w t = stackVertex P w t 0 ::
      ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++ stackVertex P w t (k - 1) ::
        (List.range (n - k)).map (fun i => stackVertex P w t (k + i))) := by
  have hk := h.two_le
  have hkn := h.lt
  set v := stackVertex P w t with hv
  set C := (List.range (n - k)).map (fun i => v (k + i)) with hC
  rw [stackPolygon, show n = k + (n - k) by omega, List.range_add, List.map_append, ← hv,
    h.list_eq, List.map_map]
  simp [hC, Function.comp_def]
  exact ⟨rfl, rfl⟩

/-- **The trace polygon is simple** (`traceList`). The shear `traceShear` flattens it onto the run
chain at height `δ`, closed up by the frame round the left of the box (`isSimplePath_frame`). The
chain is a simple path, as part of the level-`δ` polygon cut at the crossing points
(`IsSimplePolygon.isSimplePath_chain`), and it meets the frame only in the crossing points, since
it lies in the closed box and meets its boundary only there. -/
theorem IsWallBox.isSimplePolygon_traceList (h0 : IsWallBox n k P w δ 0)
    (hδ' : IsWallBox n k P w δ δ) (hδ : 0 < δ) (hP : IsSimplePolygon (stackPolygon n P w δ)) :
    IsSimplePolygon (traceList P w k n δ) := by
  refine IsSimplePolygon.of_map (traceShear δ) ?_
  have hk := hδ'.two_le
  have hkn := hδ'.lt
  have cut := hδ'.isBoxCut hδ
  set v := stackVertex P w δ with hv
  set x := wallCross P w k n δ with hxd
  set x' := wallCross' P w k n δ with hx'd
  set C := (List.range (n - k)).map (fun i => v (k + i)) with hC
  have hmap : (traceList P w k n δ).map (traceShear δ) = x δ :: (C ++ x' δ ::
      [![x' 0 0 - 2 * δ, x' 0 1], ![-δ - 2 * δ, -δ], ![-δ - 2 * δ, δ],
        ![x 0 0 - 2 * δ, x 0 1]]) := by
    simp only [traceList, List.map_cons, List.map_append, List.map_map, Function.comp_def,
      traceShear_levelAffine_self, traceShear_levelAffine_zero, List.map_nil]
    simp [hC]
    exact ⟨rfl, rfl⟩
  rw [hmap]
  have h0x1 : x 0 1 = δ := h0.x_one
  have h0x0' : |x 0 0| < δ := h0.x_zero
  have h0x0 := abs_lt.1 h0x0'
  have h0x'1 : x' 0 1 = -δ := h0.x'_one
  have h0x'0' : |x' 0 0| < δ := h0.x'_zero
  have h0x'0 := abs_lt.1 h0x'0'
  have hx1 : x δ 1 = δ := hδ'.x_one
  have hx'1 : x' δ 1 = -δ := hδ'.x'_one
  have hne : ∀ {y z : Fin 2 → ℝ} (j : Fin 2), y j ≠ z j → y ≠ z := fun j h e => h (e ▸ rfl)
  have hrun : ∀ i, k ≤ i → i < n → |v i 1| < δ := fun i hi hin =>
    (abs_apply_le_norm_two _ 1).trans_lt ((hδ'.run i hi hin).trans_lt (by linarith))
  have hframe := isSimplePath_frame (X := x δ) (X' := x' δ) (F₁ := ![x' 0 0 - 2 * δ, x' 0 1])
    (F₂ := ![-δ - 2 * δ, -δ]) (F₃ := ![-δ - 2 * δ, δ]) (F₄ := ![x 0 0 - 2 * δ, x 0 1]) hδ hx1
    hδ'.x_zero hx'1 hδ'.x'_zero (by simpa using h0x'1)
    (by simp; linarith) (by simp; linarith)
    (by simp; ring) (by simp) (by simp; ring) (by simp) (by simpa using h0x1)
    (by simp; linarith) (by simp; linarith)
  refine IsSimplePolygon.of_join ?_ hframe.1 ?_ (by simp)
  · have hP' := hP
    rw [hδ'.stackPolygon_eq] at hP'
    refine hP'.isSimplePath_chain (runChain_eq_cons v hkn) (runChain_eq_append v hkn)
      hδ'.mem_seg (hne 1 ?_) (hne 1 ?_) hδ'.mem_seg' (hne 1 ?_) (hne 1 ?_)
    · rw [hx1]; exact (hδ'.above).ne
    · rw [hx1]; exact (lt_of_abs_lt (hrun k le_rfl hkn)).ne'
    · rw [hx'1]
      exact (neg_lt_of_abs_lt (hrun (n - 1) (by omega) (by omega))).ne
    · rw [hx'1]; exact (hδ'.below).ne'
  · rintro y ⟨hyK, hyF⟩
    exact cut.inner_sphere ⟨hyK, hframe.2 y hyF (cut.inner hyK)⟩

end Trace

end FCT.Geometry
