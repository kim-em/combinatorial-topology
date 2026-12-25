module

public import FCT.Alexander.WalledRimStack

/-!
# The vertex-free base case with closed ends

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the base
pieces of the walled induction (`FCT.Alexander.PetalWalled`, W3 brief §39b, step 3c). The
vertex-free base case (AX48, `exists_isPLBallFilling_of_vertexFree`) fills a PL sphere `S` lying in
an open slab `a < ℓ < b` without vertex heights, inside a triangulated sphere and finitely many
disjoint planar caps. The base pieces of the walled induction lie in a closed slab `[a, b]` whose
end levels carry vertices of the ambient complex, and meet those levels only in caps; the ambient
complex is a surface only in the open slab. This file proves the variant:

* **`IsLevelFamily.exists_good_above_of_loc`**: the tube argument upwards with a local inclusion.
* **`exists_isPLBallFilling_of_closedSlab_zero`** (first coordinate as height) and
  **`exists_isPLBallFilling_of_closedSlab`** (general height): let `K` be a finite complex with no
  vertex height in `(a, b)`, whose vertices at the heights `a`, `b` lie off the caps, and whose
  space is locally planar at its points in the open slab. A PL sphere `S` in the closed slab,
  meeting the levels `a`, `b` only in the caps of a cap family, with `S ⊆ |K| ∪ caps`, bounds a
  PL ball.

The tube through a point of `S` off the caps is the stack of a cross cycle of the open slab. Its
good levels reach a cap inside the slab, or the end level, where the polygon lies in `S`, hence in
the caps. A crossing edge ending at the end level would put a vertex of `K` into that polygon, so
the cycle crosses the whole closed interval of good levels, and it is a cross cycle of the faces
missing that interval (`awaySetComplex`), simple at every level. The capped stack is `S`
(`exists_isPLBallFilling_of_cappedStack`).

The hypothesis that the vertices at the end levels miss the caps is used only there. It fails for
the mixed caps of the walled design (box corners on their rims), where the end polygon of the tube
degenerates; see the W3 brief.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The tube argument upwards with a local inclusion -/

namespace IsLevelFamily

variable {T S : Set (Fin 3 → ℝ)} {P : ℝ → Set (Fin 3 → ℝ)} {u t : ℝ} {H : Finset ℝ}
  {C : Set (Fin 3 → ℝ)}

variable (hP : IsLevelFamily T P u t) (hSc : IsClosed S) (hCH : ∀ y ∈ C, heightZero y ∈ H)
  (hloc : ∀ y ∈ S, y ∉ C → y 0 ∈ Icc u t → ∃ O, IsOpen O ∧ y ∈ O ∧ T ∩ O ⊆ S)
include hP hSc hCH hloc

/-- **The good levels above a point of `S` off the caps**, with a local inclusion. -/
theorem exists_good_above_of_loc {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxP : x ∈ P (x 0))
    (hxH : x 0 ∉ H) (hx : x 0 ∈ Icc u t) :
    (∀ s ∈ Icc (x 0) t, P s ⊆ S) ∨
      ∃ β ∈ Ioo (x 0) t, (∀ s ∈ Icc (x 0) β, P s ⊆ S) ∧ P β ⊆ C := by
  have hsub : Icc (x 0) t ⊆ Icc u t := fun s hs => ⟨hx.1.trans hs.1, hs.2⟩
  have hx0 : P (x 0) ⊆ S :=
    hP.subset_of_inter_nonempty_of_loc hSc hCH hloc hx hxH ⟨x, hxP, hxS⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  obtain h | ⟨β, hβ, hall, hc⟩ := exists_end_above_of_good (g := fun s => P s ⊆ S)
    (c := fun s => P s ⊆ C) hx.2 hx0
    (fun s hs hg hc => by
      obtain ⟨y, hyP, hyC⟩ := not_subset.1 hc
      obtain ⟨δ, hδ, hδP⟩ :=
        hP.eventually_subset_of_loc hSc hCH hloc (hsub hs) hg hyP hyC
      exact ⟨δ, hδ, fun s' hs' hss => hδP s' (hsub hs') hss⟩)
    (fun s hs h => hP.subset_of_mem_closure hSc (A := Ico (x 0) s) (hsub ⟨hs.1.le, hs.2⟩)
      (fun s' hs' => hsub ⟨hs'.1, hs'.2.le.trans hs.2⟩)
      ((closure_Ico hs.1.ne).symm ▸ right_mem_Icc.2 hs.1.le) h)
  · exact Or.inl h
  · refine Or.inr ⟨β, ⟨lt_of_le_of_ne hβ.1 fun he => hxC (hc (he ▸ hxP)), hβ.2⟩, hall, hc⟩

end IsLevelFamily

/-! ### The closed slab in coordinates -/

section Coordinates

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- **The vertex-free base case with closed ends** (first coordinate as height). Let `K` be a
finite complex with no vertex height in `(a, b)`, whose vertices at the heights `a`, `b` miss the
caps, and whose space is locally planar at its points with heights in `(a, b)`. Let `S` be a PL
sphere in the closed slab `a ≤ x₀ ≤ b` with a cap family `𝓔`, meeting the levels `a`, `b` only in
the caps, with `S ⊆ |K| ∪ ⋃ 𝓔`. Then `S` bounds a PL ball: it is the stack of a cross cycle of the
open slab, capped by two caps. -/
theorem exists_isPLBallFilling_of_closedSlab_zero (hKf : K.faces.Finite) {a b : ℝ}
    (hv : ∀ v ∈ K.vertices, v 0 ∉ Ioo a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) {𝓔 : Set (Set (Fin 3 → ℝ))}
    (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hvC : ∀ v ∈ K.vertices, (v 0 = a ∨ v 0 = b) → v ∉ ⋃₀ 𝓔)
    (hKl : ∀ x ∈ K.space, x 0 ∈ Ioo a b → IsLocallyPlanarAt K.space x)
    (hSab : ∀ x ∈ S, a ≤ x 0 ∧ x 0 ≤ b) (hends : ∀ x ∈ S, (x 0 = a ∨ x 0 = b) → x ∈ ⋃₀ 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) : ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  set Cl := ⋃₀ 𝓔 with hCl
  have hClc : IsClosed Cl := h𝓔.isClosed_sUnion
  have hClH : ∀ y ∈ Cl, heightZero y ∈ H := fun y hy => h𝓔.apply_mem hy
  -- a point of `S` off the cap heights, inside the open slab
  obtain ⟨x, hxS, hxH⟩ := exists_mem_apply_zero_notMem φ H
  have hxC : x ∉ Cl := fun h => hxH (hClH x h)
  have hxa : a < x 0 := lt_of_le_of_ne (hSab x hxS).1 fun h => hxC (hends x hxS (Or.inl h.symm))
  have hxb : x 0 < b := lt_of_le_of_ne (hSab x hxS).2 fun h => hxC (hends x hxS (Or.inr h))
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  -- the cross cycle of the open slab through `x`
  have hvs : ∀ u t, a < u → t < b → ∀ v ∈ K.vertices, heightZero v ∉ Icc u t :=
    fun u t hu ht v hvK hvI => hv v hvK ⟨by rw [heightZero_apply] at hvI; linarith [hvI.1],
      by rw [heightZero_apply] at hvI; linarith [hvI.2]⟩
  have hedge : ∀ s ∈ Ioo a b, IsSurfaceEdgeAt K heightZero s := fun s hs =>
    isSurfaceEdgeAt_of_isLocallyPlanarAt (by norm_num) hKf fun z hz hzs => by
      have hz0 : z 0 = s := hzs
      exact hKl z hz (hz0 ▸ hs)
  set u₀ := (a + x 0) / 2 with hu₀
  set t₀ := (x 0 + b) / 2 with ht₀
  have hau₀ : a < u₀ := by rw [hu₀]; linarith
  have hu₀x : u₀ < x 0 := by rw [hu₀]; linarith
  have hxt₀ : x 0 < t₀ := by rw [ht₀]; linarith
  have ht₀b : t₀ < b := by rw [ht₀]; linarith
  obtain ⟨m, Ec, hEc, hcomp⟩ := connectedComponentIn_slab_eq_crossSide_of_edge (ℓ := heightZero)
    hKf (fun s hs => hedge s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (hvs u₀ t₀ hau₀ ht₀b) (by linarith) hxK
    (show heightZero x ∈ Icc u₀ t₀ from ⟨hu₀x.le, hxt₀.le⟩)
  have hvert : ∀ i < m, (Ec i).1 ∈ K.vertices ∧ (Ec i).2 ∈ K.vertices := fun i hi =>
    ⟨K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp),
     K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by simp)⟩
  -- the crossing edges run from below the slab to above it
  have hlow : ∀ i < m, (Ec i).1 0 ≤ a := by
    intro i hi
    have h1 := (hEc.isCrossEdge i hi).2.1
    rw [heightZero_apply] at h1
    by_contra h
    exact hv _ (hvert i hi).1 ⟨lt_of_not_ge h, by linarith⟩
  have hhigh : ∀ i < m, b ≤ (Ec i).2 0 := by
    intro i hi
    have h1 := (hEc.isCrossEdge i hi).2.2
    rw [heightZero_apply] at h1
    by_contra h
    exact hv _ (hvert i hi).2 ⟨by linarith, lt_of_not_ge h⟩
  have hcyc : ∀ u t, a < u → t < b → IsCrossCycle K heightZero u t m Ec := fun u t hu ht =>
    hEc.of_apply_lt (fun i hi => by rw [heightZero_apply]; linarith [hlow i hi])
      fun i hi => by rw [heightZero_apply]; linarith [hhigh i hi]
  set qq := crossStackBase Ec
  set ww := crossStackDir Ec
  set P := stackLevel m qq ww with hP
  have hm : m ≠ 0 := hEc.ne_zero
  have hxCs : x ∈ crossSide heightZero m Ec u₀ t₀ := by
    rw [← hcomp]
    exact mem_connectedComponentIn ⟨hxK, ⟨hu₀x.le, hxt₀.le⟩⟩
  have hxP : x ∈ P (x 0) := by
    rw [hEc.crossSide_eq_stackSide (hvs u₀ t₀ hau₀ ht₀b)] at hxCs
    exact mem_stackLevel_of_mem_stackSide hxCs
  -- the level family inside the open slab, with invariance of domain
  have hfam : ∀ u t, a < u → t < b → IsLevelFamily K.space P u t := by
    intro u t hu ht
    refine (IsLevelFamily.stackLevel (u := u) (t := t) (p := qq) (w := ww) hm).mono_set ?_
    rw [← (hcyc u t hu ht).crossSide_eq_stackSide (hvs u t hu ht)]
    intro z hz
    exact ((hcyc u t hu ht).polygonSet_subset (hvs u t hu ht) hz.1 hz.2).1
  have hloc : ∀ u t, a < u → t < b → ∀ z ∈ S, z ∉ Cl → z 0 ∈ Icc u t →
      ∃ O, IsOpen O ∧ z ∈ O ∧ K.space ∩ O ⊆ S := by
    intro u t hu ht z hzS hzC hz
    have hzK : z ∈ K.space := (hcov hzS).resolve_right hzC
    exact (hSl.isLocallyPlanarAt hzS).exists_open_inter_subset
      (hKl z hzK ⟨by linarith [hz.1], by linarith [hz.2]⟩) hzS hClc.isOpen_compl hzC
      fun w hw => (hcov hw.1).resolve_right hw.2
  -- the end levels lie in the caps
  have hendP : ∀ s, (s = a ∨ s = b) → P s ⊆ S → P s ⊆ Cl := fun s hs hPS y hy =>
    hends y (hPS hy) (by rw [apply_zero_of_mem_stackLevel hy]; exact hs)
  have hclosP : ∀ {u t s : ℝ} {A : Set ℝ}, s ∈ Icc u t → A ⊆ Icc u t → s ∈ closure A →
      (∀ s'' ∈ A, P s'' ⊆ S) → P s ⊆ S := fun hs hA hsA h =>
    (IsLevelFamily.stackLevel (p := qq) (w := ww) hm).subset_of_mem_closure hSc hs hA hsA h
  -- the upper end of the good levels
  obtain ⟨β, hxβ, hβb, hgβ, hPβ⟩ : ∃ β, x 0 < β ∧ β ≤ b ∧ (∀ s ∈ Icc (x 0) β, P s ⊆ S) ∧
      P β ⊆ Cl := by
    by_cases hc : ∃ β ∈ Ioo (x 0) b, (∀ s ∈ Icc (x 0) β, P s ⊆ S) ∧ P β ⊆ Cl
    · obtain ⟨β, hβ, h1, h2⟩ := hc
      exact ⟨β, hβ.1, hβ.2.le, h1, h2⟩
    push Not at hc
    have hall : ∀ s ∈ Ico (x 0) b, P s ⊆ S := by
      intro s hs
      set t' := (s + b) / 2 with ht'd
      have ht'b : t' < b := by linarith [hs.2]
      have hst' : s ≤ t' := by linarith [hs.2]
      rcases (hfam u₀ t' hau₀ ht'b).exists_good_above_of_loc hSc hClH
          (hloc u₀ t' hau₀ ht'b) hxS hxP hxH ⟨hu₀x.le, by linarith [hs.1]⟩ with h | ⟨β, hβ, h1, h2⟩
      · exact h s ⟨hs.1, hst'⟩
      · exact absurd h2 (hc β ⟨hβ.1, hβ.2.trans ht'b⟩ h1)
    have hPb : P b ⊆ S := hclosP (u := x 0) (t := b) (A := Ico (x 0) b) ⟨hxb.le, le_rfl⟩
      Ico_subset_Icc_self (by rw [closure_Ico hxb.ne]; exact right_mem_Icc.2 hxb.le) hall
    refine ⟨b, hxb, le_rfl, fun s hs => ?_, hendP b (Or.inr rfl) hPb⟩
    rcases eq_or_lt_of_le hs.2 with h | h
    · exact h ▸ hPb
    · exact hall s ⟨hs.1, h⟩
  -- the lower end
  obtain ⟨α, hαx, haα, hgα, hPα⟩ : ∃ α, α < x 0 ∧ a ≤ α ∧ (∀ s ∈ Icc α (x 0), P s ⊆ S) ∧
      P α ⊆ Cl := by
    by_cases hc : ∃ α ∈ Ioo a (x 0), (∀ s ∈ Icc α (x 0), P s ⊆ S) ∧ P α ⊆ Cl
    · obtain ⟨α, hα, h1, h2⟩ := hc
      exact ⟨α, hα.2, hα.1.le, h1, h2⟩
    push Not at hc
    have hall : ∀ s ∈ Ioc a (x 0), P s ⊆ S := by
      intro s hs
      set u' := (a + s) / 2 with hu'd
      have hau' : a < u' := by linarith [hs.1]
      have hu's : u' ≤ s := by linarith [hs.1]
      rcases (hfam u' t₀ hau' ht₀b).exists_good_below_of_loc hSc hClH
          (hloc u' t₀ hau' ht₀b) hxS hxP hxH ⟨by linarith [hs.2], hxt₀.le⟩ with h | ⟨α, hα, h1, h2⟩
      · exact h s ⟨hu's, hs.2⟩
      · exact absurd h2 (hc α ⟨hau'.trans hα.1, hα.2⟩ h1)
    have hPa : P a ⊆ S := hclosP (u := a) (t := x 0) (A := Ioc a (x 0)) ⟨le_rfl, hxa.le⟩
      Ioc_subset_Icc_self (by rw [closure_Ioc hxa.ne]; exact left_mem_Icc.2 hxa.le) hall
    refine ⟨a, hxa, le_rfl, fun s hs => ?_, hendP a (Or.inl rfl) hPa⟩
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact h ▸ hPa
    · exact hall s ⟨h, hs.2⟩
  have hαβ : α < β := hαx.trans hxβ
  have hgood : ∀ s ∈ Icc α β, P s ⊆ S := fun s hs => by
    rcases le_or_gt s (x 0) with h | h
    · exact hgα s ⟨hs.1, h⟩
    · exact hgβ s ⟨h.le, hs.2⟩
  -- a crossing edge ending at an end level would put a vertex in the caps
  have hcp : ∀ i < m, ∀ (s : ℝ) (w : Fin 3 → ℝ), crossPoint heightZero s (Ec i).1 (Ec i).2 = w →
      w 0 = s → w ∈ P s := by
    intro i hi s w hw hw0
    refine mem_prism.2 ⟨mem_singleton_iff.2 hw0, ?_⟩
    have hvx : stackVertex qq ww s i = Fin.tail w := by rw [stackVertex_crossStack, hw]
    rw [← hvx]
    exact mem_polygonSet_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have hlow' : ∀ i < m, (Ec i).1 0 < α := by
    intro i hi
    by_contra h
    have h1 : (Ec i).1 0 = a := le_antisymm (hlow i hi) (haα.trans (le_of_not_gt h))
    have h2 : α = a := le_antisymm (by linarith [hlow i hi, le_of_not_gt h]) haα
    have hmem : (Ec i).1 ∈ P α := hcp i hi α _ (by rw [crossPoint_eq]; simp [h1, h2])
      (h1.trans h2.symm)
    exact hvC _ (hvert i hi).1 (Or.inl h1) (hPα hmem)
  have hhigh' : ∀ i < m, β < (Ec i).2 0 := by
    intro i hi
    by_contra h
    have h1 : (Ec i).2 0 = b := le_antisymm ((le_of_not_gt h).trans hβb) (hhigh i hi)
    have h2 : β = b := le_antisymm hβb (by linarith [hhigh i hi, le_of_not_gt h])
    have hne : heightZero (Ec i).2 - heightZero (Ec i).1 ≠ 0 := by
      simp only [heightZero_apply]
      linarith [hlow i hi, hxa, hxb]
    have hone : (β - heightZero (Ec i).1) / (heightZero (Ec i).2 - heightZero (Ec i).1) = 1 := by
      rw [div_eq_one_iff_eq hne, h2, heightZero_apply (Ec i).2, h1]
    have hmem : (Ec i).2 ∈ P β := hcp i hi β _
      (by rw [crossPoint, hone]; exact AffineMap.lineMap_apply_one _ _) (h1.trans h2.symm)
    exact hvC _ (hvert i hi).2 (Or.inr h1) (hPβ hmem)
  -- the cross cycle of the faces missing the good levels
  set V : Set (Fin 3 → ℝ) := {v | v 0 ∈ Icc α β} with hV
  have hE' : IsCrossCycle (awaySetComplex K V) heightZero α β m Ec :=
    (hEc.of_apply_lt (a' := α) (b' := β) (fun i hi => by
        rw [heightZero_apply]; exact hlow' i hi)
      fun i hi => by rw [heightZero_apply]; exact hhigh' i hi).awaySetComplex hαβ.le
      fun i hi => ⟨fun h => by
          have h' : (Ec i).1 0 ∈ Icc α β := h
          linarith [hlow' i hi, h'.1],
        fun h => by
          have h' : (Ec i).2 0 ∈ Icc α β := h
          linarith [hhigh' i hi, h'.2]⟩
  have hva : ∀ v ∈ (awaySetComplex K V).vertices, heightZero v ∉ Icc α β := fun v hv' hI =>
    (mem_vertices_of_mem_awaySetComplex hv').2 hI
  exact exists_isPLBallFilling_of_cappedStack φ h𝓔 hαβ
    (fun s hs => hE'.isSimplePolygon_stack hva hs) (hE'.isStackPlanar hαβ.le)
    (fun z hz => hgood (z 0) hz.1 (mem_stackLevel_of_mem_stackSide hz)) hPα hPβ

end Coordinates

/-! ### A general height -/

/-- **The vertex-free base case with closed ends** (general height). Let `K₀` be a finite complex
with no vertex of `ℓ`-height in `(a, b)`, whose vertices at the heights `a`, `b` miss the caps,
and whose space is locally planar at its points with heights in `(a, b)`. Let `S` be a PL sphere in
the closed slab `a ≤ ℓ ≤ b` with a cap family `𝓔`, meeting the levels `a`, `b` only in the caps,
with `S ⊆ |K₀| ∪ ⋃ 𝓔`. Then `S` bounds a PL ball. -/
theorem exists_isPLBallFilling_of_closedSlab {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {a b : ℝ}
    (hv : ∀ v ∈ K₀.vertices, ℓ v ∉ Ioo a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) {𝓔 : Set (Set (Fin 3 → ℝ))}
    (h𝓔 : IsCapFamily ℓ H S 𝓔) (hvC : ∀ v ∈ K₀.vertices, (ℓ v = a ∨ ℓ v = b) → v ∉ ⋃₀ 𝓔)
    (hKl : ∀ x ∈ K₀.space, ℓ x ∈ Ioo a b → IsLocallyPlanarAt K₀.space x)
    (hSab : S ⊆ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) (hends : ∀ x ∈ S, (ℓ x = a ∨ ℓ x = b) → x ∈ ⋃₀ 𝓔)
    (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔) : ∃ B, IsPLBallFilling 3 S B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ hℓ
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ x := fun x => hA x
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  obtain ⟨φ⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 hS
  set 𝓔₀ := (fun E => e '' E) '' 𝓔
  have hcap : IsCapFamily heightZero H (e '' S) 𝓔₀ := by
    refine ⟨h𝓔.finite.image _, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact image_mono (h𝓔.subset E hE)
    · rintro _ ⟨E, hE, rfl⟩
      obtain ⟨r, hr, hEr⟩ := h𝓔.level E hE
      refine ⟨r, hr, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ofPred_eq, heightZero_apply, he]
      exact hEr hy
    · rintro _ ⟨E, hE, rfl⟩
      obtain ⟨Ψ⟩ := h𝓔.disk E hE
      exact ⟨(PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ⟩
    · rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne
      have h12 : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
      exact (Set.disjoint_image_iff e.injective).2 (h𝓔.disjoint hE₁ hE₂ h12)
  have hsU : ⋃₀ 𝓔₀ = e '' ⋃₀ 𝓔 := by
    ext y
    constructor
    · rintro ⟨_, ⟨E, hE, rfl⟩, ⟨z, hz, rfl⟩⟩
      exact ⟨z, mem_sUnion.2 ⟨E, hE, hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨E, hE, hzE⟩ := mem_sUnion.1 hz
      exact ⟨e '' E, ⟨E, hE, rfl⟩, mem_image_of_mem e hzE⟩
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_closedSlab_zero hKf (a := a) (b := b)
    (by
      rw [hKv]
      rintro _ ⟨v, hv', rfl⟩
      rw [he]
      exact hv v hv')
    φ hcap
    (by
      rw [hKv, hsU]
      rintro _ ⟨v, hv', rfl⟩ hvab hvC'
      rw [he] at hvab
      exact hvC v hv' hvab (e.injective.mem_set_image.1 hvC'))
    (by
      rw [hKs]
      rintro _ ⟨x, hx, rfl⟩ hx0
      rw [he] at hx0
      exact (hKl x hx hx0).image_affineEquiv e)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [he]
      exact hSab hy)
    (by
      rintro _ ⟨y, hy, rfl⟩ hy0
      rw [he] at hy0
      rw [hsU]
      exact mem_image_of_mem e (hends y hy hy0))
    (by
      rintro _ ⟨y, hy, rfl⟩
      rcases hcov hy with h | h
      · exact Or.inl (hKs ▸ mem_image_of_mem e h)
      · rw [hsU]
        exact Or.inr (mem_image_of_mem e h))
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

end FCT.Geometry
