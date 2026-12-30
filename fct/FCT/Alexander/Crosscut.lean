module

public import FCT.Alexander.BoxTop
public import FCT.Alexander.DiskExcision
public import FCT.Alexander.WalledEntry

/-!
# A planar disk cut by disjoint crosscuts: the regions are disks

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10). On
the top and bottom faces of the flat box around the saddle vertex, the link of the vertex cuts
the face square by disjoint polygonal crosscuts, and the mixed caps of the walled piece are the
regions. This file proves the planar statement that the regions are PL disks.

* **Endpoints of arcs** (`mem_closure_sdiff_pair`): in a preconnected set of a `T₁` space, each of
  two distinct points lies in the closure of the rest.
* **The theta lemma** (`IsPLBallFilling.union_eq_and_inter_eq_of_crosscut`): if a planar PL disk
  `B` bounded by `C = C₁ ∪ C₂` contains an arc `γ` meeting `C` only where `C₁` and `C₂` meet, and
  `C₁ ∪ γ`, `C₂ ∪ γ` bound the disks `B₁`, `B₂`, then `B = B₁ ∪ B₂` and `B₁ ∩ B₂ = γ`. Both
  disks lie in `B` (the complement of `B` is connected and unbounded), their interiors lie on
  opposite sides, and Janiszewski's theorem (`isPreconnected_compl_union`) shows that
  `B₁ ∪ B₂` leaves no hole.
* **The two arcs of a polygon** between two of its vertices (`IsSimplePolygon.arcs`).
* **Crosscuts** (`IsCrosscut`): a polygonal path along a simple polygon, in `B`, meeting the
  frontier `C` exactly in its two ends. **Splitting along a crosscut**
  (`IsPLBallFilling.exists_split_of_crosscut`): the two arcs of `C` closed up by the crosscut are
  simple polygons (`isSimplePolygon_append`) whose disks (`ballFilling_two`) split `B`.
* **Regions** (`IsPLBallFilling.exists_regions_of_crosscuts`): finitely many pairwise disjoint
  crosscuts cut `B` into finitely many PL disks with pairwise disjoint interiors, which cover `B`,
  have their frontiers in `C` and the crosscuts, and whose interiors miss the crosscuts.
* **Faces of sphere complexes** (`card_le_three_of_plHomeo_space`,
  `exists_isGenericFlatBoxChart_of_plHomeo`): the faces of a finite complex whose space is a PL
  2-sphere have at most three vertices, so generic flat box charts exist for the sphere complexes
  of `AlexanderSaddlePetalFlatBoxReduction`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Endpoints of preconnected sets -/

/-- **Each of two distinct points of a preconnected set lies in the closure of the rest.** -/
theorem mem_closure_sdiff_pair {X : Type*} [TopologicalSpace X] [T1Space X] {s : Set X}
    (hs : IsPreconnected s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    x ∈ closure (s \ {x, y}) := by
  by_contra hc
  rw [_root_.mem_closure_iff] at hc
  push Not at hc
  obtain ⟨U, hU, hxU, hUs⟩ := hc
  have hV : IsOpen (U ∩ {y}ᶜ) := hU.inter isOpen_compl_singleton
  rcases isPreconnected_iff_subset_of_disjoint.1 hs (U ∩ {y}ᶜ) {x}ᶜ hV isOpen_compl_singleton
      (fun z _ => by
        by_cases hzx : z = x
        · exact Or.inl ⟨hzx ▸ hxU, hzx ▸ hxy⟩
        · exact Or.inr hzx)
      (by
        refine eq_empty_iff_forall_notMem.2 fun z ⟨hzs, ⟨hzU, hzy⟩, hzx⟩ => ?_
        have : z ∈ U ∩ (s \ {x, y}) := ⟨hzU, hzs, by
          rintro (h | h)
          · exact hzx h
          · exact hzy h⟩
        rw [hUs] at this
        exact this) with h | h
  · exact (h hy).2 rfl
  · exact h hx rfl

/-! ### The theta lemma -/

/-- **The theta lemma.** Let `B` fill the planar PL circle `C = C₁ ∪ C₂`, and let `γ ⊆ B` be
preconnected such that the open arcs `C₁ \ γ`, `C₂ \ γ` are nonempty, preconnected and miss the
other arc. If `B₁` fills `C₁ ∪ γ` and `B₂` fills `C₂ ∪ γ`, then `B` is the union of `B₁` and
`B₂`, which meet exactly in `γ`. -/
theorem IsPLBallFilling.union_eq_and_inter_eq_of_crosscut {C B C₁ C₂ γ B₁ B₂ : Set (Fin 2 → ℝ)}
    (h : IsPLBallFilling 2 C B) (h₁ : IsPLBallFilling 2 (C₁ ∪ γ) B₁)
    (h₂ : IsPLBallFilling 2 (C₂ ∪ γ) B₂) (hC : C₁ ∪ C₂ = C) (hγB : γ ⊆ B)
    (hγ : IsPreconnected γ) (hp₁ : IsPreconnected (C₁ \ γ)) (hn₁ : (C₁ \ γ).Nonempty)
    (hd₁ : Disjoint (C₁ \ γ) C₂) (hp₂ : IsPreconnected (C₂ \ γ)) (hn₂ : (C₂ \ γ).Nonempty)
    (hd₂ : Disjoint (C₂ \ γ) C₁) :
    B₁ ∪ B₂ = B ∧ B₁ ∩ B₂ = γ := by
  have hCB : C ⊆ B := h.subset
  -- a filling of a circle in `B` lies in `B`
  have hin : ∀ {J B' : Set (Fin 2 → ℝ)}, IsPLBallFilling 2 J B' → J ⊆ B → B' ⊆ B := by
    intro J B' h' hJ
    rcases h'.subset_or_subset h.isPreconnected_compl (fun z hz hzJ => hz (hJ hzJ)) with hc | hc
    · exfalso
      obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 (h.isCompact.union h'.isCompact).ne_univ
      exact hz (Or.inr (interior_subset (hc fun h' => hz (Or.inl h'))))
    · exact compl_subset_compl.1 hc
  have hB₁ : B₁ ⊆ B := hin h₁ (union_subset (hC ▸ subset_union_left |>.trans hCB) hγB)
  have hB₂ : B₂ ⊆ B := hin h₂ (union_subset (hC ▸ subset_union_right |>.trans hCB) hγB)
  -- an open arc lies outside the other disk
  have hout : ∀ {D D' E : Set (Fin 2 → ℝ)}, IsPLBallFilling 2 (D' ∪ γ) E → E ⊆ B →
      D ⊆ C → IsPreconnected (D \ γ) → (D \ γ).Nonempty → Disjoint (D \ γ) D' → D \ γ ⊆ Eᶜ := by
    intro D D' E hE hEB hDC hp hn hd
    rcases hE.subset_or_subset hp (fun z hz hzJ => by
      rcases hzJ with hz' | hz'
      · exact Set.disjoint_left.1 hd hz hz'
      · exact hz.2 hz') with hc | hc
    · exfalso
      obtain ⟨z, hz⟩ := hn
      have hzi : z ∈ interior B := interior_mono hEB (hc hz)
      have hzf : z ∈ frontier B := h.frontier_eq ▸ hDC hz.1
      exact hzf.2 hzi
    · exact hc
  have ho₁ : C₁ \ γ ⊆ B₂ᶜ := hout h₂ hB₂ (hC ▸ subset_union_left) hp₁ hn₁ hd₁
  have ho₂ : C₂ \ γ ⊆ B₁ᶜ := hout h₁ hB₁ (hC ▸ subset_union_right) hp₂ hn₂ hd₂
  -- the open disk `B₁` lies outside `B₂`
  have hi₁ : interior B₁ ⊆ B₂ᶜ := by
    rcases h₂.subset_or_subset h₁.isPreconnected_interior (fun z hz hzJ => by
      have hzf : z ∉ C₁ ∪ γ := fun h' => by
        rw [h₁.interior_eq] at hz
        exact hz.2 h'
      rcases hzJ with hz' | hz'
      · exact ho₂ ⟨hz', fun h' => hzf (Or.inr h')⟩ (interior_subset hz)
      · exact hzf (Or.inr hz')) with hc | hc
    · exfalso
      obtain ⟨z, hz⟩ := hn₁
      have h1 : B₁ ⊆ B₂ := h₁.subset_closure_interior.trans
        ((closure_mono (hc.trans interior_subset)).trans h₂.isClosed.closure_subset)
      exact ho₁ hz (h1 (h₁.subset (Or.inl hz.1)))
    · exact hc
  have hI : B₁ ∩ B₂ = γ := by
    refine Subset.antisymm (fun z ⟨hz₁, hz₂⟩ => ?_) fun z hz =>
      ⟨h₁.subset (Or.inr hz), h₂.subset (Or.inr hz)⟩
    by_contra hzγ
    have hzJ : z ∈ C₁ ∪ γ := by
      by_contra hzJ
      exact hi₁ (h₁.interior_eq ▸ ⟨hz₁, hzJ⟩) hz₂
    rcases hzJ with hz | hz
    · exact ho₁ ⟨hz, hzγ⟩ hz₂
    · exact hzγ hz
  refine ⟨Subset.antisymm (union_subset hB₁ hB₂) ?_, hI⟩
  -- Janiszewski: the complement of `B₁ ∪ B₂` is connected, so it lies outside `B`
  have hc : IsPreconnected (B₁ ∪ B₂)ᶜ := isPreconnected_compl_union h₁.isCompact h₂.isCompact
    (hI ▸ hγ) h₁.isPreconnected_compl h₂.isPreconnected_compl
  rcases h.subset_or_subset hc (fun z hz hzC => by
    rw [← hC] at hzC
    rcases hzC with hz' | hz'
    · exact hz (Or.inl (h₁.subset (Or.inl hz')))
    · exact hz (Or.inr (h₂.subset (Or.inl hz')))) with hs | hs
  · exfalso
    obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1
      ((h.isCompact.union h₁.isCompact).union h₂.isCompact).ne_univ
    exact hz (Or.inl (Or.inl (interior_subset (hs fun h' => by
      rcases h' with h' | h'
      · exact hz (Or.inl (Or.inr h'))
      · exact hz (Or.inr h')))))
  · exact compl_subset_compl.1 hs

/-! ### The two arcs of a simple polygon -/

section Arcs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The two arcs of a simple polygon between two vertices**: the paths `x, …, y` and
`y, …, x` run along edges, through distinct vertices, cover the polygon and meet in `x` and `y`. -/
theorem IsSimplePolygon.arcs {x y : E} {n₁ n₂ : List E}
    (h : IsSimplePolygon (x :: (n₁ ++ y :: n₂))) :
    (∀ e ∈ pathEdges (x :: (n₁ ++ [y])), e ∈ cycleEdges (x :: (n₁ ++ y :: n₂))) ∧
    (∀ e ∈ pathEdges (y :: (n₂ ++ [x])), e ∈ cycleEdges (x :: (n₁ ++ y :: n₂))) ∧
    (x :: (n₁ ++ [y])).Nodup ∧ (y :: (n₂ ++ [x])).Nodup ∧
    pathSet (x :: (n₁ ++ [y])) ∪ pathSet (y :: (n₂ ++ [x])) =
      polygonSet (x :: (n₁ ++ y :: n₂)) ∧
    pathSet (x :: (n₁ ++ [y])) ∩ pathSet (y :: (n₂ ++ [x])) = {x, y} := by
  have hsplit : x :: (n₁ ++ y :: n₂ ++ [x]) = (x :: n₁) ++ y :: (n₂ ++ [x]) := by simp
  have hcyc : cycleEdges (x :: (n₁ ++ y :: n₂)) =
      pathEdges (x :: (n₁ ++ [y])) ++ pathEdges (y :: (n₂ ++ [x])) := by
    rw [cycleEdges_cons, hsplit, pathEdges_append_cons]
    rfl
  have hE₁ : ∀ e ∈ pathEdges (x :: (n₁ ++ [y])), e ∈ cycleEdges (x :: (n₁ ++ y :: n₂)) :=
    fun e he => by rw [hcyc]; exact List.mem_append_left _ he
  have hE₂ : ∀ e ∈ pathEdges (y :: (n₂ ++ [x])), e ∈ cycleEdges (x :: (n₁ ++ y :: n₂)) :=
    fun e he => by rw [hcyc]; exact List.mem_append_right _ he
  have hnd := h.nodup
  have hnd' := hnd
  rw [List.nodup_cons, List.nodup_append] at hnd'
  obtain ⟨hxn, -, hyn₂, hdisj⟩ := hnd'
  have hnd₁ : (x :: (n₁ ++ [y])).Nodup :=
    List.Nodup.sublist ((List.cons_sublist_cons.2 (List.nil_sublist n₂)).append_left
      (x :: n₁)) hnd
  have hrot : x :: (n₁ ++ y :: n₂) ~r (y :: n₂) ++ (x :: n₁) :=
    List.isRotated_append (l := x :: n₁) (l' := y :: n₂)
  have hnd₂ : (y :: (n₂ ++ [x])).Nodup :=
    List.Nodup.sublist ((List.cons_sublist_cons.2 (List.nil_sublist n₁)).append_left
      (y :: n₂)) (hrot.nodup_iff.1 hnd)
  refine ⟨hE₁, hE₂, hnd₁, hnd₂, ?_, ?_⟩
  · simp only [polygonSet]
    rw [hsplit, pathSet_append_cons]
    rfl
  · refine Subset.antisymm ?_ ?_
    · refine (h.pathSet_inter_pathSet_subset hE₁ hE₂ (fun e he he' => ?_) (by simp)
        (by simp)).trans ?_
      · have h1 : e.1 ∈ (x :: (n₁ ++ [y])).dropLast :=
          map_fst_pathEdges _ ▸ List.mem_map_of_mem (f := Prod.fst) he
        have h2 : e.1 ∈ (y :: (n₂ ++ [x])).dropLast :=
          map_fst_pathEdges _ ▸ List.mem_map_of_mem (f := Prod.fst) he'
        rw [← List.cons_append, List.dropLast_concat] at h1 h2
        rcases List.mem_cons.1 h1 with h1 | h1
        · exact hxn (List.mem_append_right _ (h1 ▸ h2))
        · exact hdisj _ h1 _ h2 rfl
      · rintro z ⟨hz₁, hz₂⟩
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz₁ hz₂
        rcases hz₁ with rfl | hz₁ | rfl
        · exact Or.inl rfl
        · exfalso
          rcases hz₂ with rfl | hz₂ | rfl
          · exact hdisj _ hz₁ _ List.mem_cons_self rfl
          · exact hdisj _ hz₁ _ (List.mem_cons_of_mem _ hz₂) rfl
          · exact hxn (List.mem_append_left _ hz₁)
        · exact Or.inr rfl
    · rintro z (rfl | rfl)
      · exact ⟨mem_pathSet_of_mem List.mem_cons_self, mem_pathSet_of_mem (by simp)⟩
      · exact ⟨mem_pathSet_of_mem (by simp), mem_pathSet_of_mem List.mem_cons_self⟩

end Arcs

/-! ### Crosscuts -/

/-- **A crosscut** of a set `B` with frontier part `C`: the polygonal path through
`x, m, y` (distinct points, along edges of a simple polygon `L` through `x` and `y`) lies in `B`
and meets `C` exactly in its ends. -/
structure IsCrosscut {E : Type*} [AddCommGroup E] [Module ℝ E] (L : List E) (C B : Set E)
    (x y : E) (m : List E) : Prop where
  polygon : IsSimplePolygon L
  edges : ∀ e ∈ pathEdges (x :: (m ++ [y])), e ∈ cycleEdges L
  nodup : (x :: (m ++ [y])).Nodup
  left_mem : x ∈ L
  right_mem : y ∈ L
  subset : pathSet (x :: (m ++ [y])) ⊆ B
  inter : pathSet (x :: (m ++ [y])) ∩ C = {x, y}

section CrosscutMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {L : List E} {C B : Set E} {x y : E} {m : List E}

theorem IsCrosscut.ne (hc : IsCrosscut L C B x y m) : x ≠ y := by
  have := hc.nodup
  rw [List.nodup_cons] at this
  exact fun h => this.1 (by simp [h])

/-- **Crosscuts move with affine maps** injective on a set containing the polygon, `B` and `C`. -/
theorem IsCrosscut.map (hc : IsCrosscut L C B x y m) (f : E →ᵃ[ℝ] F) {T : Set E}
    (hf : InjOn f T) (hLT : polygonSet L ⊆ T) (hBT : B ⊆ T) (hCT : C ⊆ T) :
    IsCrosscut (L.map f) (f '' C) (f '' B) (f x) (f y) (m.map f) := by
  have hl : f x :: (m.map f ++ [f y]) = (x :: (m ++ [y])).map f := by simp
  have hγT : pathSet (x :: (m ++ [y])) ⊆ T := hc.subset.trans hBT
  refine ⟨hc.polygon.map_of_injOn f (hf.mono hLT), ?_, ?_, List.mem_map_of_mem hc.left_mem,
    List.mem_map_of_mem hc.right_mem, ?_, ?_⟩
  · rw [hl, pathEdges_map]
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    rw [cycleEdges_map]
    exact List.mem_map_of_mem (hc.edges e₀ he₀)
  · rw [hl]
    exact hc.nodup.map_on fun a ha b hb h =>
      hf (hγT (mem_pathSet_of_mem ha)) (hγT (mem_pathSet_of_mem hb)) h
  · rw [hl, pathSet_map]
    exact image_mono hc.subset
  · rw [hl, pathSet_map, ← hf.image_inter hγT hCT, hc.inter, image_pair]

end CrosscutMap

/-- A crosscut minus its ends is nonempty. -/
theorem IsCrosscut.nonempty_sdiff {L : List (Fin 2 → ℝ)} {C B : Set (Fin 2 → ℝ)}
    {x y : Fin 2 → ℝ} {m : List (Fin 2 → ℝ)} (hc : IsCrosscut L C B x y m) :
    (pathSet (x :: (m ++ [y])) \ {x, y}).Nonempty := by
  have := mem_closure_sdiff_pair (isPreconnected_pathSet (x :: (m ++ [y])))
    (mem_pathSet_of_mem List.mem_cons_self) (mem_pathSet_of_mem (by simp)) hc.ne
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  rw [h, closure_empty] at this
  exact this

/-- **Splitting a planar disk along a crosscut.** If `B` fills the planar PL circle `C` and
`x, m, y` is a crosscut, then `C` is the union of two arcs `C₁`, `C₂` such that `C₁` and `C₂`
closed up by the crosscut bound disks `B₁`, `B₂` with union `B` and intersection the crosscut. -/
theorem IsPLBallFilling.exists_split_of_crosscut {C B : Set (Fin 2 → ℝ)}
    (h : IsPLBallFilling 2 C B) {L : List (Fin 2 → ℝ)} {x y : Fin 2 → ℝ} {m : List (Fin 2 → ℝ)}
    (hc : IsCrosscut L C B x y m) :
    ∃ C₁ C₂ B₁ B₂ : Set (Fin 2 → ℝ), IsPLBallFilling 2 (C₁ ∪ pathSet (x :: (m ++ [y]))) B₁ ∧
      IsPLBallFilling 2 (C₂ ∪ pathSet (x :: (m ++ [y]))) B₂ ∧ C₁ ∪ C₂ = C ∧
      B₁ ∪ B₂ = B ∧ B₁ ∩ B₂ = pathSet (x :: (m ++ [y])) := by
  classical
  set γ := pathSet (x :: (m ++ [y])) with hγ
  have hxy := hc.ne
  have hxC : x ∈ C := by
    have : x ∈ γ ∩ C := by rw [hc.inter]; exact Or.inl rfl
    exact this.2
  have hyC : y ∈ C := by
    have : y ∈ γ ∩ C := by rw [hc.inter]; exact Or.inr rfl
    exact this.2
  -- `γ` is not inside `C`
  have hγC : ¬ γ ⊆ C := fun hsub => by
    obtain ⟨z, hz, hzxy⟩ := hc.nonempty_sdiff
    exact hzxy (hc.inter ▸ ⟨hz, hsub hz⟩)
  -- the vertex cycle of `C` through `x` and `y`
  obtain ⟨φ⟩ := h.nonempty_plHomeo_diskBoundary
  obtain ⟨l, hl, hlC⟩ := φ.exists_isSimplePolygon
  obtain ⟨l₁, hl₁, hP₁, hx₁, -⟩ := hl.exists_insert (hlC.symm ▸ hxC)
  obtain ⟨l₂, hl₂, hP₂, hy₂, hx₂⟩ := hl₁.exists_insert (by rw [hP₁, hlC]; exact hyC)
  obtain ⟨r, hr⟩ := exists_isRotated_cons (hx₂ x hx₁)
  have hyr : y ∈ r := by
    rcases List.mem_cons.1 (hr.mem_iff.1 hy₂) with h' | h'
    · exact absurd h'.symm hxy
    · exact h'
  obtain ⟨n₁, n₂, rfl⟩ := List.append_of_mem hyr
  have hP := hl₂.of_isRotated hr
  have hPC : polygonSet (x :: (n₁ ++ y :: n₂)) = C :=
    (polygonSet_eq_of_isRotated hr).symm.trans (hP₂.trans (hP₁.trans hlC))
  obtain ⟨hE₁, hE₂, hnd₁, hnd₂, hU, hI⟩ := hP.arcs
  -- the reversed cycle, for the arc from `y` back to `x` along `C₁`
  obtain ⟨hPr, -⟩ := hP.cons_reverse
  have hre : (n₁ ++ y :: n₂).reverse = n₂.reverse ++ y :: n₁.reverse := by simp
  rw [hre] at hPr
  obtain ⟨-, hE₁', -, hnd₁', -, -⟩ := hPr.arcs
  have hrev₁ : pathSet (y :: (n₁.reverse ++ [x])) = pathSet (x :: (n₁ ++ [y])) := by
    rw [show y :: (n₁.reverse ++ [x]) = (x :: (n₁ ++ [y])).reverse by simp, pathSet_reverse]
  set C₁ := pathSet (x :: (n₁ ++ [y])) with hC₁
  set C₂ := pathSet (y :: (n₂ ++ [x])) with hC₂
  rw [hPC] at hU
  have hC₁C : C₁ ⊆ C := hU ▸ subset_union_left
  have hC₂C : C₂ ⊆ C := hU ▸ subset_union_right
  have hγC₁ : γ ∩ C₁ ⊆ {x, y} := fun z ⟨hz, hz'⟩ => hc.inter ▸ ⟨hz, hC₁C hz'⟩
  have hγC₂ : γ ∩ C₂ ⊆ {x, y} := fun z ⟨hz, hz'⟩ => hc.inter ▸ ⟨hz, hC₂C hz'⟩
  have hxP : x ∈ x :: (n₁ ++ y :: n₂) := List.mem_cons_self
  have hyP : y ∈ x :: (n₁ ++ y :: n₂) := by simp
  -- the two closed curves
  have hJ₂ := isSimplePolygon_append hc.polygon hP hc.edges hE₂ hc.nodup hnd₂ hc.left_mem
    hc.right_mem hxP hyP hγC₂ (by
      by_contra h3
      have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hn : n₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hm hn
      refine hγC (fun z hz => hC₂C ?_)
      rw [hC₂, show y :: ([] ++ [x]) = (x :: ([] ++ [y])).reverse by simp, pathSet_reverse]
      exact hz)
  have hJ₁ := isSimplePolygon_append hc.polygon hPr hc.edges hE₁' hc.nodup hnd₁' hc.left_mem
    hc.right_mem List.mem_cons_self (by simp) (by rw [hrev₁]; exact hγC₁) (by
      by_contra h3
      have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hn : n₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using (by omega :
        n₁.reverse.length = 0))
      subst hm hn
      exact hγC (fun z hz => hC₁C hz))
  have hset : ∀ k : List (Fin 2 → ℝ),
      polygonSet (x :: (m ++ y :: k)) = γ ∪ pathSet (y :: (k ++ [x])) := fun k => by
    simp only [polygonSet]
    rw [show x :: (m ++ y :: k ++ [x]) = (x :: m) ++ y :: (k ++ [x]) by simp,
      pathSet_append_cons]
    rfl
  obtain ⟨φ₁⟩ := hJ₁.nonempty_plHomeo
  obtain ⟨φ₂⟩ := hJ₂.nonempty_plHomeo
  obtain ⟨B₁, hB₁⟩ := ballFilling_two ⟨φ₁⟩
  obtain ⟨B₂, hB₂⟩ := ballFilling_two ⟨φ₂⟩
  rw [hset, hrev₁, union_comm] at hB₁
  rw [hset, union_comm] at hB₂
  -- the open arcs
  have hsd : ∀ {D : Set (Fin 2 → ℝ)}, D ⊆ C → x ∈ D → y ∈ D → D \ γ = D \ {x, y} := by
    intro D hDC hxD hyD
    ext z
    constructor
    · rintro ⟨hz, hzγ⟩
      refine ⟨hz, ?_⟩
      rintro (rfl | rfl)
      · exact hzγ (mem_pathSet_of_mem List.mem_cons_self)
      · exact hzγ (mem_pathSet_of_mem (by simp))
    · rintro ⟨hz, hzxy⟩
      exact ⟨hz, fun hzγ => hzxy (hc.inter ▸ ⟨hzγ, hDC hz⟩)⟩
  have hx₁' : x ∈ C₁ := mem_pathSet_of_mem List.mem_cons_self
  have hy₁' : y ∈ C₁ := mem_pathSet_of_mem (by simp)
  have hx₂' : x ∈ C₂ := mem_pathSet_of_mem (by simp)
  have hy₂' : y ∈ C₂ := mem_pathSet_of_mem List.mem_cons_self
  have hne : ∀ {D : Set (Fin 2 → ℝ)}, IsPreconnected D → x ∈ D → y ∈ D →
      (D \ {x, y}).Nonempty := by
    intro D hD hxD hyD
    have := mem_closure_sdiff_pair hD hxD hyD hxy
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    rw [h', closure_empty] at this
    exact this
  have hdisj : ∀ {D D' : Set (Fin 2 → ℝ)}, D ∩ D' = {x, y} → Disjoint (D \ γ) D' := by
    intro D D' hDD'
    refine Set.disjoint_left.2 fun z ⟨hz, hzγ⟩ hz' => hzγ ?_
    have : z ∈ ({x, y} : Set (Fin 2 → ℝ)) := hDD' ▸ ⟨hz, hz'⟩
    rcases this with rfl | rfl
    · exact mem_pathSet_of_mem List.mem_cons_self
    · exact mem_pathSet_of_mem (by simp)
  have hI' : C₂ ∩ C₁ = {x, y} := by rw [inter_comm]; exact hI
  obtain ⟨hu, hi⟩ := h.union_eq_and_inter_eq_of_crosscut hB₁ hB₂ hU hc.subset
    (isPreconnected_pathSet _)
    (by rw [hsd hC₁C hx₁' hy₁']; exact hP.isPreconnected_pathSet_diff hxP hyP hnd₁ hE₁)
    (by rw [hsd hC₁C hx₁' hy₁']; exact hne (isPreconnected_pathSet _) hx₁' hy₁')
    (hdisj hI)
    (by
      rw [hsd hC₂C hx₂' hy₂', pair_comm]
      exact hP.isPreconnected_pathSet_diff hyP hxP hnd₂ hE₂)
    (by rw [hsd hC₂C hx₂' hy₂']; exact hne (isPreconnected_pathSet _) hx₂' hy₂')
    (hdisj hI')
  exact ⟨C₁, C₂, B₁, B₂, hB₁, hB₂, hU, hu, hi⟩

/-- **A planar disk cut by disjoint crosscuts.** If `B` fills the planar PL circle `C` and
finitely many pairwise disjoint crosscuts are given, then `B` is the union of finitely many planar
PL disks (the regions) with pairwise disjoint interiors, whose frontiers lie in `C` and the
crosscuts, and whose interiors miss the crosscuts. -/
theorem IsPLBallFilling.exists_regions_of_crosscuts {ι : Type*} [DecidableEq ι]
    {C B : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C B) (s : Finset ι)
    {L : ι → List (Fin 2 → ℝ)} {x y : ι → Fin 2 → ℝ} {m : ι → List (Fin 2 → ℝ)}
    (hc : ∀ i ∈ s, IsCrosscut (L i) C B (x i) (y i) (m i))
    (hd : (s : Set ι).PairwiseDisjoint fun i => pathSet (x i :: (m i ++ [y i]))) :
    ∃ 𝓡 : Set (Set (Fin 2 → ℝ)), 𝓡.Finite ∧ ⋃₀ 𝓡 = B ∧
      (∀ R ∈ 𝓡, IsPLBallFilling 2 (frontier R) R) ∧
      (∀ R ∈ 𝓡, frontier R ⊆ C ∪ ⋃ i ∈ s, pathSet (x i :: (m i ++ [y i]))) ∧
      (∀ R ∈ 𝓡, ∀ i ∈ s, Disjoint (interior R) (pathSet (x i :: (m i ++ [y i])))) ∧
      𝓡.Pairwise fun R R' => Disjoint (interior R) (interior R') := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{B}, finite_singleton B, sUnion_singleton B, ?_, ?_, ?_, pairwise_singleton _ _⟩
    · rintro R rfl
      rw [h.frontier_eq]
      exact h
    · rintro R rfl
      rw [h.frontier_eq]
      exact subset_union_left
    · intro R _ i hi
      exact absurd hi (Finset.notMem_empty i)
  | @insert j s hj ih =>
    set G : ι → Set (Fin 2 → ℝ) := fun i => pathSet (x i :: (m i ++ [y i])) with hG
    obtain ⟨𝓡, hf, hU, hfill, hfr, hint, hpw⟩ :=
      ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s)))
    have hcj := hc j (Finset.mem_insert_self j s)
    have hdj : ∀ i ∈ s, Disjoint (G j) (G i) := fun i hi =>
      hd (Finset.mem_coe.2 (Finset.mem_insert_self j s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (fun h' => hj (h' ▸ hi))
    have hRB : ∀ R ∈ 𝓡, R ⊆ B := fun R hR => hU ▸ subset_sUnion_of_mem hR
    -- the open crosscut lies in the open regions
    set γo := G j \ {x j, y j} with hγo
    have hγoC : ∀ z ∈ G j, z ∈ C → z ∈ ({x j, y j} : Set (Fin 2 → ℝ)) :=
      fun z hz hzC => hcj.inter ▸ ⟨hz, hzC⟩
    have hcov : γo ⊆ ⋃ R ∈ 𝓡, interior R := by
      intro z ⟨hz, hzxy⟩
      obtain ⟨R, hR, hzR⟩ := mem_sUnion.1 (hU.symm ▸ hcj.subset hz : z ∈ ⋃₀ 𝓡)
      refine mem_iUnion₂.2 ⟨R, hR, ?_⟩
      rw [← (hfill R hR).isClosed.closure_eq, ← self_sdiff_frontier, (hfill R hR).isClosed.closure_eq]
      refine ⟨hzR, fun hzf => ?_⟩
      rcases hfr R hR hzf with hzC | hzi
      · exact hzxy (hγoC z hz hzC)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzi
        exact Set.disjoint_left.1 (hdj i hi) hz hzi
    obtain ⟨w, hw⟩ := hcj.nonempty_sdiff
    obtain ⟨R₀, hR₀, hwR₀⟩ := mem_iUnion₂.1 (hcov hw)
    have hγo : γo ⊆ interior R₀ := by
      rcases (hcj.polygon.isPreconnected_pathSet_diff hcj.left_mem hcj.right_mem hcj.nodup
          hcj.edges).subset_or_subset isOpen_interior
          (isOpen_biUnion (s := 𝓡 \ {R₀}) fun R _ => isOpen_interior)
          (Set.disjoint_left.2 fun z hz hz' => by
            obtain ⟨R, ⟨hR, hRne⟩, hzR⟩ := mem_iUnion₂.1 hz'
            exact Set.disjoint_left.1 (hpw hR₀ hR (Ne.symm hRne)) hz hzR)
          (fun z hz => by
            obtain ⟨R, hR, hzR⟩ := mem_iUnion₂.1 (hcov hz)
            by_cases hRR : R = R₀
            · exact Or.inl (hRR ▸ hzR)
            · exact Or.inr (mem_iUnion₂.2 ⟨R, ⟨hR, hRR⟩, hzR⟩)) with h' | h'
      · exact h'
      · exfalso
        obtain ⟨R, ⟨hR, hRne⟩, hwR⟩ := mem_iUnion₂.1 (h' hw)
        exact Set.disjoint_left.1 (hpw hR₀ hR (Ne.symm hRne)) hwR₀ hwR
    have hxy := hcj.ne
    have hpc : IsPreconnected (G j) := isPreconnected_pathSet _
    have hxG : x j ∈ G j := mem_pathSet_of_mem List.mem_cons_self
    have hyG : y j ∈ G j := mem_pathSet_of_mem (by simp)
    have hGR₀ : G j ⊆ R₀ := by
      intro z hz
      have hzc : z ∈ closure γo := by
        by_cases hzx : z = x j
        · exact hzx ▸ mem_closure_sdiff_pair hpc hxG hyG hxy
        · by_cases hzy : z = y j
          · have := mem_closure_sdiff_pair hpc hyG hxG (Ne.symm hxy)
            rw [pair_comm] at this
            exact hzy ▸ this
          · exact subset_closure ⟨hz, by rintro (h' | h') <;> contradiction⟩
      exact (hfill R₀ hR₀).isClosed.closure_subset (closure_mono (hγo.trans interior_subset) hzc)
    have hfrR₀ : ∀ z ∈ C, z ∈ R₀ → z ∈ frontier R₀ := fun z hzC hzR =>
      ⟨subset_closure hzR, fun hzi => by
        have hzf : z ∈ frontier B := h.frontier_eq.symm ▸ hzC
        exact hzf.2 (interior_mono (hRB R₀ hR₀) hzi)⟩
    have hxC : x j ∈ C := by
      have : x j ∈ G j ∩ C := by rw [hcj.inter]; exact Or.inl rfl
      exact this.2
    have hyC : y j ∈ C := by
      have : y j ∈ G j ∩ C := by rw [hcj.inter]; exact Or.inr rfl
      exact this.2
    have hcR₀ : IsCrosscut (L j) (frontier R₀) R₀ (x j) (y j) (m j) := by
      refine ⟨hcj.polygon, hcj.edges, hcj.nodup, hcj.left_mem, hcj.right_mem, hGR₀, ?_⟩
      refine Subset.antisymm (fun z ⟨hz, hzf⟩ => ?_) ?_
      · by_contra hzxy
        exact hzf.2 (hγo ⟨hz, hzxy⟩)
      · rintro z (rfl | rfl)
        · exact ⟨hxG, hfrR₀ _ hxC (hGR₀ hxG)⟩
        · exact ⟨hyG, hfrR₀ _ hyC (hGR₀ hyG)⟩
    obtain ⟨C₁, C₂, B₁, B₂, hB₁, hB₂, hCU, hBU, hBI⟩ :=
      (hfill R₀ hR₀).exists_split_of_crosscut hcR₀
    have hB₁R : B₁ ⊆ R₀ := hBU ▸ subset_union_left
    have hB₂R : B₂ ⊆ R₀ := hBU ▸ subset_union_right
    have hsub : (⋃ i ∈ s, G i) ⊆ ⋃ i ∈ insert j s, G i :=
      iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (Finset.mem_insert_of_mem hi) le_rfl
    have hGsub : G j ⊆ ⋃ i ∈ insert j s, G i :=
      subset_iUnion₂_of_subset j (Finset.mem_insert_self j s) le_rfl
    -- facts about the two new regions
    have hnew : ∀ {C' B' : Set (Fin 2 → ℝ)}, IsPLBallFilling 2 (C' ∪ G j) B' → C' ⊆ frontier R₀ →
        B' ⊆ R₀ → IsPLBallFilling 2 (frontier B') B' ∧
          frontier B' ⊆ C ∪ ⋃ i ∈ insert j s, G i ∧
          ∀ i ∈ insert j s, Disjoint (interior B') (G i) := by
      intro C' B' hB' hC' hB'R
      refine ⟨by rw [hB'.frontier_eq]; exact hB', ?_, fun i hi => ?_⟩
      · rw [hB'.frontier_eq]
        refine union_subset (fun z hz => ?_) (hGsub.trans subset_union_right)
        rcases hfr R₀ hR₀ (hC' hz) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (hsub h')
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · refine disjoint_interior_frontier.mono_right ?_
          rw [hB'.frontier_eq]
          exact subset_union_right
        · exact (hint R₀ hR₀ i hi).mono_left (interior_mono hB'R)
    obtain ⟨hf₁, hfr₁, hint₁⟩ := hnew hB₁ (hCU ▸ subset_union_left) hB₁R
    obtain ⟨hf₂, hfr₂, hint₂⟩ := hnew hB₂ (hCU ▸ subset_union_right) hB₂R
    have hold : ∀ R ∈ 𝓡 \ {R₀}, Disjoint (interior R) R₀ := fun R ⟨hR, hRne⟩ =>
      ((hpw hR hR₀ hRne).closure_right isOpen_interior).mono_right
        (hfill R₀ hR₀).subset_closure_interior
    refine ⟨insert B₁ (insert B₂ (𝓡 \ {R₀})), ((hf.sdiff).insert _).insert _, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : ⋃₀ 𝓡 = R₀ ∪ ⋃₀ (𝓡 \ {R₀}) := by
        rw [← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hR₀]
      rw [sUnion_insert, sUnion_insert, ← union_assoc, hBU, ← h0, hU]
    · rintro R (rfl | rfl | ⟨hR, -⟩)
      · exact hf₁
      · exact hf₂
      · exact hfill R hR
    · rintro R (rfl | rfl | ⟨hR, -⟩)
      · exact hfr₁
      · exact hfr₂
      · exact (hfr R hR).trans (union_subset_union_right _ hsub)
    · rintro R (rfl | rfl | hR) i hi
      · exact hint₁ i hi
      · exact hint₂ i hi
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact (hold R hR).mono_right hGR₀
        · exact hint R hR.1 i hi
    · have h₁₂ : Disjoint (interior B₁) (interior B₂) := by
        refine Set.disjoint_left.2 fun z hz₁ hz₂ => ?_
        have hzG : z ∈ G j := by
          have : z ∈ B₁ ∩ B₂ := ⟨interior_subset hz₁, interior_subset hz₂⟩
          rw [hBI] at this
          exact this
        exact Set.disjoint_left.1 (hint₁ j (Finset.mem_insert_self j s)) hz₁ hzG
      have hRi : ∀ {B' : Set (Fin 2 → ℝ)}, B' ⊆ R₀ → ∀ R ∈ 𝓡 \ {R₀},
          Disjoint (interior B') (interior R) := fun hB' R hR =>
        ((hold R hR).mono_right (interior_subset.trans hB')).symm
      rw [pairwise_insert, pairwise_insert]
      refine ⟨⟨hpw.mono sdiff_subset, fun R hR _ => ⟨hRi hB₂R R hR, (hRi hB₂R R hR).symm⟩⟩, ?_⟩
      rintro R (rfl | hR) _
      · exact ⟨h₁₂, h₁₂.symm⟩
      · exact ⟨hRi hB₁R R hR, (hRi hB₁R R hR).symm⟩

/-! ### Regions of caps in a level -/

section Level

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- The plane coordinates `x ↦ tail (e x)` of a chart `e`, as an affine map. -/
noncomputable def chartTail (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  (LinearMap.funLeft ℝ ℝ Fin.succ).toAffineMap.comp e.toAffineEquiv.toAffineMap

theorem chartTail_apply (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    chartTail e x = Fin.tail (e x) := rfl

/-- The plane coordinates of a chart with first coordinate `ℓ` are injective on each level. -/
theorem injOn_chartTail (he : ∀ x, e x 0 = ℓ x) (r : ℝ) :
    InjOn (chartTail e) {x | ℓ x = r} := fun x hx x' hx' h => by
  have h0 : e x 0 = e x' 0 := by rw [he, he]; exact hx.trans hx'.symm
  rw [chartTail_apply, chartTail_apply] at h
  exact e.injective (by rw [← Fin.cons_self_tail (e x), ← Fin.cons_self_tail (e x'), h0, h])

/-- Every point of the plane has a preimage in the level. -/
theorem exists_chartTail_eq (he : ∀ x, e x 0 = ℓ x) (r : ℝ) (z : Fin 2 → ℝ) :
    ∃ x, ℓ x = r ∧ chartTail e x = z :=
  ⟨e.symm (Fin.cons r z), by rw [← he, ContinuousAffineEquiv.apply_symm_apply, Fin.cons_zero],
    by rw [chartTail_apply, ContinuousAffineEquiv.apply_symm_apply, Fin.tail_cons]⟩

/-- **The planar picture of a cap**: the plane coordinates carry a planar PL disk of a level onto
a planar filling of the image of its rim. -/
theorem PLHomeo.isPLBallFilling_chartTail (he : ∀ x, e x 0 = ℓ x) {E : Set (Fin 3 → ℝ)} {r : ℝ}
    (hE : E ⊆ {x | ℓ x = r}) (Ψ : PLHomeo E (closedDisk 2)) :
    IsPLBallFilling 2 (chartTail e '' chartRim Ψ) (chartTail e '' E) := by
  set Λ := levelChart he r
  have hfill : IsPLBallFilling 2 (Λ.imageSet (chartRim Ψ)) (Λ.imageSet E) := by
    refine isPLBallFilling_iff.2 ⟨Λ.imageSet_mono (chartRim_subset _), Λ.transport hE Ψ,
      fun y => ?_⟩
    obtain ⟨y, hyT, hyD⟩ := y
    rw [PLHomeo.transport_apply]
    exact ⟨fun hy => ⟨hyT, hyD, hy⟩, fun ⟨_, _, hy⟩ => hy⟩
  have himg : ∀ X ⊆ {x : Fin 3 → ℝ | ℓ x = r}, Λ.imageSet X = chartTail e '' X := by
    intro X hX
    ext z
    constructor
    · rintro ⟨hz, hzX⟩
      refine ⟨_, hzX, ?_⟩
      have := (Λ.homeo.apply_symm_apply ⟨z, hz⟩)
      rw [Subtype.ext_iff] at this
      exact this
    · rintro ⟨x, hx, rfl⟩
      exact (Λ.mem_imageSet X ⟨x, hX hx⟩).2 hx
  rw [← himg _ ((chartRim_subset Ψ).trans hE), ← himg _ hE]
  exact hfill

/-- **Lifting a planar disk to a level**: `{x | ℓ x = r ∧ tail (e x) ∈ R}` is a planar PL disk of
the level for every planar PL disk `R`. -/
noncomputable def PLHomeo.levelLift (he : ∀ x, e x 0 = ℓ x) (r : ℝ) {R : Set (Fin 2 → ℝ)}
    (Φ : PLHomeo R (closedDisk 2)) :
    PLHomeo {x | ℓ x = r ∧ chartTail e x ∈ R} (closedDisk 2) :=
  ((levelChart he r).restrictIff
    (fun (z : Fin 3 → ℝ) (hz : z ∈ {x | ℓ x = r ∧ chartTail e x ∈ R}) => hz.1) (subset_univ R)
    fun x => show chartTail e x ∈ R ↔ _ from ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩).trans Φ

/-- **A cap of a level cut by disjoint crosscuts.** Let `B` be a planar PL disk in the level
`{ℓ = r}` (chart `Ψ`), `e` a chart with first coordinate `ℓ`, and finitely many pairwise disjoint
crosscuts of `B` (rel. `chartRim Ψ`) along polygons in the level. Then `B` is the union of
finitely many planar PL disks of the level whose rims lie in the rim of `B` and the crosscuts,
which meet the crosscuts only in their rims, and which pairwise meet only in their rims. -/
theorem PLHomeo.exists_level_regions_of_crosscuts (he : ∀ x, e x 0 = ℓ x) {r : ℝ}
    {B : Set (Fin 3 → ℝ)} (hB : B ⊆ {x | ℓ x = r}) (Ψ : PLHomeo B (closedDisk 2)) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) {L : ι → List (Fin 3 → ℝ)} {x y : ι → Fin 3 → ℝ}
    {m : ι → List (Fin 3 → ℝ)} (hc : ∀ i ∈ s, IsCrosscut (L i) (chartRim Ψ) B (x i) (y i) (m i))
    (hL : ∀ i ∈ s, polygonSet (L i) ⊆ {x | ℓ x = r})
    (hd : (s : Set ι).PairwiseDisjoint fun i => pathSet (x i :: (m i ++ [y i]))) :
    ∃ 𝓡 : Set (Set (Fin 3 → ℝ)), 𝓡.Finite ∧ ⋃₀ 𝓡 = B ∧
      (∀ R ∈ 𝓡, Nonempty (PLHomeo R (closedDisk 2))) ∧
      (∀ R ∈ 𝓡, ∀ Ψ' : PLHomeo R (closedDisk 2),
        chartRim Ψ' ⊆ chartRim Ψ ∪ ⋃ i ∈ s, pathSet (x i :: (m i ++ [y i]))) ∧
      (∀ R ∈ 𝓡, ∀ Ψ' : PLHomeo R (closedDisk 2), ∀ i ∈ s,
        pathSet (x i :: (m i ++ [y i])) ∩ R ⊆ chartRim Ψ') ∧
      𝓡.Pairwise fun R R' => ∀ (Ψ₁ : PLHomeo R (closedDisk 2)) (Ψ₂ : PLHomeo R' (closedDisk 2)),
        R ∩ R' ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂ := by
  classical
  set f := chartTail e with hfdef
  set T := {x : Fin 3 → ℝ | ℓ x = r} with hT
  set G : ι → Set (Fin 3 → ℝ) := fun i => pathSet (x i :: (m i ++ [y i])) with hG
  have hinj : InjOn f T := injOn_chartTail he r
  have hCT : chartRim Ψ ⊆ T := (chartRim_subset Ψ).trans hB
  have hGT : ∀ i ∈ s, G i ⊆ T := fun i hi => (hc i hi).subset.trans hB
  have hfill := Ψ.isPLBallFilling_chartTail he hB
  have hc' : ∀ i ∈ s, IsCrosscut ((L i).map f) (f '' chartRim Ψ) (f '' B) (f (x i)) (f (y i))
      ((m i).map f) := fun i hi => (hc i hi).map f hinj (hL i hi) hB hCT
  have hG' : ∀ i, pathSet (f (x i) :: ((m i).map f ++ [f (y i)])) = f '' G i := fun i => by
    rw [show f (x i) :: ((m i).map f ++ [f (y i)]) = (x i :: (m i ++ [y i])).map f by simp,
      pathSet_map]
  have hd' : (s : Set ι).PairwiseDisjoint
      fun i => pathSet (f (x i) :: ((m i).map f ++ [f (y i)])) := by
    intro i hi j hj hij
    simp only [Function.onFun, hG']
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (hGT j hj hb) (hGT i hi ha) hab
    exact Set.disjoint_left.1 (hd hi hj hij) ha (this ▸ hb)
  obtain ⟨𝓡', hf', hU', hfill', hfr', hint', hpw'⟩ := hfill.exists_regions_of_crosscuts s hc' hd'
  set lift : Set (Fin 2 → ℝ) → Set (Fin 3 → ℝ) := fun R' => {x | ℓ x = r ∧ f x ∈ R'} with hlift
  have himg : ∀ R', f '' lift R' = R' := fun R' => by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hz
      obtain ⟨x, hx, hxz⟩ := exists_chartTail_eq he r z
      exact ⟨x, ⟨hx, hxz ▸ hz⟩, hxz⟩
  -- rims of lifted regions
  have hrim : ∀ R' ∈ 𝓡', ∀ Ψ' : PLHomeo (lift R') (closedDisk 2), ∀ z,
      z ∈ chartRim Ψ' ↔ ℓ z = r ∧ f z ∈ frontier R' := by
    intro R' _ Ψ' z
    have h := Ψ'.isPLBallFilling_chartTail he
      (fun (w : Fin 3 → ℝ) (hw : w ∈ lift R') => hw.1)
    rw [himg] at h
    rw [h.frontier_eq]
    constructor
    · intro hz
      exact ⟨(chartRim_subset Ψ' hz).1, z, hz, rfl⟩
    · rintro ⟨hz, z', hz', hzz'⟩
      have := hinj (chartRim_subset Ψ' hz').1 hz hzz'
      exact this ▸ hz'
  have hfr_sub : ∀ R' ∈ 𝓡', frontier R' ⊆ R' := fun R' hR' =>
    (hfill' R' hR').isClosed.frontier_subset
  refine ⟨lift '' 𝓡', hf'.image _, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨R', hR', rfl⟩, hz, hzR'⟩
      have : f z ∈ f '' B := hU' ▸ mem_sUnion_of_mem hzR' hR'
      obtain ⟨z', hz', hzz'⟩ := this
      exact hinj (hB hz') hz hzz' ▸ hz'
    · intro hz
      obtain ⟨R', hR', hzR'⟩ := mem_sUnion.1 (hU'.symm ▸ mem_image_of_mem f hz : f z ∈ ⋃₀ 𝓡')
      exact ⟨lift R', ⟨R', hR', rfl⟩, hB hz, hzR'⟩
  · rintro _ ⟨R', hR', rfl⟩
    obtain ⟨-, Φ, -⟩ := hfill' R' hR'
    exact ⟨Φ.levelLift he r⟩
  · rintro _ ⟨R', hR', rfl⟩ Ψ' z hz
    obtain ⟨hzr, hzf⟩ := (hrim R' hR' Ψ' z).1 hz
    rcases hfr' R' hR' hzf with ⟨z', hz', hzz'⟩ | hzi
    · exact Or.inl (hinj (hCT hz') hzr hzz' ▸ hz')
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzi
      rw [hG'] at hzi
      obtain ⟨z', hz', hzz'⟩ := hzi
      exact Or.inr (mem_iUnion₂.2 ⟨i, hi, hinj (hGT i hi hz') hzr hzz' ▸ hz'⟩)
  · rintro _ ⟨R', hR', rfl⟩ Ψ' i hi z ⟨hzG, hzr, hzR⟩
    refine (hrim R' hR' Ψ' z).2 ⟨hzr, ?_⟩
    have hzG' : f z ∈ pathSet (f (x i) :: ((m i).map f ++ [f (y i)])) := by
      rw [hG']; exact mem_image_of_mem f hzG
    by_contra hzf
    have hzi : f z ∈ interior R' := self_sdiff_frontier R' ▸ ⟨hzR, hzf⟩
    exact Set.disjoint_left.1 (hint' R' hR' i hi) hzi hzG'
  · rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩ hne Ψ₁ Ψ₂ z ⟨⟨hzr, hz₁⟩, ⟨-, hz₂⟩⟩
    have hR : R₁ ≠ R₂ := fun h => hne (by rw [h])
    have hd₁₂ := hpw' hR₁ hR₂ hR
    have hnot : ∀ {A A' : Set (Fin 2 → ℝ)}, A' ⊆ closure (interior A') →
        Disjoint (interior A) (interior A') → f z ∈ A' → f z ∉ interior A := by
      intro A A' hA' hdis hzA' hzi
      obtain ⟨w, hw⟩ := (mem_closure_iff_nhds.1 (hA' hzA') (interior A)
        (isOpen_interior.mem_nhds hzi))
      exact Set.disjoint_left.1 hdis hw.1 hw.2
    refine ⟨(hrim R₁ hR₁ Ψ₁ z).2 ⟨hzr, ⟨subset_closure hz₁, hnot (hfill' R₂ hR₂).subset_closure_interior
      hd₁₂ hz₂⟩⟩, (hrim R₂ hR₂ Ψ₂ z).2 ⟨hzr, ⟨subset_closure hz₂,
      hnot (hfill' R₁ hR₁).subset_closure_interior hd₁₂.symm hz₁⟩⟩⟩

end Level


/-! ### Faces of sphere complexes -/

/-- **Faces of a sphere complex have at most three vertices**: the space of a finite complex in
`ℝ³` that is a PL 2-sphere is locally planar. -/
theorem card_le_three_of_plHomeo_space {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K₀.faces.Finite) (φ : PLHomeo K₀.space (diskBoundary 3)) :
    ∀ σ ∈ K₀.faces, σ.card ≤ 3 := fun _ hσ =>
  (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo).card_le_three (by norm_num) hKf hσ

/-- **Generic flat box charts for sphere complexes**: `exists_isGenericFlatBoxChart` without the
dimension hypothesis, for the complexes of `AlexanderSaddlePetalFlatBoxReduction`. -/
theorem exists_isGenericFlatBoxChart_of_plHomeo {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} (hKf : K₀.faces.Finite)
    (φ : PLHomeo K₀.space (diskBoundary 3)) (hℓ : ℓ ≠ 0)
    (hne : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v ≠ ℓ p) :
    ∃ e, IsGenericFlatBoxChart K₀ ℓ p e :=
  exists_isGenericFlatBoxChart hKf hℓ hne (card_le_three_of_plHomeo_space hKf φ)

end FCT.Geometry
