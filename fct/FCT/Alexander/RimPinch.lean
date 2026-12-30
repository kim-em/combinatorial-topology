module

public import FCT.Alexander.BoxRunFill
public import FCT.Alexander.PetalNest

/-!
# The touching rim case from the thin filling of a pinched stack

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10; Hatcher, *Notes on
Basic 3-Manifold Topology*, proof of Theorem 1.1, the saddle picture). The touching rim case
(`RimTouchFillingZero`, `FCT.Alexander.PetalTouch`) is the rim-cap case with relaxed caps: caps at
the level of the vertex `p` may meet, in `p`. Its rim stack has a bottom polygon that visits `p`
once for every cap through `p` it runs along, so it is a stack pinched at one point with several
runs, the setting of `StackPinchThinFilling` (`FCT.Alexander.BoxCut`). This file proves the
reduction `rimTouchFillingZero_of_stackPinchThinFilling`, and with it Alexander's theorem from the
pinched thin filling and the blocked saddle pieces (`ballFilling_three_of_stackPinch_blocked`), or
from the pinched thin filling, the flat moves and the nested petals
(`ballFilling_three_of_stackPinch_flatMove_nested`).

* **The bottom polygon lies on the caps** (`IsRimStack.stackLevel_subset_sUnion_of_petal`): the
  walk along the lower pages of `IsRimStack.stackLevel_subset_levelCap`, for relaxed caps.
* **Runs of a finite set of indices** (`exists_runs`): the indices off `p` form finitely many
  separated intervals.
* **The loops are simple** (`IsRimStack.isSimplePolygon_loop`): the merged loop of every interval
  (`stackLoop`), as `IsRimStack.isSimplePolygon_merged` for one run.
* **Each loop runs along its own cap** (`IsRimStack.exists_cap_loop`,
  `IsRimStack.false_of_loops_cap`): a loop minus `p` is preconnected, so it lies in one cap, on the
  rim of every chart; two loops on one cap would give four segments of its rim from `p`, meeting
  only in `p` (`IsRimStack.disjoint_arcs`), against `false_of_three_arcs_chartRim`. So the fillings
  of the loops meet only in `p`.
* **The reductions** (`rimTouchFillingZero_of_stackPinchThinFilling`,
  `ballFilling_three_of_stackPinch_blocked`, `ballFilling_three_of_stackPinch_flatMove_nested`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace FCT.Geometry

/-! ### The bottom polygon lies on the relaxed caps -/

section RimBottom

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- **The bottom polygon of a rim stack lies on the relaxed caps.** As
`IsRimStack.stackLevel_subset_levelCap`, for a relaxed cap family (caps at the level of `p` may
meet in `p`) with `p` on a cap: walking along the cycle from an edge at `p`, every lower page is
missed by `S`, and every segment of the bottom polygon lies on the caps. -/
theorem IsRimStack.stackLevel_subset_sUnion_of_petal (h : IsRimStack K p b S 𝓔 n E β)
    (hKS : IsLocallyPlanar K.space) (hpK : p ∈ K.vertices) {a c d : ℝ}
    {H : Finset ℝ} (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0)
    (hcp : c < p 0) (hpd : p 0 < d) (hoffH : ∀ h ∈ H, h ≠ p 0 → h ∉ Icc c d)
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔)
    (hpet : {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
      p ∈ closure C} = ∅)
    (hp𝓔 : p ∈ ⋃₀ 𝓔) :
    stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ ⋃₀ 𝓔 := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  have hpb : p 0 < β := h.lt_top
  have hβb : β < b := h.top_lt
  set c' := max a c with hc'
  have hc'p : c' < p 0 := max_lt hap hcp
  have hac' : a ≤ c' := le_max_left _ _
  have hcc' : c ≤ c' := le_max_right _ _
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp_def
  set σ : ℕ → Set (Fin 3 → ℝ) := fun i => segment ℝ (cp i) (cp (cycSucc n i)) with hσ
  choose! T hTK hT3 h1 h2 h3 h4 using fun i (hi : i < n) => (hE.adj i hi).2
  set L : ℕ → Set (Fin 3 → ℝ) := fun i =>
    convexHull ℝ (T i : Set (Fin 3 → ℝ)) ∩ {x | c' < x 0 ∧ x 0 < p 0} with hL
  have hsucc : ∀ i < n, cycSucc n i < n := fun i _ => cycSucc_lt hn
  have hσS : ∀ i < n, σ i ⊆ S := fun i hi => h.segment_subset hi ⟨le_rfl, hpb.le⟩
  have hcpT : ∀ i < n, cp i ∈ convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    segment_subset_convexHull (h1 i hi) (h2 i hi) (h.crossPoint_mem_segment hi)
  have hcpT' : ∀ i < n, cp (cycSucc n i) ∈ convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    segment_subset_convexHull (h3 i hi) (h4 i hi) (h.crossPoint_mem_segment (hsucc i hi))
  have hσT : ∀ i < n, σ i ⊆ convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    (convex_convexHull ℝ _).segment_subset (hcpT i hi) (hcpT' i hi)
  have hσl : ∀ i < n, ∀ x ∈ σ i, x 0 = p 0 := fun i hi x hx =>
    (convex_hyperplane heightZero.isLinear (p 0)).segment_subset
      (h.crossPoint_bottom_apply hi) (h.crossPoint_bottom_apply (hsucc i hi)) hx
  -- the dichotomy for the lower pages
  have hO : IsOpen (⋃₀ 𝓔)ᶜ := h𝓔.isClosed_sUnion.isOpen_compl
  have hSO : S ∩ (⋃₀ 𝓔)ᶜ ⊆ K.space := fun x hx => (hcov hx.1).resolve_right hx.2
  have hdich : ∀ i < n, L i ⊆ S ∨ Disjoint (L i) S := by
    intro i hi
    refine subset_or_disjoint_of_isPreconnected hSl hKS hSc hO hSO ?_ ?_ ?_
    · exact ((convex_convexHull ℝ _).inter ((convex_halfSpace_gt heightZero.isLinear c').inter
        (convex_halfSpace_lt heightZero.isLinear (p 0)))).isPreconnected
    · exact fun x hx => Geometry.SimplicialComplex.convexHull_subset_space (hTK i hi) hx.1
    · rintro x ⟨-, hx1, hx2⟩ hxC
      obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hxC
      obtain ⟨r, hr, hEr⟩ := h𝓔.level E' hE'
      have hxr : x 0 = r := hEr hxE'
      exact hoffH r hr (by rw [← hxr]; exact hx2.ne)
        ⟨by rw [← hxr]; linarith, by rw [← hxr]; linarith⟩
  -- a missed page puts its segment on the caps
  have hcaps : ∀ i < n, Disjoint (L i) S → ∀ u ∈ T i, u 0 < a → σ i \ {p} ⊆ ⋃₀ 𝓔 := by
    rintro i hi hdis u huT hua y ⟨hyσ, -⟩
    by_contra hyC
    have hyS := hσS i hi hyσ
    obtain ⟨W, hW, hyW, hKW⟩ := hSl.exists_isOpen_inter_subset hKS hO hSO ⟨hyS, hyC⟩
    have hy0 := hσl i hi y hyσ
    have ht : Tendsto (fun t : ℝ => AffineMap.lineMap y u t) (𝓝[>] 0) (𝓝 y) := by
      have := (AffineMap.lineMap_continuous (p := y) (q := u) (R := ℝ)).tendsto 0
      rw [AffineMap.lineMap_apply_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpos : 0 < min 1 ((p 0 - c') / (p 0 - u 0)) :=
      lt_min one_pos (div_pos (by linarith) (by linarith))
    obtain ⟨t, htW, ht⟩ :=
      ((ht.eventually (hW.mem_nhds hyW)).and (Ioo_mem_nhdsGT hpos)).exists
    have hlm0 : (AffineMap.lineMap y u t) 0 = p 0 + t * (u 0 - p 0) := by
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0]
      ring
    have hmemT : AffineMap.lineMap y u t ∈ convexHull ℝ (T i : Set (Fin 3 → ℝ)) :=
      (convex_convexHull ℝ _).lineMap_mem (hσT i hi hyσ)
        (subset_convexHull ℝ _ (Finset.mem_coe.2 huT)) ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have htc : t * (p 0 - u 0) < p 0 - c' :=
      (lt_div_iff₀ (by linarith)).1 (ht.2.trans_le (min_le_right _ _))
    have hL' : AffineMap.lineMap y u t ∈ L i :=
      ⟨hmemT, by rw [hlm0]; linarith, by rw [hlm0]; nlinarith [ht.1]⟩
    exact Set.disjoint_left.1 hdis hL'
      (hKW ⟨Geometry.SimplicialComplex.convexHull_subset_space (hTK i hi) hmemT, htW⟩)
  -- a full page next to `p` gives a petal
  have hB : ∀ i < n, (E i).1 = p → (E (cycSucc n i)).1 ≠ p → ¬ L i ⊆ S := by
    intro i hi hP hP' hLS
    have hi' := hsucc i hi
    have hyp : cp (cycSucc n i) ≠ p := h.crossPoint_bottom_ne hpK hi' hP'
    have hσi : σ i = segment ℝ p (cp (cycSucc n i)) := by
      simp only [hσ, hcp_def, crossPoint_bottom_of_fst_eq hP]
    have hZV : openSegment ℝ p (cp (cycSucc n i)) ⊆
        vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p := by
      intro z hz
      have hzσ : z ∈ σ i := hσi ▸ openSegment_subset_segment ℝ _ _ hz
      refine ⟨⟨hσS i hi hzσ, hσl i hi z hzσ⟩, ?_⟩
      rintro (hzp | hzA)
      · rw [hzp] at hz
        exact hyp (left_mem_openSegment_iff.1 hz).symm
      · obtain ⟨E', ⟨hE', hE'l⟩, hzE'⟩ := mem_sUnion.1 hzA
        obtain ⟨Ψ⟩ := h𝓔.disk E' hE'
        exact h.notMem_of_lowerPage hv hap hc'p hSl hi hP hP' (hTK i hi) (hT3 i hi) (h1 i hi)
          (h3 i hi) (h4 i hi) hLS hz Ψ (h𝓔.subset E' hE') hE'l hzE'
    have hm := midpoint_mem_openSegment (𝕜 := ℝ) p (cp (cycSucc n i))
    have hC : connectedComponentIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p)
        (midpoint ℝ p (cp (cycSucc n i))) ∈
        {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
          p ∈ closure C} := by
      refine ⟨⟨_, hZV hm, rfl⟩, ?_⟩
      have hsub := (convex_openSegment p
        (cp (cycSucc n i))).isPreconnected.subset_connectedComponentIn hm hZV
      exact closure_mono hsub (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
    rw [hpet] at hC
    exact hC
  -- consecutive pages through an edge not at `p` meet
  have hover : ∀ i < n, (E (cycSucc n i)).1 ≠ p → (L i ∩ L (cycSucc n i)).Nonempty := by
    intro i hi hP'
    have hi' := hsucc i hi
    have hua := (h.fst_eq_or_lt hv hi').resolve_left hP'
    have hvb := h.snd_gt hi'
    have hmix : (heightZero (E (cycSucc n i)).1 - (c' + p 0) / 2) *
        (heightZero (E (cycSucc n i)).2 - (c' + p 0) / 2) < 0 :=
      mul_neg_of_neg_of_pos (by simp only [heightZero_apply]; linarith)
        (by simp only [heightZero_apply]; linarith)
    have hx := FCT.Geometry.crossPoint_mem_segment hmix
    have hx0 : (crossPoint heightZero ((c' + p 0) / 2) (E (cycSucc n i)).1
        (E (cycSucc n i)).2) 0 = (c' + p 0) / 2 :=
      FCT.Geometry.apply_crossPoint (ℓ := heightZero) (by simp only [heightZero_apply]; linarith)
    exact ⟨_, ⟨segment_subset_convexHull (h3 i hi) (h4 i hi) hx, by rw [hx0]; linarith,
      by rw [hx0]; linarith⟩, ⟨segment_subset_convexHull (h1 _ hi') (h2 _ hi') hx,
      by rw [hx0]; linarith, by rw [hx0]; linarith⟩⟩
  -- the invariant along the cycle
  set Q : ℕ → Prop := fun i => σ i ⊆ ⋃₀ 𝓔 ∧ ((E (cycSucc n i)).1 ≠ p → Disjoint (L i) S) with hQ
  have hQP : ∀ i < n, (E i).1 = p → Q i := by
    intro i hi hP
    have hi' := hsucc i hi
    by_cases hP' : (E (cycSucc n i)).1 = p
    · refine ⟨?_, fun h' => absurd hP' h'⟩
      have : σ i = {p} := by
        simp only [hσ, hcp_def, crossPoint_bottom_of_fst_eq hP, crossPoint_bottom_of_fst_eq hP',
          segment_same]
      rw [this]
      exact singleton_subset_iff.2 hp𝓔
    · have hdis : Disjoint (L i) S := (hdich i hi).resolve_left (hB i hi hP hP')
      refine ⟨fun x hx => ?_, fun _ => hdis⟩
      have hua := (h.fst_eq_or_lt hv hi').resolve_left hP'
      by_cases hxp : x = p
      · exact hxp ▸ hp𝓔
      · exact hcaps i hi hdis _ (h3 i hi) hua ⟨hx, hxp⟩
  have hQs : ∀ i < n, Q i → Q (cycSucc n i) := by
    intro i hi hQi
    have hi' := hsucc i hi
    by_cases hP' : (E (cycSucc n i)).1 = p
    · exact hQP _ hi' hP'
    have hdis : Disjoint (L (cycSucc n i)) S := by
      refine (hdich _ hi').resolve_left fun hsub => ?_
      obtain ⟨x, hx1, hx2⟩ := hover i hi hP'
      exact Set.disjoint_left.1 (hQi.2 hP') hx1 (hsub hx2)
    refine ⟨fun x hx => ?_, fun _ => hdis⟩
    have hua := (h.fst_eq_or_lt hv hi').resolve_left hP'
    by_cases hxp : x = p
    · exact hxp ▸ hp𝓔
    · exact hcaps _ hi' hdis _ (h1 _ hi') hua ⟨hx, hxp⟩
  have hall : ∀ i < n, Q i := by
    intro i hi
    by_contra hQi
    obtain ⟨i₀, hi₀, hP₀⟩ := h.rim
    obtain ⟨j, hj, hQj, hQj'⟩ :=
      exists_cycSucc_of_exists (P := Q) ⟨i₀, hi₀, hQP i₀ hi₀ hP₀⟩ ⟨i, hi, hQi⟩
    exact hQj' (hQs j hj hQj)
  rw [h.stackLevel_bottom_eq]
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  exact (hall i (Finset.mem_range.1 hi)).1 hxi

end RimBottom

/-! ### Runs of indices -/

section Runs

/-- **The runs of a set of indices**: the indices `i < n` with a property `Q` form finitely many
intervals `[α m, β m]` (`m < r`), in increasing order and separated by at least one index. -/
theorem exists_runs (Q : ℕ → Prop) [DecidablePred Q] : ∀ n : ℕ,
    ∃ (r : ℕ) (α β : ℕ → ℕ), (∀ m < r, α m ≤ β m ∧ β m < n) ∧
      (∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m') ∧
      ∀ i < n, (Q i ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)
  | 0 => ⟨0, fun _ => 0, fun _ => 0, fun m hm => absurd hm (Nat.not_lt_zero _),
      fun m hm => absurd hm (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨r, α, β, h1, h2, h3⟩ := exists_runs Q n
    by_cases hQ : Q n
    · by_cases hext : 0 < r ∧ β (r - 1) + 1 = n
      · refine ⟨r, α, fun m => if m = r - 1 then n else β m, fun m hm => ?_, ?_, fun i hi => ?_⟩
        · have := h1 m hm
          dsimp only
          split_ifs with hmr
          · have := h1 (r - 1) (by omega); omega
          · omega
        · intro m hm m' hm' hmm'
          have hmr : m ≠ r - 1 := by omega
          simp only [hmr, ite_false]
          exact h2 m hm m' hm' hmm'
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [h3 i hi]
            constructor
            · rintro ⟨m, hm, ha, hb⟩
              refine ⟨m, hm, ha, ?_⟩
              dsimp only
              split_ifs <;> omega
            · rintro ⟨m, hm, ha, hb⟩
              refine ⟨m, hm, ha, ?_⟩
              dsimp only at hb
              split_ifs at hb with hmr
              · subst hmr; omega
              · exact hb
          · simp only [hQ, true_iff]
            exact ⟨r - 1, by omega, by have := h1 (r - 1) (by omega); omega, by simp⟩
      · refine ⟨r + 1, fun m => if m = r then n else α m, fun m => if m = r then n else β m,
          fun m hm => ?_, fun m hm m' hm' hmm' => ?_, fun i hi => ?_⟩
        · dsimp only
          split_ifs with hmr
          · omega
          · have := h1 m (by omega); omega
        · have hmr : m ≠ r := by omega
          simp only [hmr, ite_false]
          split_ifs with hm'r
          · have hb := (h1 m (by omega)).2
            rcases Nat.lt_or_ge m (r - 1) with hlt | hge
            · have := h2 m (by omega) (r - 1) (by omega) hlt
              have := h1 (r - 1) (by omega)
              omega
            · have hm1 : m = r - 1 := by omega
              subst hm1
              omega
          · exact h2 m (by omega) m' (by omega) hmm'
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [h3 i hi]
            constructor
            · rintro ⟨m, hm, ha, hb⟩
              refine ⟨m, by omega, ?_⟩
              have hmr : m ≠ r := by omega
              simp only [hmr, ite_false]
              exact ⟨ha, hb⟩
            · rintro ⟨m, hm, ha, hb⟩
              dsimp only at ha hb
              split_ifs at ha hb with hmr
              · omega
              · exact ⟨m, by omega, ha, hb⟩
          · simp only [hQ, true_iff]
            exact ⟨r, by omega, by simp, by simp⟩
    · refine ⟨r, α, β, fun m hm => ?_, h2, fun i hi => ?_⟩
      · have := h1 m hm; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h3 i hi
        · simp only [hQ, false_iff, not_exists, not_and]
          intro m hm _ hb
          have := (h1 m hm).2
          omega

end Runs

/-! ### The loops of a pinched rim stack -/

section Loops

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- **The merged loop of an interval of edges off `p` is simple.** Let the edges `i₀, …, j₀` of a
rim stack not start at `p`, and the edges just before and just after them start at `p`. Then the
bottom crossing points of the edges `i₀, …, j₀`, closed up through `p` (`stackLoop`), form a simple
polygon, as for one run (`IsRimStack.isSimplePolygon_merged`): its segments are segments of the
bottom polygon with different indices, and an interval of one edge is impossible
(`IsRimStack.fst_ne_of_fst_eq_of_fst_ne`). -/
theorem IsRimStack.isSimplePolygon_loop (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) (hpK : p ∈ K.vertices)
    {i₀ j₀ : ℕ} (hij : i₀ ≤ j₀) (hjn : j₀ + 1 < n) (hoff : ∀ i, i₀ ≤ i → i ≤ j₀ → (E i).1 ≠ p)
    (hend : (E (j₀ + 1)).1 = p) (hstart : (E (cycPred n i₀)).1 = p) :
    IsSimplePolygon
      (stackLoop (crossStackBase E) (crossStackDir E) (p 0) (Fin.tail p) i₀ j₀) := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn0 := hE.ne_zero
  set len := j₀ + 1 - i₀ with hlen
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp
  set e₀ := cycPred n i₀ with he₀
  have he₀n : e₀ < n := cycPred_lt (by omega)
  have hse₀ : cycSucc n e₀ = i₀ := cycSucc_cycPred (by omega)
  have he₀I : e₀ < i₀ ∨ j₀ < e₀ := by
    simp only [he₀, cycPred]; split_ifs <;> omega
  -- an interval has at least two edges
  have hlen2 : 2 ≤ len := by
    by_contra hl
    have hji : j₀ = i₀ := by omega
    have := h.fst_ne_of_fst_eq_of_fst_ne he₀n hstart (by rw [hse₀]; exact hoff i₀ le_rfl hij)
    rw [hse₀, show cycSucc n i₀ = j₀ + 1 by simp [cycSucc, hji, show i₀ + 1 < n by omega]] at this
    exact this hend
  have hcpe : cp e₀ = p := crossPoint_bottom_of_fst_eq hstart
  have hcpl : cp (i₀ + len) = p := by
    rw [show i₀ + len = j₀ + 1 by omega]; exact crossPoint_bottom_of_fst_eq hend
  have hcpne : ∀ j < len, cp (i₀ + j) ≠ p := fun j hj =>
    h.crossPoint_bottom_ne hpK (by omega) (hoff _ (by omega) (by omega))
  set E' : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun j => E (i₀ + j) with hE'
  set ι : ℕ → ℕ := fun j => if j < len then i₀ + j else e₀ with hι
  have hιn : ∀ j < len + 1, ι j < n := fun j hj => by simp only [hι]; split_ifs <;> omega
  have hι1 : ∀ j < len + 1, cp (i₀ + j) = cp (ι j) := by
    intro j hj
    simp only [hι]
    split_ifs with h1
    · rfl
    · rw [show j = len by omega, hcpl, hcpe]
  have hι2 : ∀ j < len + 1, cp (i₀ + cycSucc (len + 1) j) = cp (cycSucc n (ι j)) := by
    intro j hj
    simp only [hι]
    split_ifs with h1
    · have h2 : i₀ + j + 1 < n := by omega
      simp [cycSucc, show j + 1 < len + 1 by omega, h2, ← add_assoc]
    · rw [hse₀]
      simp [cycSucc, show ¬ (j + 1 < len + 1) by omega]
  have hιinj : ∀ i < len + 1, ∀ j < len + 1, ι i = ι j → i = j := by
    intro i hi j hj e
    simp only [hι] at e
    split_ifs at e <;> omega
  have hlevel : ∀ x ∈ polygonSet (crossPolygon heightZero (len + 1) E' (p 0)), x 0 = p 0 := by
    intro x hx
    rw [crossPolygon, polygonSet_map_range _ (by omega)] at hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    have hj' := Finset.mem_range.1 hj
    have hci : (cp (i₀ + j)) 0 = p 0 := by
      rw [hι1 j hj']; exact h.crossPoint_bottom_apply (hιn j hj')
    have hci' : (cp (i₀ + cycSucc (len + 1) j)) 0 = p 0 := by
      rw [hι2 j hj']; exact h.crossPoint_bottom_apply (cycSucc_lt hn0)
    exact (convex_hyperplane heightZero.isLinear (p 0)).segment_subset hci hci' hx
  have hsimple : IsSimplePolygon (crossPolygon heightZero (len + 1) E' (p 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [crossPolygon]; omega
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj e
      have hi' := List.mem_range.1 hi
      have hj' := List.mem_range.1 hj
      change cp (i₀ + i) = cp (i₀ + j) at e
      by_cases hik : i < len <;> by_cases hjk : j < len
      · have := h.crossPoint_bottom_inj hv hap (by omega) (by omega)
          (hoff _ (by omega) (by omega)) e
        omega
      · rw [show j = len by omega, hcpl] at e; exact absurd e (hcpne i hik)
      · rw [show i = len by omega, hcpl] at e; exact absurd e.symm (hcpne j hjk)
      · omega
    · rintro e he f hf hef x ⟨hxe, hxf⟩
      obtain ⟨i, hi, rfl⟩ := (mem_cycleEdges_map_range (by omega)).1 he
      obtain ⟨j, hj, rfl⟩ := (mem_cycleEdges_map_range (by omega)).1 hf
      have hij' : i ≠ j := fun e => hef (by rw [e])
      change x ∈ segment ℝ (cp (i₀ + i)) (cp (i₀ + cycSucc (len + 1) i)) at hxe
      change x ∈ segment ℝ (cp (i₀ + j)) (cp (i₀ + cycSucc (len + 1) j)) at hxf
      rw [hι1 i hi, hι2 i hi] at hxe
      rw [hι1 j hj, hι2 j hj] at hxf
      obtain ⟨h1, h2⟩ := h.mem_segment_inter hv hap (hιn i hi) (hιn j hj)
        (fun e => hij' (hιinj i hi j hj e)) hxe hxf
      change x ∈ ({cp (i₀ + i), cp (i₀ + cycSucc (len + 1) i)} : Set _) ∩
        {cp (i₀ + j), cp (i₀ + cycSucc (len + 1) j)}
      rw [hι1 i hi, hι2 i hi, hι1 j hj, hι2 j hj]
      exact ⟨h1, h2⟩
  have heq : stackLoop (crossStackBase E) (crossStackDir E) (p 0) (Fin.tail p) i₀ j₀ =
      (crossPolygon heightZero (len + 1) E' (p 0)).map tailAffine₃ := by
    rw [stackLoop, crossPolygon, List.range_succ, List.map_append, List.map_append,
      List.range'_eq_map_range, List.map_map, List.map_map, List.map_singleton, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun j _ => ?_
      exact stackVertex_crossStack E (p 0) (i₀ + j)
    · change [Fin.tail p] = [Fin.tail (cp (i₀ + len))]
      rw [hcpl]
  rw [heq]
  exact hsimple.map_of_injOn _ fun x hx y hy hxy =>
    eq_of_tail_eq (hlevel x hx) (hlevel y hy) hxy

end Loops

/-! ### The loops run along their own caps -/

section LoopCaps

/-- A level copy of a planar set is its image under the level embedding. -/
theorem prism_singleton_eq_image (t : ℝ) (Y : Set (Fin 2 → ℝ)) :
    FCT.Geometry.prism {t} Y = levelAffine t '' Y := by
  ext x
  rw [mem_image_levelAffine, mem_prism, mem_singleton_iff]

/-- The merged loop over `[i₀, j₀]`, when the next vertex is the pinch point, as a range. -/
theorem stackLoop_eq_map_range (P w : ℕ → Fin 2 → ℝ) (a : ℝ) (q : Fin 2 → ℝ) {i₀ j₀ : ℕ}
    (hij : i₀ ≤ j₀) (hq : stackVertex P w a (j₀ + 1) = q) :
    stackLoop P w a q i₀ j₀ =
      (List.range (j₀ + 2 - i₀)).map (fun j => stackVertex P w a (i₀ + j)) := by
  rw [stackLoop, show j₀ + 2 - i₀ = (j₀ + 1 - i₀) + 1 by omega, List.range_succ, List.map_append,
    List.range'_eq_map_range, List.map_map, List.map_singleton,
    show i₀ + (j₀ + 1 - i₀) = j₀ + 1 by omega, hq]
  rfl

variable {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {a : ℝ} {q : Fin 2 → ℝ}

/-- **The merged loop lies on the polygon** when the vertices just before and after the interval
are the pinch point: its segments are segments of the polygon. -/
theorem polygonSet_stackLoop_subset {i₀ j₀ : ℕ} (hij : i₀ ≤ j₀) (hjn : j₀ + 1 < n)
    (hq : stackVertex P w a (j₀ + 1) = q) (hq' : stackVertex P w a (cycPred n i₀) = q) :
    polygonSet (stackLoop P w a q i₀ j₀) ⊆ polygonSet (stackPolygon n P w a) := by
  rw [stackLoop_eq_map_range P w a q hij hq, stackPolygon, polygonSet_map_range _ (by omega),
    polygonSet_map_range _ (by omega)]
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
  have hj' := Finset.mem_range.1 hj
  by_cases hjl : j + 1 < j₀ + 2 - i₀
  · refine mem_iUnion₂.2 ⟨i₀ + j, Finset.mem_range.2 (by omega), ?_⟩
    have e1 : cycSucc (j₀ + 2 - i₀) j = j + 1 := by simp [cycSucc, hjl]
    have e2 : cycSucc n (i₀ + j) = i₀ + j + 1 := by
      simp [cycSucc, show i₀ + j + 1 < n by omega]
    rw [e1] at hx
    rw [e2]
    simpa [add_assoc] using hx
  · refine mem_iUnion₂.2 ⟨cycPred n i₀, Finset.mem_range.2 (cycPred_lt (by omega)), ?_⟩
    have e1 : cycSucc (j₀ + 2 - i₀) j = 0 := by simp [cycSucc, hjl]
    rw [e1, add_zero, show i₀ + j = j₀ + 1 by omega, hq] at hx
    rw [cycSucc_cycPred (by omega), hq']
    exact hx

/-- The first segment of the merged loop, from the pinch point. -/
theorem segment_first_subset_stackLoop {i₀ j₀ : ℕ} (hij : i₀ ≤ j₀)
    (hq : stackVertex P w a (j₀ + 1) = q) :
    segment ℝ q (stackVertex P w a i₀) ⊆ polygonSet (stackLoop P w a q i₀ j₀) := by
  rw [stackLoop_eq_map_range P w a q hij hq, polygonSet_map_range _ (by omega)]
  intro x hx
  refine mem_iUnion₂.2 ⟨j₀ + 1 - i₀, Finset.mem_range.2 (by omega), ?_⟩
  have e1 : cycSucc (j₀ + 2 - i₀) (j₀ + 1 - i₀) = 0 := by
    simp [cycSucc, show ¬ (j₀ + 1 - i₀ + 1 < j₀ + 2 - i₀) by omega]
  rw [e1, add_zero, show i₀ + (j₀ + 1 - i₀) = j₀ + 1 by omega, hq]
  exact hx

/-- The last segment of the merged loop, to the pinch point. -/
theorem segment_last_subset_stackLoop {i₀ j₀ : ℕ} (hij : i₀ ≤ j₀)
    (hq : stackVertex P w a (j₀ + 1) = q) :
    segment ℝ (stackVertex P w a j₀) q ⊆ polygonSet (stackLoop P w a q i₀ j₀) := by
  rw [stackLoop_eq_map_range P w a q hij hq, polygonSet_map_range _ (by omega)]
  intro x hx
  refine mem_iUnion₂.2 ⟨j₀ - i₀, Finset.mem_range.2 (by omega), ?_⟩
  have e1 : cycSucc (j₀ + 2 - i₀) (j₀ - i₀) = j₀ - i₀ + 1 := by
    simp [cycSucc, show j₀ - i₀ + 1 < j₀ + 2 - i₀ by omega]
  rw [e1, show i₀ + (j₀ - i₀) = j₀ by omega, show i₀ + (j₀ - i₀ + 1) = j₀ + 1 by omega, hq]
  exact hx

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- **An interval of edges off `p` has at least two edges** (`IsRimStack.fst_ne_of_fst_eq_of_fst_ne`). -/
theorem IsRimStack.lt_of_loop (h : IsRimStack K p b S 𝓔 n E β) {i₀ j₀ : ℕ} (hij : i₀ ≤ j₀)
    (hjn : j₀ + 1 < n) (hoff : ∀ i, i₀ ≤ i → i ≤ j₀ → (E i).1 ≠ p)
    (hend : (E (j₀ + 1)).1 = p) (hstart : (E (cycPred n i₀)).1 = p) : i₀ < j₀ := by
  by_contra hl
  have hji : j₀ = i₀ := by omega
  have he₀n : cycPred n i₀ < n := cycPred_lt (by omega)
  have hse₀ : cycSucc n (cycPred n i₀) = i₀ := cycSucc_cycPred (by omega)
  have := h.fst_ne_of_fst_eq_of_fst_ne he₀n hstart (by rw [hse₀]; exact hoff i₀ le_rfl hij)
  rw [hse₀, show cycSucc n i₀ = j₀ + 1 by simp [cycSucc, hji, show i₀ + 1 < n by omega]] at this
  exact this hend

theorem stackVertex_crossStack_eq_tail_p {i : ℕ} (hP : (E i).1 = p) :
    stackVertex (crossStackBase E) (crossStackDir E) (p 0) i = Fin.tail p := by
  rw [stackVertex_crossStack, crossPoint_bottom_of_fst_eq hP]

theorem IsRimStack.crossPoint_bottom_eq_levelAffine (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ}
    (hi : i < n) : crossPoint heightZero (p 0) (E i).1 (E i).2 =
      levelAffine (p 0) (stackVertex (crossStackBase E) (crossStackDir E) (p 0) i) := by
  have h0 := h.crossPoint_bottom_apply hi
  rw [stackVertex_crossStack, levelAffine_apply]
  conv_lhs => rw [← Fin.cons_self_tail (crossPoint heightZero (p 0) (E i).1 (E i).2)]
  rw [h0]

theorem levelAffine_tail (p : Fin 3 → ℝ) : levelAffine (p 0) (Fin.tail p) = p := by
  rw [levelAffine_apply, Fin.cons_self_tail]

/-- **A loop runs along one cap.** The merged loop of an interval of edges off `p` lies on the
caps (the bottom polygon does); minus `p` it is preconnected and misses `p`, so it lies in one cap
(`IsPetalCapFamily.exists_subset_of_notMem`), at the level of `p`. -/
theorem IsRimStack.exists_cap_loop (h : IsRimStack K p b S 𝓔 n E β)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) (hpK : p ∈ K.vertices)
    {H : Finset ℝ} (h𝓔 : IsPetalCapFamily heightZero H p S 𝓔)
    (hbot : stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ ⋃₀ 𝓔)
    {i₀ j₀ : ℕ} (hij : i₀ ≤ j₀) (hjn : j₀ + 1 < n) (hoff : ∀ i, i₀ ≤ i → i ≤ j₀ → (E i).1 ≠ p)
    (hend : (E (j₀ + 1)).1 = p) (hstart : (E (cycPred n i₀)).1 = p) :
    ∃ E₀ ∈ 𝓔, E₀ ⊆ {x | x 0 = p 0} ∧ FCT.Geometry.prism {p 0}
      (polygonSet (stackLoop (crossStackBase E) (crossStackDir E) (p 0) (Fin.tail p) i₀ j₀)) ⊆
        E₀ := by
  set L := stackLoop (crossStackBase E) (crossStackDir E) (p 0) (Fin.tail p) i₀ j₀ with hL
  have hsimple : IsSimplePolygon L := h.isSimplePolygon_loop hv hap hpK hij hjn hoff hend hstart
  obtain ⟨φ⟩ := hsimple.nonempty_plHomeo
  have hsub : FCT.Geometry.prism {p 0} (polygonSet L) ⊆ ⋃₀ 𝓔 := fun x hx =>
    hbot ⟨hx.1, polygonSet_stackLoop_subset hij hjn (stackVertex_crossStack_eq_tail_p hend)
      (stackVertex_crossStack_eq_tail_p hstart) hx.2⟩
  have hc : Continuous (levelAffine (p 0)) := (levelAffine (p 0)).continuous_of_finiteDimensional
  have hlev : ∀ y, levelAffine (p 0) y = p → y = Fin.tail p := fun y e => by
    rw [← e, levelAffine_apply, Fin.tail_cons]
  set T := levelAffine (p 0) '' (polygonSet L \ {Fin.tail p}) with hT
  have hTpre : IsPreconnected T :=
    ((φ.isJordanCurve.isPathConnected_sdiff_singleton _).isConnected.isPreconnected).image _
      hc.continuousOn
  have hvert : stackVertex (crossStackBase E) (crossStackDir E) (p 0) i₀ ∈ polygonSet L :=
    mem_polygonSet_of_mem (by
      simp only [hL, stackLoop, List.mem_append, List.mem_map, List.mem_range']
      exact Or.inl ⟨i₀, ⟨0, by omega, by simp⟩, rfl⟩)
  have hvq : stackVertex (crossStackBase E) (crossStackDir E) (p 0) i₀ ≠ Fin.tail p := by
    intro e
    have := h.crossPoint_bottom_eq_levelAffine (i := i₀) (by omega)
    rw [e, levelAffine_tail] at this
    exact h.crossPoint_bottom_ne hpK (by omega) (hoff i₀ le_rfl hij) this
  have hTne : T.Nonempty := ⟨_, ⟨_, ⟨hvert, hvq⟩, rfl⟩⟩
  have hpT : p ∉ T := by
    rintro ⟨y, hy, e⟩
    exact hy.2 (hlev y e)
  have hTsub : T ⊆ ⋃₀ 𝓔 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsub (by rw [prism_singleton_eq_image]; exact ⟨y, hy.1, rfl⟩)
  obtain ⟨E₀, hE₀, hTE⟩ := h𝓔.exists_subset_of_notMem hTpre hTne hpT hTsub
  have hcl : polygonSet L ⊆ closure (polygonSet L \ {Fin.tail p}) := fun y hy => by
    by_cases hyq : y = Fin.tail p
    · rw [hyq] at hy ⊢
      exact mem_closure_sdiff_singleton_of_plHomeo φ hy
    · exact subset_closure ⟨hy, hyq⟩
  have hfull : FCT.Geometry.prism {p 0} (polygonSet L) ⊆ E₀ := by
    rw [prism_singleton_eq_image]
    rintro _ ⟨y, hy, rfl⟩
    exact closure_minimal hTE (h𝓔.isClosed hE₀)
      (image_closure_subset_closure_image hc (mem_image_of_mem _ (hcl hy)))
  refine ⟨E₀, hE₀, ?_, hfull⟩
  obtain ⟨r, -, hEr⟩ := h𝓔.level E₀ hE₀
  obtain ⟨x, hx⟩ := hTne
  have hx0 : x 0 = p 0 := by
    obtain ⟨y, -, rfl⟩ := hx
    simp [levelAffine_apply]
  intro z hz
  have h1 : heightZero z = r := hEr hz
  have h2 : heightZero x = r := hEr (hTE hx)
  rw [heightZero_apply] at h1 h2
  show z 0 = p 0
  linarith

/-- **Two segments of the bottom polygon from `p`, of different edges, to different points off `p`,
meet only in `p`** (`IsRimStack.mem_segment_inter`, `IsRimStack.crossPoint_bottom_inj`). -/
theorem IsRimStack.disjoint_arcs (h : IsRimStack K p b S 𝓔 n E β)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) {e e' k k' : ℕ} (he : e < n)
    (he' : e' < n) (hee' : e ≠ e') (hk : k < n) (hk' : k' < n) (hkk' : k ≠ k')
    (hPk : (E k).1 ≠ p)
    (hσ : (crossPoint heightZero (p 0) (E e).1 (E e).2 = p ∧
        crossPoint heightZero (p 0) (E (cycSucc n e)).1 (E (cycSucc n e)).2 =
          crossPoint heightZero (p 0) (E k).1 (E k).2) ∨
      (crossPoint heightZero (p 0) (E e).1 (E e).2 = crossPoint heightZero (p 0) (E k).1 (E k).2 ∧
        crossPoint heightZero (p 0) (E (cycSucc n e)).1 (E (cycSucc n e)).2 = p))
    (hσ' : (crossPoint heightZero (p 0) (E e').1 (E e').2 = p ∧
        crossPoint heightZero (p 0) (E (cycSucc n e')).1 (E (cycSucc n e')).2 =
          crossPoint heightZero (p 0) (E k').1 (E k').2) ∨
      (crossPoint heightZero (p 0) (E e').1 (E e').2 =
          crossPoint heightZero (p 0) (E k').1 (E k').2 ∧
        crossPoint heightZero (p 0) (E (cycSucc n e')).1 (E (cycSucc n e')).2 = p)) :
    Disjoint (segment ℝ p (crossPoint heightZero (p 0) (E k).1 (E k).2) \ {p})
      (segment ℝ p (crossPoint heightZero (p 0) (E k').1 (E k').2) \ {p}) := by
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp
  rw [Set.disjoint_left]
  rintro x ⟨hx, hxp⟩ ⟨hx', -⟩
  have hxp' : x ≠ p := hxp
  have key : ∀ {e k : ℕ}, (cp e = p ∧ cp (cycSucc n e) = cp k) ∨
      (cp e = cp k ∧ cp (cycSucc n e) = p) → x ∈ segment ℝ p (cp k) →
      x ∈ segment ℝ (cp e) (cp (cycSucc n e)) := by
    rintro e k (⟨h1, h2⟩ | ⟨h1, h2⟩) hx
    · rw [h1, h2]; exact hx
    · rw [h1, h2, segment_symm]; exact hx
  have hend : ∀ {e k : ℕ}, (cp e = p ∧ cp (cycSucc n e) = cp k) ∨
      (cp e = cp k ∧ cp (cycSucc n e) = p) → (x = cp e ∨ x = cp (cycSucc n e)) → x = cp k := by
    rintro e k (⟨h1, h2⟩ | ⟨h1, h2⟩) (hx | hx)
    · exact absurd (hx.trans h1) hxp'
    · exact hx.trans h2
    · exact hx.trans h1
    · exact absurd (hx.trans h2) hxp'
  obtain ⟨h1, h2⟩ := h.mem_segment_inter hv hap he he' hee' (key hσ hx) (key hσ' hx')
  exact hkk' (h.crossPoint_bottom_inj hv hap hk hk' hPk ((hend hσ h1).symm.trans (hend hσ' h2)))

/-- **Two loops do not run along one cap.** Their first and last segments are four segments of
the bottom polygon from `p`, meeting only in `p` (`IsRimStack.disjoint_arcs`), on the rim of the
cap (`IsRimStack.mem_chartRim`); three of them already contradict `false_of_three_arcs_chartRim`. -/
theorem IsRimStack.false_of_loops_cap (h : IsRimStack K p b S 𝓔 n E β)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) (hpK : p ∈ K.vertices)
    (hSl : IsLocallyPlanar S)
    {i₀ j₀ i₁ j₁ : ℕ} (hij₀ : i₀ ≤ j₀) (hjn₀ : j₀ + 1 < n)
    (hoff₀ : ∀ i, i₀ ≤ i → i ≤ j₀ → (E i).1 ≠ p) (hend₀ : (E (j₀ + 1)).1 = p)
    (hstart₀ : (E (cycPred n i₀)).1 = p) (hij₁ : i₁ ≤ j₁) (hjn₁ : j₁ + 1 < n)
    (hoff₁ : ∀ i, i₁ ≤ i → i ≤ j₁ → (E i).1 ≠ p)
    (hend₁ : (E (j₁ + 1)).1 = p) (hstart₁ : (E (cycPred n i₁)).1 = p) (hne : i₀ ≠ i₁)
    {E₀ : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E₀ (closedDisk 2)) (hE₀S : E₀ ⊆ S)
    (hE₀l : E₀ ⊆ {x | x 0 = p 0})
    (h₀ : FCT.Geometry.prism {p 0}
      (polygonSet (stackLoop (crossStackBase E) (crossStackDir E) (p 0) (Fin.tail p) i₀ j₀)) ⊆ E₀)
    (h₁ : FCT.Geometry.prism {p 0}
      (polygonSet (stackLoop (crossStackBase E) (crossStackDir E) (p 0) (Fin.tail p) i₁ j₁)) ⊆
        E₀) : False := by
  classical
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp
  set sv := stackVertex (crossStackBase E) (crossStackDir E) (p 0) with hsv
  have hlt₀ : i₀ < j₀ := h.lt_of_loop hij₀ hjn₀ hoff₀ hend₀ hstart₀
  have hcpsv : ∀ k < n, cp k = levelAffine (p 0) (sv k) := fun k hk =>
    h.crossPoint_bottom_eq_levelAffine hk
  have hp₀ : cp (cycPred n i₀) = p := crossPoint_bottom_of_fst_eq hstart₀
  have hp₁ : cp (cycPred n i₁) = p := crossPoint_bottom_of_fst_eq hstart₁
  have hpj : cp (j₀ + 1) = p := crossPoint_bottom_of_fst_eq hend₀
  have hs₀ : cycSucc n (cycPred n i₀) = i₀ := cycSucc_cycPred (by omega)
  have hs₁ : cycSucc n (cycPred n i₁) = i₁ := cycSucc_cycPred (by omega)
  have hsj : cycSucc n j₀ = j₀ + 1 := by simp [cycSucc, hjn₀]
  have hseg : ∀ y, segment ℝ p (levelAffine (p 0) y) =
      levelAffine (p 0) '' segment ℝ (Fin.tail p) y := fun y => by
    rw [image_segment, levelAffine_tail]
  -- the three segments lie on the cap
  have hfirst : ∀ {i j : ℕ}, i ≤ j → j + 1 < n → (E (j + 1)).1 = p →
      FCT.Geometry.prism {p 0} (polygonSet (stackLoop (crossStackBase E) (crossStackDir E) (p 0)
        (Fin.tail p) i j)) ⊆ E₀ → segment ℝ p (cp i) ⊆ E₀ := by
    intro i j hij hjn hend hsub
    rw [hcpsv i (by omega), hseg]
    rintro _ ⟨y, hy, rfl⟩
    refine hsub ?_
    rw [prism_singleton_eq_image]
    exact ⟨y, segment_first_subset_stackLoop hij (stackVertex_crossStack_eq_tail_p hend) hy, rfl⟩
  have hlast : segment ℝ p (cp j₀) ⊆ E₀ := by
    rw [hcpsv j₀ (by omega), hseg]
    rintro _ ⟨y, hy, rfl⟩
    refine h₀ ?_
    rw [prism_singleton_eq_image]
    exact ⟨y, segment_last_subset_stackLoop hij₀ (stackVertex_crossStack_eq_tail_p hend₀)
      (by rw [segment_symm]; exact hy), rfl⟩
  -- and on the bottom polygon
  have hbot₀ : segment ℝ p (cp i₀) ⊆ stackLevel n (crossStackBase E) (crossStackDir E) (p 0) := by
    have := h.segment_subset_stackLevel (cycPred_lt (n := n) (i := i₀) (by omega))
    change segment ℝ (cp (cycPred n i₀)) (cp (cycSucc n (cycPred n i₀))) ⊆ _ at this
    rwa [hs₀, hp₀] at this
  have hbot₁ : segment ℝ p (cp i₁) ⊆ stackLevel n (crossStackBase E) (crossStackDir E) (p 0) := by
    have := h.segment_subset_stackLevel (cycPred_lt (n := n) (i := i₁) (by omega))
    change segment ℝ (cp (cycPred n i₁)) (cp (cycSucc n (cycPred n i₁))) ⊆ _ at this
    rwa [hs₁, hp₁] at this
  have hbotj : segment ℝ p (cp j₀) ⊆ stackLevel n (crossStackBase E) (crossStackDir E) (p 0) := by
    have := h.segment_subset_stackLevel (i := j₀) (by omega)
    change segment ℝ (cp j₀) (cp (cycSucc n j₀)) ⊆ _ at this
    rwa [hsj, hpj, segment_symm] at this
  have hrim : ∀ {T : Set (Fin 3 → ℝ)}, T ⊆ E₀ →
      T ⊆ stackLevel n (crossStackBase E) (crossStackDir E) (p 0) → T ⊆ chartRim Ψ :=
    fun hT hT' x hx => h.mem_chartRim hSl Ψ hE₀S hE₀l (hT' hx) (hT hx)
  let c : Fin 3 → Fin 3 → ℝ := ![cp i₀, cp j₀, cp i₁]
  have hc : ∀ k, p ≠ c k := by
    intro k; fin_cases k
    · exact (h.crossPoint_bottom_ne hpK (by omega) (hoff₀ i₀ le_rfl hij₀)).symm
    · exact (h.crossPoint_bottom_ne hpK (by omega) (hoff₀ j₀ hij₀ le_rfl)).symm
    · exact (h.crossPoint_bottom_ne hpK (by omega) (hoff₁ i₁ le_rfl hij₁)).symm
  have hsub : ∀ k, segment ℝ p (c k) ⊆ chartRim Ψ := by
    intro k; fin_cases k
    · exact hrim (hfirst hij₀ hjn₀ hend₀ h₀) hbot₀
    · exact hrim hlast hbotj
    · exact hrim (hfirst hij₁ hjn₁ hend₁ h₁) hbot₁
  have hp : p ∈ chartRim Ψ := hsub 0 (left_mem_segment ℝ _ _)
  -- the three segments meet only in `p`
  have hpred_ne : ∀ {i i' : ℕ}, i < n → i' < n → i ≠ i' → cycPred n i ≠ cycPred n i' :=
    fun hi hi' hii' e => hii' (by rw [← cycSucc_cycPred hi, ← cycSucc_cycPred hi', e])
  have hj₀i₁ : j₀ ≠ i₁ := by
    rintro rfl
    have : cycPred n j₀ = j₀ - 1 := by simp [cycPred, show j₀ ≠ 0 by omega]
    rw [this] at hstart₁
    exact hoff₀ (j₀ - 1) (by omega) (by omega) hstart₁
  have hd01 := h.disjoint_arcs hv hap (cycPred_lt (n := n) (i := i₀) (by omega)) (e' := j₀)
    (by omega) (fun e => hoff₀ j₀ hij₀ le_rfl (e ▸ hstart₀)) (k := i₀) (k' := j₀) (by omega)
    (by omega) hlt₀.ne (hoff₀ i₀ le_rfl hij₀) (Or.inl ⟨hp₀, by rw [hs₀]⟩)
    (Or.inr ⟨rfl, by rw [hsj]; exact hpj⟩)
  have hd02 := h.disjoint_arcs hv hap (cycPred_lt (n := n) (i := i₀) (by omega))
    (cycPred_lt (n := n) (i := i₁) (by omega)) (hpred_ne (by omega) (by omega) hne) (k := i₀)
    (k' := i₁) (by omega) (by omega) hne (hoff₀ i₀ le_rfl hij₀) (Or.inl ⟨hp₀, by rw [hs₀]⟩)
    (Or.inl ⟨hp₁, by rw [hs₁]⟩)
  have hd12 := h.disjoint_arcs hv hap (e := j₀) (by omega)
    (cycPred_lt (n := n) (i := i₁) (by omega)) (fun e => hoff₀ j₀ hij₀ le_rfl (e ▸ hstart₁))
    (k := j₀) (k' := i₁) (by omega) (by omega) hj₀i₁ (hoff₀ j₀ hij₀ le_rfl)
    (Or.inr ⟨rfl, by rw [hsj]; exact hpj⟩) (Or.inl ⟨hp₁, by rw [hs₁]⟩)
  refine false_of_three_arcs_chartRim Ψ hp (A := fun k => segment ℝ p (c k) \ {p})
    (fun k => sdiff_subset.trans (hsub k)) (fun k hk => hk.2 rfl)
    (fun k => (isArcUnion_segment_sdiff (hc k)).2) ?_ (fun k => (isArcUnion_segment_sdiff (hc k)).1)
  intro k l hkl
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hkl
    | exact hd01
    | exact hd01.symm
    | exact hd02
    | exact hd02.symm
    | exact hd12
    | exact hd12.symm

end LoopCaps

/-! ### The reduction -/

section Reduction

/-- **The touching rim case from the thin filling of a pinched stack.** Rotate the rim stack so
that its last edge starts at `p`. The edges off `p` form separated intervals (`exists_runs`), each
with a simple merged loop (`IsRimStack.isSimplePolygon_loop`) running along its own cap
(`IsRimStack.exists_cap_loop`, `IsRimStack.false_of_loops_cap`), so the fillings of the loops lie in
their caps (`prism_subset_of_subset_disk`) and meet only in `p`. The pinched thin filling
(`StackPinchThinFilling`) and the stack lemma above it give a ball whose frontier is a PL sphere
inside `S`, hence equal to `S` (`IsLocallyPlanar.eq_of_subset`). -/
theorem rimTouchFillingZero_of_stackPinchThinFilling (hT : StackPinchThinFilling) :
    RimTouchFillingZero := by
  classical
  intro K p a b c d H S 𝓔 n E β E₁ E₂ hKf hK hpK hv hap hpb hheights hcp hpd hoffH hS hSab h𝓔
    hcov hpet hN hR hII hE₁ hE₂ hE₁₂ hE₁l hE₂l hE₁₂p hrim₁ hrim₂
  obtain ⟨φ⟩ := id hS
  obtain ⟨ψ⟩ := id hK
  have hKS : IsLocallyPlanar K.space := isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  have hSp := φ.isPreconnected_of_diskBoundary_three
  have hp𝓔 : p ∈ ⋃₀ 𝓔 := mem_sUnion.2 ⟨E₁, hE₁, (hE₁₂p.symm.subset rfl).1⟩
  -- rotate so that the last edge starts at `p`
  have hE := hR.cycle β ⟨hR.lt_top, hR.top_lt.le⟩
  have hn3 := hE.three_le
  obtain ⟨e, he, hPe, -⟩ := exists_cycSucc_of_exists (P := fun j => (E j).1 = p) hR.rim hII
  set r := cycSucc n e with hr
  have hrn : r < n := cycSucc_lt (by omega)
  have hlast : (n - 1 + r) % n = e := by
    rw [hr, cycSucc_eq_mod he, Nat.add_mod_mod, show n - 1 + (e + 1) = e + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt he]
  have h' := hR.rotate r ⟨n - 1, by omega, by rw [hlast]; exact hPe⟩
  set E' : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun i => E ((i + r) % n) with hE'
  have hPlast : (E' (n - 1)).1 = p := by simp only [hE', hlast]; exact hPe
  set P := crossStackBase E'
  set w := crossStackDir E'
  have hEβ := h'.cycle β ⟨h'.lt_top, h'.top_lt.le⟩
  have hn := hEβ.ne_zero
  have hpl : IsStackPlanar n P w := hEβ.isStackPlanar h'.top_lt.le
  have hsimple : ∀ t ∈ Ioc (p 0) β, IsSimplePolygon (stackPolygon n P w t) := by
    intro t ht
    have hEt := h'.cycle t ⟨ht.1, ht.2.trans h'.top_lt.le⟩
    refine hEt.isSimplePolygon_stack (fun v hvK hvI => ?_) ⟨le_rfl, ht.2.trans h'.top_lt.le⟩
    by_cases hvp : v = p
    · rw [hvp] at hvI; linarith [hvI.1, ht.1]
    · exact hv v hvK hvp ⟨by linarith [hvI.1, ht.1], hvI.2⟩
  have hbot := h'.stackLevel_subset_sUnion_of_petal hKS hpK hv hap hcp hpd hoffH hSl hSc h𝓔 hcov
    hpet hp𝓔
  -- the runs off `p`
  obtain ⟨k, lo, hi, hrun1, hrun2, hrun3⟩ := exists_runs (fun i => (E' i).1 ≠ p) n
  have hhi : ∀ m < k, lo m ≤ hi m ∧ hi m + 1 < n := fun m hm => by
    refine ⟨(hrun1 m hm).1, ?_⟩
    have h1 := (hrun1 m hm).2
    by_contra hc
    have hhm : hi m = n - 1 := by omega
    exact (hrun3 (n - 1) (by omega)).2 ⟨m, hm, by have := (hrun1 m hm).1; omega, hhm.ge⟩ hPlast
  have hoff : ∀ m < k, ∀ i, lo m ≤ i → i ≤ hi m → (E' i).1 ≠ p := fun m hm i h1 h2 =>
    (hrun3 i (by have := hhi m hm; omega)).2 ⟨m, hm, h1, h2⟩
  have hend : ∀ m < k, (E' (hi m + 1)).1 = p := by
    intro m hm
    by_contra hc
    obtain ⟨m', hm', h1, h2⟩ := (hrun3 _ (hhi m hm).2).1 hc
    rcases lt_trichotomy m m' with hlt | rfl | hlt
    · have := hrun2 m hm m' hm' hlt; omega
    · omega
    · have := hrun2 m' hm' m hm hlt; have := hhi m hm; omega
  have hstart : ∀ m < k, (E' (cycPred n (lo m))).1 = p := by
    intro m hm
    by_cases h0 : lo m = 0
    · simp only [cycPred, h0, ite_true]; exact hPlast
    · simp only [cycPred, h0, ite_false]
      by_contra hc
      obtain ⟨m', hm', h1, h2⟩ := (hrun3 _ (by have := hhi m hm; omega)).1 hc
      rcases lt_trichotomy m m' with hlt | rfl | hlt
      · have := hrun2 m hm m' hm' hlt; have := hhi m hm; omega
      · omega
      · have := hrun2 m' hm' m hm hlt; omega
  have hloop : ∀ m < k, IsSimplePolygon (stackLoop P w (p 0) (Fin.tail p) (lo m) (hi m)) :=
    fun m hm => h'.isSimplePolygon_loop hv hap hpK (hhi m hm).1 (hhi m hm).2 (hoff m hm)
      (hend m hm) (hstart m hm)
  -- each loop runs along its own cap
  have hcapex : ∀ m, ∃ C : Set (Fin 3 → ℝ), m < k → C ∈ 𝓔 ∧ C ⊆ {x | x 0 = p 0} ∧
      FCT.Geometry.prism {p 0} (polygonSet (stackLoop P w (p 0) (Fin.tail p) (lo m) (hi m))) ⊆ C :=
    fun m => by
      by_cases hm : m < k
      · obtain ⟨C, hC, hCl, hCs⟩ := h'.exists_cap_loop hv hap hpK h𝓔 hbot (hhi m hm).1 (hhi m hm).2
          (hoff m hm) (hend m hm) (hstart m hm)
        exact ⟨C, fun _ => ⟨hC, hCl, hCs⟩⟩
      · exact ⟨∅, fun h => absurd h hm⟩
  choose C hC using hcapex
  have hCne : ∀ m < k, ∀ m' < k, m ≠ m' → C m ≠ C m' := by
    intro m hm m' hm' hmm' heq
    obtain ⟨hCm, hCml, hCms⟩ := hC m hm
    obtain ⟨-, -, hCms'⟩ := hC m' hm'
    obtain ⟨Ψ⟩ := h𝓔.disk _ hCm
    have hlo : lo m ≠ lo m' := by
      rcases lt_or_gt_of_ne hmm' with hlt | hlt
      · have := hrun2 m hm m' hm' hlt; have := hhi m hm; omega
      · have := hrun2 m' hm' m hm hlt; have := hhi m' hm'; omega
    exact h'.false_of_loops_cap hv hap hpK hSl (hhi m hm).1 (hhi m hm).2 (hoff m hm) (hend m hm)
      (hstart m hm) (hhi m' hm').1 (hhi m' hm').2 (hoff m' hm') (hend m' hm') (hstart m' hm') hlo
      Ψ (h𝓔.subset _ hCm) hCml hCms (heq ▸ hCms')
  -- the pinched thin filling
  have hq : stackVertex P w (p 0) (n - 1) = Fin.tail p := stackVertex_crossStack_eq_tail_p hPlast
  have hiff : ∀ i < n, (stackVertex P w (p 0) i ≠ Fin.tail p ↔
      ∃ m < k, lo m ≤ i ∧ i ≤ hi m) := by
    intro i hi'
    rw [← hrun3 i hi']
    constructor
    · intro hne hP
      exact hne (stackVertex_crossStack_eq_tail_p hP)
    · intro hP he'
      have := h'.crossPoint_bottom_eq_levelAffine hi'
      rw [he', levelAffine_tail] at this
      exact h'.crossPoint_bottom_ne hpK hi' hP this
  obtain ⟨s, hs, hfill⟩ := hT n P w (p 0) β (Fin.tail p) k lo hi (by omega) h'.lt_top hpl hsimple
    hq hhi (fun m hm m' hm' hlt => hrun2 m hm m' hm' hlt) hiff hloop
  have hDex : ∀ m, ∃ D : Set (Fin 2 → ℝ), m < k →
      IsPLBallFilling 2 (polygonSet (stackLoop P w (p 0) (Fin.tail p) (lo m) (hi m))) D :=
    fun m => by
      by_cases hm : m < k
      · obtain ⟨D, hD⟩ := (hloop m hm).exists_isPLBallFilling
        exact ⟨D, fun _ => hD⟩
      · exact ⟨∅, fun h => absurd h hm⟩
  choose D hD using hDex
  have hDC : ∀ m < k, FCT.Geometry.prism {p 0} (D m) ⊆ C m := fun m hm => by
    obtain ⟨hCm, hCml, hCms⟩ := hC m hm
    obtain ⟨Ψ⟩ := h𝓔.disk _ hCm
    exact prism_subset_of_subset_disk Ψ (fun x hx => hCml hx) (hD m hm) hCms
  have hDD : ∀ m < k, ∀ m' < k, m ≠ m' → D m ∩ D m' ⊆ {Fin.tail p} := by
    rintro m hm m' hm' hmm' y ⟨hy, hy'⟩
    have h1 : levelAffine (p 0) y ∈ C m := hDC m hm (by
      rw [prism_singleton_eq_image]; exact mem_image_of_mem _ hy)
    have h2 : levelAffine (p 0) y ∈ C m' := hDC m' hm' (by
      rw [prism_singleton_eq_image]; exact mem_image_of_mem _ hy')
    have := h𝓔.inter_subset (hC m hm).1 (hC m' hm').1 (hCne m hm m' hm' hmm') ⟨h1, h2⟩
    rw [mem_singleton_iff] at this ⊢
    rw [← this, levelAffine_apply, Fin.tail_cons]
  obtain ⟨Db, hDb⟩ := (hsimple β ⟨h'.lt_top, le_rfl⟩).exists_isPLBallFilling
  obtain ⟨B, hB⟩ : ∃ B, IsPLBallFilling 3 (stackSphere n P w (p 0) β (⋃ m < k, D m) Db) B := by
    rcases eq_or_lt_of_le hs.2 with hsb | hsb
    · subst hsb
      exact hfill D Db hD hDD hDb
    obtain ⟨Ds, hDs⟩ := (hsimple s hs).exists_isPLBallFilling
    obtain ⟨B₁, hB₁⟩ := hfill D Ds hD hDD hDs
    obtain ⟨B₂, hB₂⟩ := exists_stack_filling hsb
      (fun t ht => hsimple t ⟨hs.1.trans_le ht.1, ht.2⟩) hpl hDs hDb
    exact ⟨_, IsPLBallFilling.stack_union hs.1 hsb hDs hB₁ hB₂⟩
  -- the capped stack lies in `S`
  have hbotS : FCT.Geometry.prism {p 0} (⋃ m < k, D m) ⊆ S := by
    rintro x ⟨hx0, hx⟩
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hx
    exact h𝓔.subset _ (hC m hm).1 (hDC m hm ⟨hx0, hxm⟩)
  obtain ⟨Et, hEt, hPEt⟩ := h𝓔.exists_subset_of_notMem
    (isPreconnected_stackLevel (n := n) (p := P) (w := w) β) (stackLevel_nonempty hn β)
    (notMem_stackLevel_of_ne h'.lt_top.ne) h'.top
  have hEt0 : ∀ y ∈ Et, y 0 = β := by
    obtain ⟨r', -, hEr⟩ := h𝓔.level Et hEt
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := P) (w := w) β
    intro y hy
    have h1 : z 0 = r' := hEr (hPEt hz)
    have h2 : y 0 = r' := hEr hy
    rw [h2, ← h1, apply_zero_of_mem_stackLevel hz]
  obtain ⟨Ψt⟩ := h𝓔.disk Et hEt
  have htop : FCT.Geometry.prism {β} Db ⊆ Et := prism_subset_of_subset_disk Ψt hEt0 hDb hPEt
  have hYS : stackSphere n P w (p 0) β (⋃ m < k, D m) Db ⊆ S :=
    union_subset (union_subset hbotS h'.side) (htop.trans (h𝓔.subset Et hEt))
  obtain ⟨ψ'⟩ := hB.nonempty_plHomeo_diskBoundary
  obtain ⟨y, hy⟩ := stackLevel_nonempty hn (p := P) (w := w) β
  have hYeq := (isLocallyPlanar_of_homeomorph_diskBoundary ψ'.homeo).eq_of_subset hSl hYS
    (hB.frontier_eq ▸ isClosed_frontier) hSp
    ⟨y, Or.inl (Or.inr (stackLevel_subset_stackSide ⟨h'.lt_top.le, le_rfl⟩ hy))⟩
  exact ⟨B, hYeq ▸ hB⟩

/-- **Alexander's theorem from the pinched thin filling and the blocked pieces**: the touching rim
case follows from `StackPinchThinFilling` (`rimTouchFillingZero_of_stackPinchThinFilling`), so of
the saddle reduction only the blocked relaxed thin pieces remain, at every saddle vertex for some
radius. -/
theorem ballFilling_three_of_stackPinch_blocked (hT : StackPinchThinFilling)
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) → ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_rimTouch_blocked (rimTouchFillingZero_of_stackPinchThinFilling hT) h

/-- **Alexander's theorem from the pinched thin filling, the flat moves and the nested petals**:
the nested-petal reduction (`AlexanderSaddleNestReduction`) with its rim parts supplied by
`rimDiskFillingZero` and `rimTouchFillingZero_of_stackPinchThinFilling`. -/
theorem ballFilling_three_of_stackPinch_flatMove_nested (hT : StackPinchThinFilling)
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, FlatCapMoveAt K₀ ℓ p δ ∧ PetalNestedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_saddleNestReduction
    ⟨rimDiskFillingZero, rimTouchFillingZero_of_stackPinchThinFilling hT, h⟩

end Reduction

end FCT.Geometry
