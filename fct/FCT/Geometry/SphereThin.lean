module

public import FCT.Geometry.SphereLink

/-!
# PL spheres are thin

Let `M` be a set of elements of a finite poset `P`.  If the realization `spanned M` of the full
subcomplex of the order complex on `M` is a standard PL sphere, with the chart onto the boundary
of the `r`-cube, then the chains in `M` form a **pseudomanifold of rank `r`**
(`ChainPseudomanifold`): every chain has at most `r` elements, every shorter chain extends, and a
chain with `r - 1` elements (a ridge) extends by exactly two elements.  So the order complex of `M`
is pure of dimension `r - 1` and every ridge lies in exactly two facets
(`chainPseudomanifold_of_standardSpherePair`).

The proof is by induction on `r` through vertex links.  The sphere is recorded as the standard
`(r, r)` pair with everything marked (`standardSpherePair_self`), so that every vertex is marked
and the links of marked vertices (`standardSpherePair_link_of_standardSpherePair`) are standard
`(r - 1, r - 1)` pairs of the same kind.  The chains through `z` in `M` are the chains of the link
`M ∩ (Iio z ∪ Ioi z)` with `z` added.  The two base cases are the empty sphere (`M = ∅`) and the
`0`-sphere, where `M` is an antichain whose realization is its two vertices.

For a PL cellular poset, applied to `M = Ioi x`, this is the converse of Björner's recognition of
regular CW posets in the thin and shellable case: the strict upper closure of every cell is thin
(`IsPLCellular.chainPseudomanifold`, and the diamonds `ChainPseudomanifold.ncard_Ioo`).
Links of elements are again pseudomanifolds (`ChainPseudomanifold.link`), and no element lies in
every facet (`ChainPseudomanifold.exists_facet_notMem`).

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.SphereLink`).
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

/-- The chains in `M` form a **pseudomanifold of rank `r`**: the order complex of `M` is pure of
dimension `r - 1` (chains have at most `r` elements, and shorter chains extend), and each ridge
(a chain with `r - 1` elements) lies in exactly two facets. -/
structure ChainPseudomanifold (M : Set P) (r : ℕ) : Prop where
  ncard_le : ∀ C ⊆ M, IsChain (· ≤ ·) C → C.ncard ≤ r
  exists_insert : ∀ C ⊆ M, IsChain (· ≤ ·) C → C.ncard < r →
    ∃ w ∈ M, w ∉ C ∧ IsChain (· ≤ ·) (insert w C)
  ncard_ridge : ∀ C ⊆ M, IsChain (· ≤ ·) C → C.ncard + 1 = r →
    {w | w ∈ M ∧ w ∉ C ∧ IsChain (· ≤ ·) (insert w C)}.ncard = 2

/-! ### Chains through a vertex -/

section Link

variable {M C : Set P} {z w : P}

lemma isChain_sdiff_subset_link (hC : IsChain (· ≤ ·) C) (hCM : C ⊆ M) (hz : z ∈ C) :
    C \ {z} ⊆ M ∩ (Iio z ∪ Ioi z) := by
  intro y ⟨hyC, hyz⟩
  refine ⟨hCM hyC, ?_⟩
  rcases hC.total hyC hz with h | h
  · exact Or.inl (lt_of_le_of_ne h hyz)
  · exact Or.inr (lt_of_le_of_ne h (Ne.symm hyz))

lemma isChain_insert_of_link {D : Set P} (hD : IsChain (· ≤ ·) D)
    (hDz : D ⊆ Iio z ∪ Ioi z) : IsChain (· ≤ ·) (insert z D) :=
  hD.insert fun y hy _ => by
    rcases hDz hy with h | h
    · exact Or.inr h.le
    · exact Or.inl h.le

/-- Extensions of a chain through `z` are the extensions in the link of `z`. -/
lemma setOf_insert_link (hC : IsChain (· ≤ ·) C) (hCM : C ⊆ M) (hz : z ∈ C) :
    {w | w ∈ M ∧ w ∉ C ∧ IsChain (· ≤ ·) (insert w C)} =
      {w | w ∈ M ∩ (Iio z ∪ Ioi z) ∧ w ∉ C \ {z} ∧ IsChain (· ≤ ·) (insert w (C \ {z}))} := by
  ext w
  simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff, not_and, not_not]
  constructor
  · rintro ⟨hwM, hwC, hch⟩
    have hwz : w ≠ z := fun h => hwC (h ▸ hz)
    refine ⟨isChain_sdiff_subset_link hch (insert_subset hwM hCM) (mem_insert_of_mem _ hz)
      ⟨mem_insert _ _, hwz⟩, fun h => absurd h hwC, hch.mono ?_⟩
    exact insert_subset_insert sdiff_subset
  · rintro ⟨⟨hwM, hwl⟩, hwC, hch⟩
    have hwz : w ≠ z := by
      rintro rfl
      rcases hwl with h | h <;> exact lt_irrefl _ h
    refine ⟨hwM, fun h => hwz (hwC h), ?_⟩
    have hsub : insert w (C \ {z}) ⊆ Iio z ∪ Ioi z := by
      refine insert_subset hwl fun y hy => ?_
      exact (isChain_sdiff_subset_link hC hCM hz hy).2
    have := isChain_insert_of_link hch hsub
    rw [insert_comm, insert_sdiff_singleton] at this
    exact this.mono (insert_subset_insert (subset_insert _ _))

end Link

/-! ### Spheres -/

section Sphere

/-- A sphere is the standard pair with everything marked. -/
lemma standardSpherePair_self {X : Set (OrdReal P)} {r : ℕ} (h : StandardSpherePair X ∅ r 0) :
    StandardSpherePair X X r r := by
  obtain ⟨φ, hφ, -⟩ := h
  exact ⟨φ, hφ, fun x => iff_of_true x.2 fun i hi => absurd i.2 (not_lt.2 hi)⟩

lemma nonempty_of_standardSpherePair {M : Set P} {r : ℕ} {A : Set (OrdReal P)}
    (h : StandardSpherePair (spanned M) A (r + 1) (r + 1)) : M.Nonempty := by
  obtain ⟨φ, -, -⟩ := h
  have h1 : (fun _ => (1 : ℝ)) ∈ diskBoundary (r + 1) := by
    change _ ∈ Metric.sphere _ _
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp)
      (by simp)
  obtain ⟨x, hx⟩ := φ.symm ⟨_, h1⟩
  exact ⟨_, hx (OrdReal.leastVertex_mem x)⟩

lemma eq_empty_of_standardSpherePair {M : Set P} {A : Set (OrdReal P)} {s : ℕ}
    (h : StandardSpherePair (spanned M) A 0 s) : M = ∅ := by
  obtain ⟨φ, -, -⟩ := h
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have := (φ ⟨_, vertex_mem_spanned hz⟩).2
  change _ ∈ Metric.sphere _ _ at this
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim (φ _ : Fin 0 → ℝ) 0, norm_zero] at this
  exact zero_ne_one this

variable [Fintype P] [DecidableEq P]

local notation "vtx" => AbstractSimplicialComplex.vertex (orderComplex P)

omit [Fintype P] in
lemma spanned_eq_image_vertex_of_isAntichain {M : Set P} (hM : IsAntichain (· ≤ ·) M) :
    spanned M = vtx '' M := by
  ext x
  constructor
  · intro hx
    have hl := OrdReal.leastVertex_mem x
    refine ⟨OrdReal.leastVertex x, hx hl, ?_⟩
    refine (AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x ?_).symm
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hl, fun q hq => ?_⟩
    by_contra hne
    exact hM (hx hl) (hx hq) (Ne.symm hne) (OrdReal.leastVertex_le x hq)
  · rintro ⟨p, hp, rfl⟩
    exact vertex_mem_spanned hp

lemma diskBoundary_one : diskBoundary 1 = {fun _ => 1, fun _ => -1} := by
  ext x
  have hx : ‖x‖ = |x 0| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)
      (norm_le_pi_norm x 0)
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  change x ∈ Metric.sphere _ _ ↔ _
  rw [mem_sphere_zero_iff_norm, hx, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    rcases (abs_eq zero_le_one).1 h with h | h
    · exact Or.inl (funext fun i => Subsingleton.elim i 0 ▸ h)
    · exact Or.inr (funext fun i => Subsingleton.elim i 0 ▸ h)
  · rintro (rfl | rfl) <;> simp

lemma ncard_diskBoundary_one : (diskBoundary 1).ncard = 2 := by
  rw [diskBoundary_one, ncard_pair]
  intro h
  have := congrFun h 0
  norm_num at this

/-- **PL spheres are thin**: if `spanned M` is the standard `(r, r)` pair with everything marked,
the chains of `M` form a pseudomanifold of rank `r`. -/
theorem chainPseudomanifold_of_standardSpherePair_self :
    ∀ {r : ℕ} {M : Set P}, StandardSpherePair (spanned M) (spanned M) r r →
      ChainPseudomanifold M r
  | 0, M, h => by
    obtain rfl := eq_empty_of_standardSpherePair h
    refine ⟨fun C hC _ => ?_, fun C _ _ h => absurd h (Nat.not_lt_zero _),
      fun C _ _ h => absurd h (Nat.succ_ne_zero _)⟩
    rw [subset_empty_iff.1 hC, ncard_empty]
  | r + 1, M, h => by
    -- the links are pseudomanifolds of rank `r`
    have hlk : ∀ z ∈ M, ChainPseudomanifold (M ∩ (Iio z ∪ Ioi z)) r := fun z hz => by
      refine chainPseudomanifold_of_standardSpherePair_self ?_
      have hA : ∀ y (hy : y ∈ spanned (Iio z ∪ Ioi z)), y ∈ spanned M →
          ∀ t (ht : t ∈ Icc (0 : ℝ) 1), 0 < t → t < 1 →
            (conePt hy t ht ∈ spanned M ↔ y ∈ spanned (M ∩ (Iio z ∪ Ioi z))) :=
        fun y hy hyM t ht _ _ =>
          iff_of_true (conePt_mem_spanned hy ht hz hyM) fun _ hp => ⟨hyM hp, hy hp⟩
      exact (standardSpherePair_link_of_standardSpherePair hz h
        (vertex_mem_spanned hz) hA).2
    have hle : ∀ C ⊆ M, IsChain (· ≤ ·) C → C.ncard ≤ r + 1 := by
      intro C hCM hC
      rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · have := (hlk z (hCM hz)).ncard_le _ (isChain_sdiff_subset_link hC hCM hz)
          (hC.mono sdiff_subset)
        rw [ncard_sdiff_singleton_of_mem hz] at this
        omega
    refine ⟨hle, fun C hCM hC hlt => ?_, fun C hCM hC hr => ?_⟩
    · rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · obtain ⟨w, hw⟩ := nonempty_of_standardSpherePair h
        exact ⟨w, hw, notMem_empty w, by simp⟩
      · have hC' := ncard_sdiff_singleton_of_mem hz
        have hpos : 0 < C.ncard := (ncard_pos (toFinite C)).2 ⟨z, hz⟩
        obtain ⟨w, ⟨hwM, hwl⟩, hwC, hch⟩ := (hlk z (hCM hz)).exists_insert _
          (isChain_sdiff_subset_link hC hCM hz) (hC.mono sdiff_subset) (by omega)
        have hw := (setOf_insert_link hC hCM hz).symm ▸
          (show w ∈ {w | w ∈ M ∩ (Iio z ∪ Ioi z) ∧ w ∉ C \ {z} ∧
            IsChain (· ≤ ·) (insert w (C \ {z}))} from ⟨⟨hwM, hwl⟩, hwC, hch⟩)
        exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
    · rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · -- the `0`-sphere: `M` is an antichain with two vertices
        have hr0 : r = 0 := by simpa using hr.symm
        subst hr0
        have hM : IsAntichain (· ≤ ·) M := by
          intro a ha b hb hab hle'
          have := hle {a, b} (insert_subset ha (singleton_subset_iff.2 hb))
            (IsChain.pair hle')
          rw [ncard_pair hab] at this
          omega
        have hcard : (spanned M).ncard = M.ncard := by
          rw [spanned_eq_image_vertex_of_isAntichain hM,
            ncard_image_of_injective _ (AbstractSimplicialComplex.vertex_injective _)]
        obtain ⟨φ, -, -⟩ := h
        have h2 : (spanned M).ncard = 2 := by
          rw [← ncard_diskBoundary_one, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          exact Nat.card_congr φ.toEquiv
        simp only [notMem_empty, not_false_eq_true, insert_empty_eq, IsChain.singleton,
          and_true, ofPred_mem_eq]
        omega
      · rw [setOf_insert_link hC hCM hz]
        refine (hlk z (hCM hz)).ncard_ridge _ (isChain_sdiff_subset_link hC hCM hz)
          (hC.mono sdiff_subset) ?_
        have hpos : 0 < C.ncard := (ncard_pos (toFinite C)).2 ⟨z, hz⟩
        rw [ncard_sdiff_singleton_of_mem hz]
        omega

/-- **PL spheres are thin**: if the realization of the full subcomplex on `M` is a standard PL
sphere, the boundary of the `r`-cube, then the order complex of `M` is pure of dimension `r - 1`
and each ridge lies in exactly two facets. -/
theorem chainPseudomanifold_of_standardSpherePair {M : Set P} {r : ℕ}
    (h : StandardSpherePair (spanned M) ∅ r 0) : ChainPseudomanifold M r :=
  chainPseudomanifold_of_standardSpherePair_self (standardSpherePair_self h)

end Sphere

/-! ### Maximal chains and diamonds -/

namespace ChainPseudomanifold

variable [Finite P] {M : Set P} {r : ℕ}

/-- Every chain extends to a facet, a chain with `r` elements. -/
theorem exists_superset (h : ChainPseudomanifold M r) {C : Set P} (hCM : C ⊆ M)
    (hC : IsChain (· ≤ ·) C) : ∃ D, C ⊆ D ∧ D ⊆ M ∧ IsChain (· ≤ ·) D ∧ D.ncard = r := by
  induction hk : r - C.ncard generalizing C with
  | zero => exact ⟨C, subset_rfl, hCM, hC, le_antisymm (h.ncard_le C hCM hC) (by omega)⟩
  | succ k ih =>
    obtain ⟨w, hwM, hwC, hch⟩ := h.exists_insert C hCM hC (by omega)
    obtain ⟨D, hD, hDM, hDc, hDr⟩ := ih (insert_subset hwM hCM) hch
      (by rw [ncard_insert_of_notMem hwC (toFinite C)]; omega)
    exact ⟨D, (subset_insert _ _).trans hD, hDM, hDc, hDr⟩

/-- **Diamonds**: if the chains above `y` form a pseudomanifold, every interval `[y, w]` of length
two has exactly two interior elements. -/
theorem ncard_Ioo {y a w : P} (h : ChainPseudomanifold (Ioi y) r) (hya : y ⋖ a) (haw : a ⋖ w) :
    (Ioo y w).ncard = 2 := by
  have hyw : y < w := hya.lt.trans haw.lt
  obtain ⟨C, hC, hCM, hCc, hCr⟩ := h.exists_superset (C := {a, w})
    (insert_subset hya.lt (singleton_subset_iff.2 hyw)) (IsChain.pair haw.le)
  have haC : a ∈ C := hC (mem_insert _ _)
  have hwC : w ∈ C := hC (mem_insert_of_mem _ rfl)
  have hR : (C \ {a}).ncard + 1 = r := by
    rw [ncard_sdiff_singleton_of_mem haC]
    have : 0 < C.ncard := (ncard_pos (toFinite C)).2 ⟨a, haC⟩
    omega
  have hRw : w ∈ C \ {a} := ⟨hwC, haw.lt.ne'⟩
  rw [← h.ncard_ridge _ (sdiff_subset.trans hCM) (hCc.mono sdiff_subset) hR]
  congr 1
  ext v
  simp only [mem_Ioo, mem_ofPred_eq, mem_Ioi, mem_sdiff, mem_singleton_iff, not_and, not_not]
  constructor
  · rintro ⟨hyv, hvw⟩
    refine ⟨hyv, fun hvC => ?_, ?_⟩
    · -- an element of `C` below `w` is `a`
      rcases hCc.total hvC haC with hva | hav
      · exact (lt_or_eq_of_le hva).elim (fun hva => (hya.2 hyv hva).elim) id
      · exact (lt_or_eq_of_le hav).elim (fun hav => (haw.2 hav hvw).elim) fun e => e.symm
    · refine (hCc.mono sdiff_subset).insert fun u hu _ => ?_
      rcases hCc.total hu.1 hwC with huw | hwu
      · -- `u ∈ C`, `u ≤ w`, `u ≠ a`: then `u = w`
        rcases hCc.total hu.1 haC with hua | hau
        · exact absurd (lt_of_le_of_ne hua hu.2) fun hua => hya.2 (hCM hu.1) hua
        · rcases lt_or_eq_of_le hau with hau | hau
          · rcases lt_or_eq_of_le huw with huw | huw
            · exact (haw.2 hau huw).elim
            · exact Or.inl (huw ▸ hvw.le)
          · exact absurd hau.symm hu.2
      · exact Or.inl (hvw.le.trans hwu)
  · rintro ⟨hyv, hvC, hch⟩
    refine ⟨hyv, ?_⟩
    have hvw : v ≠ w := fun e => haw.lt.ne' (hvC (e ▸ hwC) ▸ e).symm
    rcases hch.total (mem_insert _ _) (mem_insert_of_mem _ hRw) with hvw' | hwv
    · exact lt_of_le_of_ne hvw' hvw
    · -- `v > w` would extend the facet `C`
      exfalso
      have hvC' : v ∉ C := fun hv => haw.lt.not_ge (hvC hv ▸ hwv)
      have hins : IsChain (· ≤ ·) (insert v C) := by
        refine hCc.insert fun u hu _ => ?_
        by_cases hua : u = a
        · exact Or.inr (hua ▸ haw.lt.le.trans hwv)
        · exact hch.total (mem_insert _ _) (mem_insert_of_mem _ ⟨hu, hua⟩)
      have := h.ncard_le _ (insert_subset hyv hCM) hins
      rw [ncard_insert_of_notMem hvC' (toFinite C)] at this
      omega

/-- **Links**: the chains of the link of an element of a pseudomanifold of rank `r + 1` form a
pseudomanifold of rank `r`. -/
theorem link {M : Set P} {r : ℕ} (h : ChainPseudomanifold M (r + 1)) {z : P} (hz : z ∈ M) :
    ChainPseudomanifold (M ∩ (Iio z ∪ Ioi z)) r := by
  have hzC : ∀ {C : Set P}, C ⊆ M ∩ (Iio z ∪ Ioi z) → z ∉ C := fun hC hzC => by
    rcases (hC hzC).2 with h | h <;> exact lt_irrefl _ h
  have hins : ∀ {C : Set P}, C ⊆ M ∩ (Iio z ∪ Ioi z) → IsChain (· ≤ ·) C →
      insert z C ⊆ M ∧ IsChain (· ≤ ·) (insert z C) ∧ (insert z C).ncard = C.ncard + 1 :=
    fun hC hc => ⟨insert_subset hz fun _ hy => (hC hy).1,
      isChain_insert_of_link hc fun _ hy => (hC hy).2,
      ncard_insert_of_notMem (hzC hC) (toFinite _)⟩
  have hdiff : ∀ {C : Set P}, C ⊆ M ∩ (Iio z ∪ Ioi z) → insert z C \ {z} = C := fun hC => by
    rw [insert_sdiff_of_mem _ (mem_singleton z), sdiff_singleton_eq_self (hzC hC)]
  refine ⟨fun C hC hc => ?_, fun C hC hc hlt => ?_, fun C hC hc hr => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hins hC hc
    have := h.ncard_le _ h₁ h₂
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := hins hC hc
    obtain ⟨w, hwM, hwC, hch⟩ := h.exists_insert _ h₁ h₂ (by omega)
    have hw := (setOf_insert_link h₂ h₁ (mem_insert z C)).symm ▸
      (show w ∈ {w | w ∈ M ∧ w ∉ insert z C ∧ IsChain (· ≤ ·) (insert w (insert z C))} from
        ⟨hwM, hwC, hch⟩)
    rw [hdiff hC] at hw
    exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hins hC hc
    have := h.ncard_ridge _ h₁ h₂ (by omega)
    rwa [setOf_insert_link h₂ h₁ (mem_insert z C), hdiff hC] at this

/-- **No cone points**: in a pseudomanifold of positive rank, every element misses some facet. -/
theorem exists_facet_notMem {M : Set P} {r : ℕ} (h : ChainPseudomanifold M (r + 1)) {e : P}
    (he : e ∈ M) : ∃ D ⊆ M, IsChain (· ≤ ·) D ∧ D.ncard = r + 1 ∧ e ∉ D := by
  obtain ⟨D, hD, hDM, hDc, hDr⟩ := h.exists_superset (C := {e}) (singleton_subset_iff.2 he)
    (IsChain.singleton)
  have heD : e ∈ D := hD rfl
  have hR : (D \ {e}).ncard + 1 = r + 1 := by
    rw [ncard_sdiff_singleton_of_mem heD]
    have : 0 < D.ncard := (ncard_pos (toFinite D)).2 ⟨e, heD⟩
    omega
  have h2 := h.ncard_ridge _ (sdiff_subset.trans hDM) (hDc.mono sdiff_subset) hR
  obtain ⟨w₁, w₂, hw, hset⟩ := ncard_eq_two.1 h2
  have hmem : ∀ w, w = w₁ ∨ w = w₂ →
      w ∈ M ∧ w ∉ D \ {e} ∧ IsChain (· ≤ ·) (insert w (D \ {e})) := fun w hw' => by
    have : w ∈ ({w₁, w₂} : Set P) := by rcases hw' with rfl | rfl <;> simp
    rw [← hset] at this
    exact this
  obtain ⟨w, hw', hwe⟩ : ∃ w, (w = w₁ ∨ w = w₂) ∧ w ≠ e := by
    by_cases h₁ : w₁ = e
    · exact ⟨w₂, Or.inr rfl, fun h₂ => hw (h₁.trans h₂.symm)⟩
    · exact ⟨w₁, Or.inl rfl, h₁⟩
  obtain ⟨hwM, hwD, hch⟩ := hmem w hw'
  refine ⟨insert w (D \ {e}), insert_subset hwM (sdiff_subset.trans hDM), hch, ?_, ?_⟩
  · rw [ncard_insert_of_notMem hwD (toFinite _)]; omega
  · rintro (h | ⟨-, h⟩)
    · exact hwe h.symm
    · exact h rfl

end ChainPseudomanifold

end FCT.Geometry
