module

public import FCT.Geometry.SectionSpacer
public import FCT.Geometry.TrussCells

/-!
# The central bounds of a framed regular cell are facets

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §3.1.2.  Let `X` be a finite poset
whose order complex carries a framing `F` on an ordered complex `K` with the nonempty chains as
faces, such that the strict upper closure of every element is a pseudomanifold and the framing is
combinatorially flat on every closed cell `Ici x`, as for a framed regular cell complex.

For every `z` with `Ici z` not a point, let `k` be the top label in `Ici z`.  The top step of
the integral of `F` on `Ici z` collapses exactly the vectors of label `k`, so by DD Prop 3.12
(`IsLinearStep.injective_or_spacer`) `z` has a `k`-vector `z⁻ → z` and a `k`-vector `z → z⁺`
inside `Ici z`, and these are its only `k`-neighbours there (`Framing.TopStep`, from
`Framing.exists_topStep`).  **These central bounds are facets of `z`**
(`FrCellComplex.covBy_of_pLab`): `z ⋖ z⁻` and `z ⋖ z⁺`.  With `IsLinearStep.le_of_fibreMin` this
completes DD Lemma 3.16 (`FrCellComplex.injective_or_central`): the faces of `z⁻` are exactly the
fibre minima of the top step, those of `z⁺` its fibre maxima.

## Main statements

* `Framing.tri`, `Framing.tri'`: in a triangle with a side of label `k` and another side of label
  below `k`, the two short sides have the same label and orientation.
* `ChainPseudomanifold.preimage_val`, `IsMaxChain`, `exists_isMaxChain_notMem` (no cone points),
  `IsMaxChain.insert_of_covBy`: maximal chains of closed cells.
* **`Framing.covBy_and_noPoles`**: the covering induction, for any framing on the chains of a
  finite poset given the pseudomanifold property of each `Ioi z` and a `Framing.TopStep` for each
  closed cell.
* **`Framing.exists_topStep`**: the top step of a combinatorially flat closed cell.
* **`FrCellComplex.covBy_of_pLab`**, **`FrCellComplex.injective_or_central`**: DD Lemma 3.16.

## The induction

The covering is proved together with an auxiliary statement, by well-founded induction on `z`
from the top of `X` down (that is, on the size of the closed cell `Ici z`):

* `NoPoles z`: there are no two elements `f ≠ f'` above `z`, joined to `z` by vectors with the
  same label and the same orientation, such that every maximal chain of `Ici z` passes through
  `f` or `f'`.

*Covering from `NoPoles`.*  Let `y` be a facet of `z` below `z⁻`.  The labels in `Ici y` are below
`k`: a `k`-vector on a maximal chain of `Ici y` through `z⁻` would, with `z` added, give a chain
with two `k`-vectors on different vertices.  So the maximal chains of `Ici z` through `y`, which
have a `k`-vector, have it at `z`: every maximal chain of `Ici y` passes through `z⁻` or `z⁺`.  If
only `z⁻` lies above `y`, it lies on every facet of the pseudomanifold `Ioi y`, which has no cone
points, so `y = z⁻`.  Otherwise both central bounds lie above `y`; the triangles `{z⁻, z, y}` and
`{z⁺, z, y}`, with a top-label side, give the vectors from `y` to both bounds the label of
`z → y` and the same orientation (`Framing.tri'`), against `NoPoles y`.

*`NoPoles` from the covering.*  The two poles cannot carry the top label of `Ici z` (the two
`k`-neighbours of `z` have opposite orientations).  Every maximal chain of `Ici z⁻` extends by `z`,
so passes through a pole; neither pole is `z⁻`, and by the absence of cone points both lie above
`z⁻`.  The triangles `{z⁻, z, f}` move the poles, with their label and orientation, to `z⁻`,
against `NoPoles z⁻`.

The vertical bigon (module documentation of `FCT.Geometry.SectionSpacer`) is the base pattern of
this argument: its edges are cells with two poles of the same label and orientation.

DD states the covering as part of Lemma 3.16 and argues it with the integrals of closed
subcells (Lemma 3.17: the integral of a closed subcell is the restriction of the integral).  The
induction here uses only the top step of the integral of every closed cell, through its labels,
and does not need Lemma 3.17.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

/-! ### Triangles -/

namespace Framing

variable {V : Type u} {K : OrdComplex V} {n : ℕ} (F : Framing K n)

/-- `a` and `b` are joined by a vector of label `l`, in one of the two orientations. -/
def PLab (a b : V) (l : Fin n) : Prop :=
  (∃ h : K.IsSimplex ![a, b], F.lab h = l) ∨ ∃ h : K.IsSimplex ![b, a], F.lab h = l

variable {F}

lemma PLab.symm {a b : V} {l : Fin n} (h : F.PLab a b l) : F.PLab b a l := Or.symm h

omit F in
lemma eq_of_isSimplex_pair_swap {a b : V} (h : K.IsSimplex ![a, b]) (h' : K.IsSimplex ![b, a]) :
    a = b := by
  have e := K.ordered h h' (by
    ext v
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, mem_union, mem_singleton_iff]
    tauto)
  simpa using congrFun e 0

lemma PLab.eq_lab {a b : V} {l : Fin n} (h : F.PLab a b l) (hab : K.IsSimplex ![a, b]) :
    F.lab hab = l := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · exact e
  · obtain rfl := eq_of_isSimplex_pair_swap hab h
    exact absurd rfl (K.ne_of_isSimplex_pair hab)

lemma PLab.eq {a b : V} {l l' : Fin n} (h : F.PLab a b l) (h' : F.PLab a b l') : l = l' := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · exact e.symm.trans (h'.eq_lab h)
  · exact e.symm.trans (h'.symm.eq_lab h)

/-- Two distinct vertices of a face are joined by a vector. -/
lemma exists_pLab {σ : Set V} (hσ : K.IsFace σ) {a b : V} (ha : a ∈ σ) (hb : b ∈ σ)
    (hab : a ≠ b) : ∃ l, F.PLab a b l := by
  have hf := K.isFace_of_subset hσ (insert_subset ha (singleton_subset_iff.2 hb))
    (insert_nonempty a {b})
  rcases K.isSimplex_pair_of_isFace hf hab with h | h
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩

lemma lab_pair_eq {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) {i j : Fin (m + 1)}
    (hij : i < j) {a b : V} (ha : x i = a) (hb : x j = b) (hab : K.IsSimplex ![a, b]) :
    F.lab hab = F.lab (K.isSimplex_pair hx hij) := by
  subst ha hb; rfl

/-- The spine labels of a `2`-simplex differ. -/
lemma lab_spine_ne {x : Fin 3 → V} (hx : K.IsSimplex x) :
    F.lab (K.isSimplex_pair hx (show (0 : Fin 3) < 1 by decide)) ≠
      F.lab (K.isSimplex_pair hx (show (1 : Fin 3) < 2 by decide)) := by
  rw [← F.label_eq_lab hx, ← F.label_eq_lab hx]
  have h₀ := (F.fr x hx).label_spine 0
  have h₁ := (F.fr x hx).label_spine 1
  intro e
  have : (F.fr x hx) 0 = (F.fr x hx) 1 := by
    rw [← h₀, ← h₁]; exact e
  exact absurd ((F.fr x hx).injective this) (by decide)

/-- **Triangles with a long side**: in a face `{u, v, w}` with a vector `u → v` of label `k`,
if one of the other two sides has a label below `k`, both have the same label, and `w` lies on
the same side of `u` and of `v`. -/
theorem tri {u v w : V} {k l₁ l₂ : Fin n} (huv : K.IsSimplex ![u, v]) (hk : F.lab huv = k)
    (hσ : K.IsFace {u, v, w}) (hwu : w ≠ u) (hwv : w ≠ v) (h₁ : F.PLab u w l₁)
    (h₂ : F.PLab v w l₂) (hlt : l₁ < k ∨ l₂ < k) :
    l₁ = l₂ ∧ (K.IsSimplex ![w, u] ↔ K.IsSimplex ![w, v]) := by
  obtain ⟨m, x, hx, hr⟩ := hσ
  have huv' : u ≠ v := K.ne_of_isSimplex_pair huv
  have hm : m = 2 := by
    have := K.card_range hx
    rw [hr, Nat.card_coe_set_eq, ncard_insert_of_notMem (by simp [huv', hwu.symm]),
      ncard_pair hwv.symm] at this
    omega
  subst hm
  have hmem : ∀ c ∈ ({u, v, w} : Set V), ∃ i, x i = c := fun c hc => by
    rw [← hr] at hc; exact hc
  obtain ⟨i, hi⟩ := hmem u (by simp)
  obtain ⟨j, hj⟩ := hmem v (by simp)
  obtain ⟨l, hl⟩ := hmem w (by simp)
  have hij : i < j := K.lt_of_isSimplex_pair hx (by rw [hi, hj]; exact huv)
    (fun e => huv' (by rw [← hi, ← hj, e]))
  have hli : l ≠ i := fun e => hwu (by rw [← hl, ← hi, e])
  have hlj : l ≠ j := fun e => hwv (by rw [← hl, ← hj, e])
  have hne := F.lab_spine_ne hx
  have htr := F.lab_trans hx (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)
  -- the vector of the side through two positions
  have side : ∀ {a b : V} {p q : Fin 3} (hpq : p < q), x p = a → x q = b → ∀ {l' : Fin n},
      F.PLab a b l' → l' = F.lab (K.isSimplex_pair hx hpq) ∧ K.IsSimplex ![a, b] ∧
        ¬ K.IsSimplex ![b, a] := by
    intro a b p q hpq hp hq l' hl'
    have hs : K.IsSimplex ![a, b] := by rw [← hp, ← hq]; exact K.isSimplex_pair hx hpq
    refine ⟨(hl'.eq_lab hs).symm.trans (F.lab_pair_eq hx hpq hp hq hs), hs, fun h' => ?_⟩
    exact K.ne_of_isSimplex_pair hs (eq_of_isSimplex_pair_swap hs h')
  have hk' := hk.symm.trans (F.lab_pair_eq hx hij hi hj huv)
  have hcases : (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ l = 0) := by
    have := i.isLt; have := j.isLt; have := l.isLt
    have hij' : i.val < j.val := hij
    have hli' : l.val ≠ i.val := fun e => hli (Fin.ext e)
    have hlj' : l.val ≠ j.val := fun e => hlj (Fin.ext e)
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `u v w`
    obtain ⟨e₁, -, n₁⟩ := side (show (0 : Fin 3) < 2 by decide) hi hl h₁
    obtain ⟨e₂, -, n₂⟩ := side (show (1 : Fin 3) < 2 by decide) hj hl h₂
    rw [htr, ← hk', ← e₂] at e₁
    have hb : l₂ < k := by
      rcases hlt with h | h
      · rw [e₁] at h
        rcases min_lt_iff.1 h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      · exact h
    exact ⟨by rw [e₁, min_eq_right hb.le], iff_of_false n₁ n₂⟩
  · -- `u w v`
    obtain ⟨e₁, -, -⟩ := side (show (0 : Fin 3) < 1 by decide) hi hl h₁
    obtain ⟨e₂, -, -⟩ := side (show (1 : Fin 3) < 2 by decide) hl hj h₂.symm
    exfalso
    rw [htr, ← e₁, ← e₂] at hk'
    rcases hlt with h | h
    · rw [hk'] at h; exact absurd h (not_lt.2 (min_le_left _ _))
    · rw [hk'] at h; exact absurd h (not_lt.2 (min_le_right _ _))
  · -- `w u v`
    obtain ⟨e₁, s₁, -⟩ := side (show (0 : Fin 3) < 1 by decide) hl hi h₁.symm
    obtain ⟨e₂, s₂, -⟩ := side (show (0 : Fin 3) < 2 by decide) hl hj h₂.symm
    rw [htr, ← e₁, ← hk'] at e₂
    have hb : l₁ < k := by
      rcases hlt with h | h
      · exact h
      · rw [e₂] at h
        rcases min_lt_iff.1 h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
    exact ⟨by rw [e₂, min_eq_left hb.le], iff_of_true s₁ s₂⟩

lemma PLab.ne {a b : V} {l : Fin n} (h : F.PLab a b l) : a ≠ b := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact K.ne_of_isSimplex_pair h
  · exact (K.ne_of_isSimplex_pair h).symm

lemma PLab.isFace {a b : V} {l : Fin n} (h : F.PLab a b l) : K.IsFace {a, b} := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · have := K.isFace_range h; rwa [OrdComplex.range_pair] at this
  · have := K.isFace_range h; rwa [OrdComplex.range_pair, pair_comm] at this

omit F in
lemma isSimplex_pair_iff_not {a b : V} (hf : K.IsFace {a, b}) (hab : a ≠ b) :
    K.IsSimplex ![a, b] ↔ ¬ K.IsSimplex ![b, a] :=
  ⟨K.not_isSimplex_pair_swap, fun h => (K.isSimplex_pair_of_isFace hf hab).resolve_right h⟩

/-- `Framing.tri` for a long side of either orientation. -/
theorem tri' {u v w : V} {k l₁ l₂ : Fin n} (huv : F.PLab u v k) (hσ : K.IsFace {u, v, w})
    (hwu : w ≠ u) (hwv : w ≠ v) (h₁ : F.PLab u w l₁) (h₂ : F.PLab v w l₂)
    (hlt : l₁ < k ∨ l₂ < k) : l₁ = l₂ ∧ (K.IsSimplex ![w, u] ↔ K.IsSimplex ![w, v]) := by
  rcases huv with ⟨h, hk⟩ | ⟨h, hk⟩
  · exact tri h hk hσ hwu hwv h₁ h₂ hlt
  · have := tri h hk (by rwa [insert_comm]) hwv hwu h₂ h₁ hlt.symm
    exact ⟨this.1.symm, this.2.symm⟩

end Framing

/-! ### Pseudomanifolds on subtypes and maximal chains -/

section Chains

variable {P : Type*} [PartialOrder P]

lemma isChain_image_val_iff {S : Set P} {C : Set S} :
    IsChain (· ≤ ·) (Subtype.val '' C) ↔ IsChain (· ≤ ·) C := by
  constructor
  · intro h a ha b hb hab
    exact h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) (fun e => hab (Subtype.ext e))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact h ha hb (fun e => hab (congrArg Subtype.val e))

/-- A pseudomanifold inside `S` is a pseudomanifold of the subtype. -/
theorem ChainPseudomanifold.preimage_val [Finite P] {S M : Set P} (hMS : M ⊆ S) {r : ℕ}
    (h : ChainPseudomanifold M r) : ChainPseudomanifold (Subtype.val ⁻¹' M : Set S) r := by
  have hsub : ∀ {C : Set S}, C ⊆ Subtype.val ⁻¹' M → Subtype.val '' C ⊆ M := by
    rintro C hC _ ⟨a, ha, rfl⟩; exact hC ha
  have hn : ∀ C : Set S, (Subtype.val '' C).ncard = C.ncard := fun C =>
    ncard_image_of_injective _ Subtype.val_injective
  refine ⟨fun C hC hc => ?_, fun C hC hc hlt => ?_, fun C hC hc hr => ?_⟩
  · rw [← hn]; exact h.ncard_le _ (hsub hC) (isChain_image_val_iff.2 hc)
  · obtain ⟨w, hwM, hwC, hch⟩ := h.exists_insert _ (hsub hC) (isChain_image_val_iff.2 hc)
      (by rw [hn]; exact hlt)
    refine ⟨⟨w, hMS hwM⟩, hwM, fun hw => hwC (mem_image_of_mem _ hw), ?_⟩
    rw [← isChain_image_val_iff, image_insert_eq]
    exact hch
  · rw [← h.ncard_ridge _ (hsub hC) (isChain_image_val_iff.2 hc) (by rw [hn]; exact hr),
      ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨w, ⟨hwM, hwC, hch⟩, rfl⟩
      refine ⟨hwM, fun ⟨a, ha, e⟩ => hwC (Subtype.ext e ▸ ha), ?_⟩
      rw [← isChain_image_val_iff, image_insert_eq] at hch
      exact hch
    · rintro ⟨hwM, hwC, hch⟩
      refine ⟨⟨w, hMS hwM⟩, ⟨hwM, fun hw => hwC ⟨_, hw, rfl⟩, ?_⟩, rfl⟩
      rw [← isChain_image_val_iff, image_insert_eq]
      exact hch

/-- A **maximal chain** of `S`. -/
def IsMaxChain (S D : Set P) : Prop :=
  D ⊆ S ∧ IsChain (· ≤ ·) D ∧ ∀ w ∈ S, IsChain (· ≤ ·) (insert w D) → w ∈ D

lemma IsMaxChain.mem_of_le {S D : Set P} (h : IsMaxChain S D) {z : P} (hz : z ∈ S)
    (hzD : ∀ y ∈ D, z ≤ y) : z ∈ D :=
  h.2.2 z hz (h.2.1.insert fun y hy _ => Or.inl (hzD y hy))

lemma IsMaxChain.bot_mem {z : P} {D : Set P} (h : IsMaxChain (Ici z) D) : z ∈ D :=
  h.mem_of_le (mem_Ici.2 le_rfl) fun _ hy => h.1 hy

/-- Every chain of a finite set lies in a maximal one. -/
lemma exists_isMaxChain [Finite P] {S C : Set P} (hCS : C ⊆ S) (hC : IsChain (· ≤ ·) C) :
    ∃ D, C ⊆ D ∧ IsMaxChain S D := by
  obtain ⟨D, ⟨hCD, hDS, hD⟩, hmax⟩ := Set.exists_max_image
    {D : Set P | C ⊆ D ∧ D ⊆ S ∧ IsChain (· ≤ ·) D} ncard (Set.toFinite _) ⟨C, subset_rfl, hCS, hC⟩
  refine ⟨D, hCD, hDS, hD, fun w hw hch => by_contra fun hwD => ?_⟩
  have := hmax (insert w D) ⟨hCD.trans (subset_insert _ _), insert_subset hw hDS, hch⟩
  rw [ncard_insert_of_notMem hwD (toFinite D)] at this
  omega

variable [Finite P] {z : P} {r : ℕ}

/-- The maximal chains of a closed cell `Ici z` are its bottom added to the facets of `Ioi z`. -/
lemma IsMaxChain.ncard_eq (hP : ChainPseudomanifold (Ioi z) r) {D : Set P}
    (h : IsMaxChain (Ici z) D) : D.ncard = r + 1 := by
  have hz := h.bot_mem
  have hsub : D \ {z} ⊆ Ioi z := fun y hy => lt_of_le_of_ne (h.1 hy.1) (Ne.symm hy.2)
  have hc := h.2.1.mono (sdiff_subset : D \ {z} ⊆ D)
  have h₁ := hP.ncard_le _ hsub hc
  have h₂ : ¬ (D \ {z}).ncard < r := fun hlt => by
    obtain ⟨w, hw, hwD, hch⟩ := hP.exists_insert _ hsub hc hlt
    have hwD' : w ∈ D := h.2.2 w (le_of_lt hw) (by
      have := hch.insert (a := z) fun y hy _ => by
        rcases hy with rfl | hy
        · exact Or.inl (le_of_lt hw)
        · exact Or.inl (le_of_lt (hsub hy))
      rw [insert_comm, insert_sdiff_singleton, insert_eq_of_mem hz] at this
      exact this)
    exact hwD ⟨hwD', ne_of_gt hw⟩
  have := ncard_sdiff_singleton_of_mem hz (s := D)
  have : 0 < D.ncard := (ncard_pos (toFinite D)).2 ⟨z, hz⟩
  omega

/-- **No cone points**: every element above `z` misses some maximal chain of `Ici z`. -/
lemma exists_isMaxChain_notMem (hP : ChainPseudomanifold (Ioi z) r) {f : P} (hf : z < f) :
    ∃ D, IsMaxChain (Ici z) D ∧ f ∉ D := by
  obtain _ | r := r
  · have := hP.ncard_le {f} (singleton_subset_iff.2 hf) IsChain.singleton
    simp at this
  obtain ⟨E, hEM, hEc, hEr, hfE⟩ := hP.exists_facet_notMem hf
  have hzE : z ∉ E := fun h => lt_irrefl _ (hEM h)
  refine ⟨insert z E, ⟨insert_subset (mem_Ici.2 le_rfl) fun y hy => le_of_lt (hEM hy),
    hEc.insert fun y hy _ => Or.inl (le_of_lt (hEM hy)), fun w hw hch => ?_⟩, ?_⟩
  · rcases eq_or_ne z w with rfl | hzw
    · exact mem_insert _ _
    · by_contra hwE
      have hwE' : w ∉ E := fun h => hwE (mem_insert_of_mem _ h)
      have := hP.ncard_le (insert w E) (insert_subset (lt_of_le_of_ne hw hzw) hEM)
        (hch.mono (insert_subset_insert (subset_insert _ _)))
      rw [ncard_insert_of_notMem hwE' (toFinite E)] at this
      omega
  · rintro (h | h)
    · exact (ne_of_lt hf) h.symm
    · exact hfE h

omit [Finite P] in
/-- A maximal chain of a facet `Ici w` of `Ici z` extends by `z` to a maximal chain of `Ici z`. -/
lemma IsMaxChain.insert_of_covBy {w : P} (hzw : z ⋖ w) {D : Set P} (h : IsMaxChain (Ici w) D) :
    IsMaxChain (Ici z) (insert z D) := by
  have hwD := h.bot_mem
  refine ⟨insert_subset (mem_Ici.2 le_rfl) fun y hy => hzw.le.trans (h.1 hy),
    h.2.1.insert fun y hy _ => Or.inl (hzw.le.trans (h.1 hy)), fun u hu hch => ?_⟩
  rcases eq_or_ne z u with rfl | hzu
  · exact mem_insert _ _
  · have hzu' : z < u := lt_of_le_of_ne hu hzu
    rcases eq_or_ne u w with rfl | huw
    · exact mem_insert_of_mem _ hwD
    rcases hch.total (mem_insert u _) (mem_insert_of_mem _ (mem_insert_of_mem _ hwD)) with h' | h'
    · exact absurd (lt_of_le_of_ne h' huw) (hzw.2 hzu')
    · exact mem_insert_of_mem _ (h.2.2 u h' (hch.mono (insert_subset_insert
        (subset_insert _ _))))

end Chains

/-! ### The covering induction -/

section Covering

variable {X : Type u} [PartialOrder X] {K : OrdComplex X} {n : ℕ} {F : Framing K n}
  (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ)

namespace Framing

include hK in
lemma isFace_pair {a b : X} (h : a ≤ b ∨ b ≤ a) : K.IsFace {a, b} :=
  (hK _).2 ⟨insert_nonempty _ _, IsChain.singleton.insert fun _ hx _ => mem_singleton_iff.1 hx ▸ h⟩

include hK in
lemma isFace_triple {a b c : X} (h₁ : a ≤ b ∨ b ≤ a) (h₂ : b ≤ c ∨ c ≤ b) (h₃ : a ≤ c ∨ c ≤ a) :
    K.IsFace {a, b, c} := by
  refine (hK _).2 ⟨insert_nonempty _ _, ?_⟩
  refine IsChain.insert (IsChain.insert IsChain.singleton fun x hx _ => ?_) fun x hx _ => ?_
  · exact mem_singleton_iff.1 hx ▸ h₂
  · rcases hx with hx | hx
    · exact hx ▸ h₁
    · exact mem_singleton_iff.1 hx ▸ h₃

variable (F) in
/-- The facts about the top step of the closed cell `Ici z`, of label `k`, used by the covering
induction: labels in `Ici z` are at most `k`; `z` has exactly two `k`-neighbours in `Ici z`, of
opposite orientations; every maximal chain of `Ici z` has a `k`-vector; and the `k`-vectors of a
chain of `Ici z` share their vertices. -/
structure TopStep (z : X) (k : Fin n) : Prop where
  le : ∀ ⦃a b : X⦄ (h : K.IsSimplex ![a, b]), z ≤ a → z ≤ b → F.lab h ≤ k
  bounds : ∃ c c', z < c ∧ z < c' ∧ c ≠ c' ∧ F.PLab z c k ∧ F.PLab z c' k ∧
    ¬ (K.IsSimplex ![c, z] ↔ K.IsSimplex ![c', z]) ∧ ∀ w, z ≤ w → F.PLab z w k → w = c ∨ w = c'
  chain : ∀ D, IsMaxChain (Ici z) D → ∃ a ∈ D, ∃ b ∈ D, F.PLab a b k
  two : ∀ σ ⊆ Ici z, IsChain (· ≤ ·) σ → ∀ ⦃a b c d : X⦄, a ∈ σ → b ∈ σ → c ∈ σ → d ∈ σ →
    F.PLab a b k → F.PLab c d k → c = a ∨ c = b

variable (F) in
/-- `z` has **no poles**: no two elements above `z`, joined to `z` by vectors of one label and
one orientation, meet every maximal chain of `Ici z`. -/
def NoPoles (z : X) : Prop :=
  ∀ ⦃f f' : X⦄ ⦃l : Fin n⦄, z < f → z < f' → f ≠ f' → F.PLab z f l → F.PLab z f' l →
    (K.IsSimplex ![f, z] ↔ K.IsSimplex ![f', z]) → ∃ D, IsMaxChain (Ici z) D ∧ f ∉ D ∧ f' ∉ D

lemma TopStep.le_of_pLab {z : X} {k : Fin n} (hT : F.TopStep z k) {a b : X} {l : Fin n}
    (h : F.PLab a b l) (ha : z ≤ a) (hb : z ≤ b) : l ≤ k := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact hT.le h ha hb
  · exact hT.le h hb ha

variable [Finite X]

include hK in
/-- **The covering induction**: for every `z`, the `k`-neighbours of `z` for the top label `k` of
`Ici z` are facets of `z`, and `z` has no poles. -/
theorem covBy_and_noPoles (hP : ∀ z : X, ∃ r, ChainPseudomanifold (Ioi z) r)
    (hT : ∀ z : X, (Ioi z).Nonempty → ∃ k, F.TopStep z k) (z : X) :
    (∀ k, F.TopStep z k → ∀ c, z ≤ c → F.PLab z c k → z ⋖ c) ∧ F.NoPoles z := by
  induction z using WellFoundedGT.induction with
  | _ z ih =>
  have hB : ∀ k, F.TopStep z k → ∀ c, z ≤ c → F.PLab z c k → z ⋖ c := by
    intro k hTz
    -- the covering for one central bound `c`, the other one being `c'`
    have key : ∀ c c', z < c → z < c' → c ≠ c' → F.PLab z c k → F.PLab z c' k →
        (∀ w, z ≤ w → F.PLab z w k → w = c ∨ w = c') → z ⋖ c := by
      intro c c' hzc hzc' hcc' hc hc' honly
      refine ⟨hzc, fun w hzw hwc => ?_⟩
      -- a facet `y` of `z` below `c`
      obtain ⟨y, hy⟩ := (toFinite {y | z < y ∧ y < c}).exists_minimal ⟨w, hzw, hwc⟩
      obtain ⟨hzy, hyc⟩ := hy.1
      have hcov : z ⋖ y := ⟨hzy, fun u hzu huy =>
        (hy.2 (show u ∈ {y | z < y ∧ y < c} from ⟨hzu, huy.trans hyc⟩) huy.le).not_gt huy⟩
      -- the labels in `Ici y` are below `k`
      obtain ⟨ky, hTy⟩ := hT y ⟨c, hyc⟩
      obtain ⟨D₀, hD₀, hD₀m⟩ := exists_isMaxChain (S := Ici y) (C := {y, c})
        (insert_subset (mem_Ici.2 le_rfl) (singleton_subset_iff.2 hyc.le)) (IsChain.pair hyc.le)
      obtain ⟨a, ha, b, hb, hab⟩ := hTy.chain D₀ hD₀m
      have hzD : ∀ x ∈ D₀, z ≤ x := fun x hx => hzy.le.trans (hD₀m.1 hx)
      have hky : ky < k := by
        refine lt_of_le_of_ne (hTz.le_of_pLab hab (hzD a ha) (hzD b hb)) fun e => ?_
        rw [e] at hab
        have hσ : insert z D₀ ⊆ Ici z := insert_subset (mem_Ici.2 le_rfl) hzD
        have hch : IsChain (· ≤ ·) (insert z D₀) :=
          hD₀m.2.1.insert fun x hx _ => Or.inl (hzD x hx)
        have hcD : c ∈ D₀ := hD₀ (mem_insert_of_mem _ rfl)
        have h₁ := hTz.two _ hσ hch (mem_insert _ _) (mem_insert_of_mem _ hcD)
          (mem_insert_of_mem _ ha) (mem_insert_of_mem _ hb) hc hab
        have h₂ := hTz.two _ hσ hch (mem_insert _ _) (mem_insert_of_mem _ hcD)
          (mem_insert_of_mem _ hb) (mem_insert_of_mem _ ha) hc hab.symm
        have hza : a ≠ z := (lt_of_lt_of_le hzy (hD₀m.1 ha)).ne'
        have hzb : b ≠ z := (lt_of_lt_of_le hzy (hD₀m.1 hb)).ne'
        exact hab.ne ((h₁.resolve_left hza).trans (h₂.resolve_left hzb).symm)
      have hlt : ∀ ⦃a b : X⦄ ⦃l : Fin n⦄, F.PLab a b l → y ≤ a → y ≤ b → l < k :=
        fun a b l h ha hb => (hTy.le_of_pLab h ha hb).trans_lt hky
      -- every maximal chain of `Ici y` passes through a central bound
      have hmc : ∀ D, IsMaxChain (Ici y) D → c ∈ D ∨ c' ∈ D := by
        intro D hD
        obtain ⟨a, ha, b, hb, hab⟩ := hTz.chain _ (hD.insert_of_covBy hcov)
        have hyD : ∀ x ∈ D, y ≤ x := fun x hx => hD.1 hx
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab.ne
        · rw [ha] at hab
          exact (honly b (hzy.le.trans (hyD b hb)) hab).imp (fun e : b = c => e ▸ hb)
            (fun e : b = c' => e ▸ hb)
        · rw [hb] at hab
          exact (honly a (hzy.le.trans (hyD a ha)) hab.symm).imp (fun e : a = c => e ▸ ha)
            (fun e : a = c' => e ▸ ha)
        · exact absurd (hlt hab (hyD a ha) (hyD b hb)) (lt_irrefl _)
      -- so both central bounds lie above `y`
      have hyc' : y < c' := by
        by_cases h : y ≤ c'
        · refine lt_of_le_of_ne h fun e => ?_
          have hc'c : c' < c := e ▸ hyc
          have hch := ((hK _).1 (isFace_triple hK (Or.inl hzc.le) (Or.inr hc'c.le)
            (Or.inl hzc'.le))).2
          rcases hTz.two {z, c, c'} (insert_subset (mem_Ici.2 le_rfl)
              (insert_subset hzc.le (singleton_subset_iff.2 hzc'.le))) hch (mem_insert _ _)
              (mem_insert_of_mem _ (mem_insert _ _)) (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
              (mem_insert _ _) hc hc'.symm with h' | h'
          · exact hzc'.ne' h'
          · exact hcc' h'.symm
        · exfalso
          obtain ⟨r, hr⟩ := hP y
          obtain ⟨D, hD, hcD⟩ := exists_isMaxChain_notMem hr hyc
          rcases hmc D hD with h' | h'
          · exact hcD h'
          · exact h (hD.1 h')
      -- the triangles `{c, z, y}`, `{c', z, y}` make `c`, `c'` poles of `y`
      obtain ⟨l₀, h₀⟩ := F.exists_pLab (isFace_pair hK (Or.inl hzy.le)) (mem_insert _ _)
        (mem_insert_of_mem _ rfl) hzy.ne
      obtain ⟨l₁, h₁⟩ := F.exists_pLab (isFace_pair hK (Or.inl hyc.le))
        (mem_insert_of_mem _ rfl) (mem_insert _ _) hyc.ne'
      obtain ⟨l₂, h₂⟩ := F.exists_pLab (isFace_pair hK (Or.inl hyc'.le))
        (mem_insert_of_mem _ rfl) (mem_insert _ _) hyc'.ne'
      have t₁ := tri' hc.symm (isFace_triple hK (Or.inr hzc.le) (Or.inl hzy.le) (Or.inr hyc.le))
        hyc.ne hzy.ne' h₁ h₀ (Or.inl (hlt h₁ hyc.le le_rfl))
      have t₂ := tri' hc'.symm (isFace_triple hK (Or.inr hzc'.le) (Or.inl hzy.le)
        (Or.inr hyc'.le)) hyc'.ne hzy.ne' h₂ h₀ (Or.inl (hlt h₂ hyc'.le le_rfl))
      have o : ∀ x, y < x → (K.IsSimplex ![x, y] ↔ ¬ K.IsSimplex ![y, x]) := fun x hx =>
        isSimplex_pair_iff_not (isFace_pair hK (Or.inr hx.le)) hx.ne'
      have hor : K.IsSimplex ![c, y] ↔ K.IsSimplex ![c', y] :=
        (o c hyc).trans ((not_congr (t₁.2.trans t₂.2.symm)).trans (o c' hyc').symm)
      obtain ⟨D, hD, hcD, hc'D⟩ :=
        (ih y hzy).2 hyc hyc' hcc' (t₁.1 ▸ h₁.symm) (t₂.1 ▸ h₂.symm) hor
      rcases hmc D hD with h | h
      · exact hcD h
      · exact hc'D h
    intro c hzc hc
    obtain ⟨c₁, c₂, hz₁, hz₂, h₁₂, hc₁, hc₂, -, honly⟩ := hTz.bounds
    rcases honly c hzc hc with rfl | rfl
    · exact key _ _ hz₁ hz₂ h₁₂ hc₁ hc₂ honly
    · exact key _ _ hz₂ hz₁ h₁₂.symm hc₂ hc₁ fun w hw h => (honly w hw h).symm
  refine ⟨hB, fun f f' l hzf hzf' hff' hf hf' hor => ?_⟩
  by_contra H
  have hall : ∀ D, IsMaxChain (Ici z) D → f ∈ D ∨ f' ∈ D := fun D hD => by
    by_contra h
    exact H ⟨D, hD, not_or.1 h⟩
  obtain ⟨k, hTz⟩ := hT z ⟨f, hzf⟩
  obtain ⟨c, c', hzc, hzc', hcc', hc, hc', hopp, honly⟩ := hTz.bounds
  -- the poles do not carry the top label
  have hl : l < k := by
    refine lt_of_le_of_ne (hTz.le_of_pLab hf le_rfl hzf.le) fun e => ?_
    rw [e] at hf hf'
    rcases honly f hzf.le hf with rfl | rfl <;> rcases honly f' hzf'.le hf' with rfl | rfl
    · exact hff' rfl
    · exact hopp hor
    · exact hopp hor.symm
    · exact hff' rfl
  have hcov := hB k hTz c hzc.le hc
  have hall' : ∀ D, IsMaxChain (Ici c) D → f ∈ D ∨ f' ∈ D := fun D hD =>
    (hall _ (hD.insert_of_covBy hcov)).imp (fun h => h.resolve_left hzf.ne')
      (fun h => h.resolve_left hzf'.ne')
  have hnc : ∀ {g}, F.PLab z g l → g ≠ c := fun hg e => by
    subst e; exact hl.ne (hg.eq hc)
  -- both poles lie above the central bound `c`
  have above : ∀ {g g'}, (∀ D, IsMaxChain (Ici c) D → g ∈ D ∨ g' ∈ D) → g ≠ c → g' ≠ c →
      c < g := by
    intro g g' hgg hg hg'
    obtain ⟨r, hr⟩ := hP c
    by_cases h : c ≤ g
    · exact lt_of_le_of_ne h (Ne.symm hg)
    · exfalso
      have hin : ∀ D, IsMaxChain (Ici c) D → g' ∈ D := fun D hD =>
        (hgg D hD).resolve_left fun h' => h (hD.1 h')
      by_cases h' : c ≤ g'
      · obtain ⟨D, hD, hD'⟩ := exists_isMaxChain_notMem hr (lt_of_le_of_ne h' (Ne.symm hg'))
        exact hD' (hin D hD)
      · obtain ⟨D, -, hD⟩ := exists_isMaxChain (S := Ici c) (C := {c})
          (singleton_subset_iff.2 (mem_Ici.2 le_rfl)) IsChain.singleton
        exact h' (hD.1 (hin D hD))
  have hcf := above hall' (hnc hf) (hnc hf')
  have hcf' := above (fun D hD => (hall' D hD).symm) (hnc hf') (hnc hf)
  -- the triangles `{c, z, f}`, `{c, z, f'}` make `f`, `f'` poles of `c`
  obtain ⟨l₁, h₁⟩ := F.exists_pLab (isFace_pair hK (Or.inl hcf.le)) (mem_insert _ _)
    (mem_insert_of_mem _ rfl) hcf.ne
  obtain ⟨l₂, h₂⟩ := F.exists_pLab (isFace_pair hK (Or.inl hcf'.le)) (mem_insert _ _)
    (mem_insert_of_mem _ rfl) hcf'.ne
  have t₁ := tri' hc.symm (isFace_triple hK (Or.inr hzc.le) (Or.inl hzf.le) (Or.inl hcf.le))
    hcf.ne' hzf.ne' h₁ hf (Or.inr hl)
  have t₂ := tri' hc.symm (isFace_triple hK (Or.inr hzc.le) (Or.inl hzf'.le) (Or.inl hcf'.le))
    hcf'.ne' hzf'.ne' h₂ hf' (Or.inr hl)
  obtain ⟨D, hD, hfD, hf'D⟩ := (ih c hzc).2 hcf hcf' hff' (t₁.1 ▸ h₁) (t₂.1 ▸ h₂)
    (t₁.2.trans (hor.trans t₂.2.symm))
  rcases hall' D hD with h | h
  · exact hfD h
  · exact hf'D h

end Framing

end Covering

/-! ### The top step of a closed cell -/

section TopStep

variable {X : Type u} [PartialOrder X] [Finite X] {K : OrdComplex X} {n : ℕ} {F : Framing K n}
  (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ)

omit [Finite X] in
include hK in
lemma isFace_induce_iff (S : Set X) (σ : Set S) :
    (K.induce S).IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ := by
  rw [OrdComplex.isFace_induce, hK, image_nonempty, isChain_image_val_iff]

namespace Framing

include hK in
/-- **The top step of a combinatorially flat closed cell** `Ici z` (DD Prop 3.12): the framed contraction
of its top label `k` gives `F.TopStep z k`. -/
theorem exists_topStep {z : X} {r : ℕ} (hP : ChainPseudomanifold (Ioi z) r)
    (hC : IsCombFlat (F.induce (Ici z))) (hne : (Ioi z).Nonempty) : ∃ k, F.TopStep z k := by
  obtain ⟨c₀, hc₀⟩ := hne
  let z' : Ici z := ⟨z, mem_Ici.2 le_rfl⟩
  cases hC with
  | point _ hs _ => exact absurd (congrArg Subtype.val (hs.elim z' ⟨c₀, hc₀.le⟩)) hc₀.ne
  | step _ G q k htop hkq hGk _ hfe hfu =>
  obtain ⟨h, hL⟩ := hkq.isLinearStep htop.1 hGk hfe hfu
  have hlabS : ∀ ⦃a b : Ici z⦄ (hab : (K.induce (Ici z)).IsSimplex ![a, b]),
      (F.induce (Ici z)).lab hab = k ↔ q a = q b := by
    intro a b hab
    refine ⟨fun e => by_contra fun hne => ?_, fun e => hkq.lab_eq_of_eq hab e⟩
    have h' := OrdComplex.isSimplex_pair_image hkq.isMap.1 hab hne
    have := hGk h'
    rw [hkq.isMap.lab_eq hab h', e] at this
    exact lt_irrefl _ this
  have hlab : ∀ ⦃a b : Ici z⦄ (hab : K.IsSimplex ![a.1, b.1]), F.lab hab = k ↔ q a = q b :=
    fun a b hab => by
      rw [← F.lab_induce _ (OrdComplex.isSimplex_induce_pair.2 hab) hab]; exact hlabS _
  have hpl : ∀ ⦃a b : Ici z⦄, F.PLab a.1 b.1 k → q a = q b ∧ a ≠ b := by
    rintro a b (⟨hab, e⟩ | ⟨hab, e⟩)
    · exact ⟨(hlab hab).1 e, fun h => K.ne_of_isSimplex_pair hab (congrArg Subtype.val h)⟩
    · exact ⟨((hlab hab).1 e).symm,
        fun h => K.ne_of_isSimplex_pair hab (congrArg Subtype.val h.symm)⟩
  have hpl' : ∀ ⦃a b : Ici z⦄, K.IsFace {a.1, b.1} → a ≠ b → q a = q b → F.PLab a.1 b.1 k := by
    intro a b hf hab e
    rcases K.isSimplex_pair_of_isFace hf (fun h => hab (Subtype.ext h)) with h' | h'
    · exact Or.inl ⟨h', (hlab h').2 e⟩
    · exact Or.inr ⟨h', (hlab h').2 e.symm⟩
  have hK' := isFace_induce_iff hK (Ici z)
  have hx₀ : ∀ y : Ici z, z' ≤ y := fun y => y.2
  have hP' : ChainPseudomanifold (Ioi z') r := hP.preimage_val Ioi_subset_Ici_self
  have himg : ∀ {D : Set X}, D ⊆ Ici z → Subtype.val '' (Subtype.val ⁻¹' D : Set (Ici z)) = D :=
    fun hD => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hD]
  obtain hinj | ⟨a, b, ha, hb, hha, hhb⟩ := hL.injective_or_spacer hK' hx₀ hP'
  · exfalso
    obtain ⟨-, a, b, hab, e⟩ := htop
    exact OrdComplex.ne_of_isSimplex_pair _ hab (hinj ((hlabS hab).1 e))
  have haz : a ≠ z' := fun e => by rw [e] at hha; omega
  have hsa : K.IsSimplex ![a.1, z] := OrdComplex.isSimplex_induce_pair.1 ((hL.edge ha).2 hha)
  have hsb : K.IsSimplex ![z, b.1] := OrdComplex.isSimplex_induce_pair.1 ((hL.edge hb.symm).2 hhb)
  refine ⟨k, fun a b hab ha hb => ?_, ⟨a.1, b.1, lt_of_le_of_ne a.2 fun e => haz (Subtype.ext e.symm),
    lt_of_le_of_ne b.2 fun e => (show b ≠ z' from fun e => by rw [e] at hhb; omega)
      (Subtype.ext e.symm), fun e => ?_, Or.inr ⟨hsa, (hlab hsa).2 ha⟩,
    Or.inl ⟨hsb, (hlab hsb).2 hb.symm⟩, fun hi => K.not_isSimplex_pair_swap hsb (hi.1 hsa),
    fun w hw hzw => ?_⟩, fun D hD => ?_, fun σ hσ hch a b c d ha hb hc hd hab hcd => ?_⟩
  · have := htop.1 ((OrdComplex.isSimplex_induce_pair (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)).2 hab)
    rwa [F.lab_induce _ _ hab] at this
  · have : a = b := Subtype.ext e
    rw [this] at hha; omega
  · let w' : Ici z := ⟨w, hw⟩
    obtain ⟨e, hne⟩ := hpl (a := z') (b := w') hzw
    rcases IsLinearStep.fibre_bot hK' hx₀ hL e.symm hne.symm with d | d
    · exact Or.inr (congrArg Subtype.val (hL.inj (e.symm.trans hb.symm) (by omega)))
    · exact Or.inl (congrArg Subtype.val (hL.inj (e.symm.trans ha.symm) (by omega)))
  · have hn : (Subtype.val ⁻¹' D : Set (Ici z)).ncard = r + 1 := by
      rw [← ncard_image_of_injective _ Subtype.val_injective, himg hD.1, hD.ncard_eq hP]
    have hf : (K.induce (Ici z)).IsFace (Subtype.val ⁻¹' D) :=
      OrdComplex.isFace_induce.2 (by rw [himg hD.1]; exact (hK D).2 ⟨⟨z, hD.bot_mem⟩, hD.2.1⟩)
    obtain ⟨c, hc, d, hd, hcd, e⟩ := IsLinearStep.facet_spacer hK' hx₀ hP' hL ha haz hf hn
    exact ⟨c.1, hc, d.1, hd, hpl' ((hK _).2 ⟨insert_nonempty _ _,
      hD.2.1.mono (insert_subset hc (singleton_subset_iff.2 hd))⟩) hcd e⟩
  · let a' : Ici z := ⟨a, hσ ha⟩
    let b' : Ici z := ⟨b, hσ hb⟩
    let c' : Ici z := ⟨c, hσ hc⟩
    let d' : Ici z := ⟨d, hσ hd⟩
    have hf : (K.induce (Ici z)).IsFace (Subtype.val ⁻¹' σ) :=
      OrdComplex.isFace_induce.2 (by rw [himg hσ]; exact (hK σ).2 ⟨⟨a, ha⟩, hch⟩)
    obtain ⟨e₁, n₁⟩ := hpl (a := a') (b := b') hab
    obtain ⟨e₂, n₂⟩ := hpl (a := c') (b := d') hcd
    have e := hL.two hf (a := a') (b := b') (c := c') (d := d') ha hb hc hd n₁ n₂ e₁ e₂
    by_contra hne
    push Not at hne
    exact hL.not_three hf (a := a') (b := b') (c := c') ha hb hc n₁
      (fun h => hne.2 (congrArg Subtype.val h).symm) (fun h => hne.1 (congrArg Subtype.val h).symm)
      e₁ (e₁.symm.trans e)

end Framing

end TopStep

/-! ### Framed regular cell complexes -/

namespace FrCellComplex

variable {n : ℕ} (C : FrCellComplex.{u} n)

/-- Every closed cell of a framed regular cell complex that is not a point has a top step. -/
theorem exists_topStep (z : C.X) (hz : (Ioi z).Nonempty) : ∃ k, C.F.TopStep z k := by
  obtain ⟨r, hr⟩ := C.plCellular.chainPseudomanifold z
  exact Framing.exists_topStep (fun σ => C.isFace_iff σ) hr (C.cell z) hz

/-- **The central bounds of a framed regular cell are facets** (DD Lemma 3.16, first half): if
`k` bounds the labels of the closed cell `Ici z` and `c ≥ z` is joined to `z` by a `k`-vector,
then `c` covers `z`. -/
theorem covBy_of_pLab {z c : C.X} {k : Fin n}
    (hk : ∀ ⦃a b : C.X⦄ (h : C.K.IsSimplex ![a, b]), z ≤ a → z ≤ b → C.F.lab h ≤ k)
    (hzc : z ≤ c) (hc : C.F.PLab z c k) : z ⋖ c := by
  obtain ⟨k', hT⟩ := C.exists_topStep z ⟨c, lt_of_le_of_ne hzc hc.ne⟩
  obtain ⟨c₁, -, hz₁, -, -, hc₁, -⟩ := hT.bounds
  have : k = k' := le_antisymm (hT.le_of_pLab hc le_rfl hzc) (by
    rcases hc₁ with ⟨h, e⟩ | ⟨h, e⟩
    · exact e ▸ hk h le_rfl hz₁.le
    · exact e ▸ hk h hz₁.le le_rfl)
  subst this
  exact (Framing.covBy_and_noPoles (fun σ => C.isFace_iff σ) C.plCellular.chainPseudomanifold
    C.exists_topStep z).1 k hT c hzc hc

/-- **Framed regular cells are sections or spacers, with central bounds** (DD Prop 3.12 and Lemma 3.16)
for a combinatorially flat framed regular cell `C` with bottom `x₀`: the top step `p` of an integral
proframing collapses exactly the vectors of top label, and either it is injective, or the fibre
over `p x₀` has elements `x₀⁻` one step below and `x₀⁺` one step above `x₀`; these are facets of
`x₀`, the faces of `x₀⁻` are exactly the fibre minima and the faces of `x₀⁺` exactly the fibre
maxima. -/
theorem injective_or_central {n : ℕ} (C : FrCellComplex.{u} (n + 1)) (hC : C.IsCombFlat)
    {x₀ : C.X} (hx₀ : ∀ y, x₀ ≤ y) :
    ∃ (W : Type u) (L : OrdComplex W) (p : C.X → W) (h : C.X → ℕ), IsLinearStep C.K L p h ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) ∧
      (Function.Injective p ∨
        ∃ a b, p a = p x₀ ∧ p b = p x₀ ∧ h x₀ = h a + 1 ∧ h b = h x₀ + 1 ∧ x₀ ⋖ a ∧ x₀ ⋖ b ∧
          (∀ m, (∀ c, p c = p m → h m ≤ h c) ↔ a ≤ m) ∧
          (∀ m, (∀ c, p c = p m → h c ≤ h m) ↔ b ≤ m)) := by
  obtain ⟨W, L, p, h, hL, hlab, H⟩ := C.injective_or_spacer hC hx₀
  refine ⟨W, L, p, h, hL, hlab, H.imp id fun ⟨a, b, ha, hb, hha, hhb⟩ => ?_⟩
  obtain ⟨r, hr⟩ := C.plCellular.chainPseudomanifold x₀
  have hK := fun σ => C.isFace_iff σ
  have hsa : C.K.IsSimplex ![a, x₀] := (hL.edge ha).2 hha
  have hsb : C.K.IsSimplex ![x₀, b] := (hL.edge hb.symm).2 hhb
  have hca : x₀ ⋖ a := C.covBy_of_pLab (k := Fin.last n) (fun _ _ _ _ _ => Fin.le_last _)
    (hx₀ a) (Or.inr ⟨hsa, (hlab hsa).2 ha⟩)
  have hcb : x₀ ⋖ b := C.covBy_of_pLab (k := Fin.last n) (fun _ _ _ _ _ => Fin.le_last _)
    (hx₀ b) (Or.inl ⟨hsb, (hlab hsb).2 hb.symm⟩)
  exact ⟨a, b, ha, hb, hha, hhb, hca, hcb,
    fun m => ⟨hL.le_of_fibreMin hK hx₀ hr ha hha hca, fun hm c hc =>
      hL.fibreMin_of_le hK hx₀ hr ha hha hm hc⟩,
    fun m => ⟨hL.le_of_fibreMax hK hx₀ hr hb hhb hcb, fun hm c hc =>
      hL.fibreMax_of_le hK hx₀ hr hb hhb hm hc⟩⟩

end FrCellComplex

end FCT.Geometry
