module

public import FCT.Truss.BundleOps
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The scaffold order of sections and spacers (truss induction)

For a 1-truss bundle `p` over the simplex `[m] = Fin (m + 1)`, a *section* is a monotone map
`[m] → E` over the identity (DD Def 2.2.20, base-surjective by DD's convention).  Its *scaffold
norm* is the sum of the frame heights of its elements (DD Def 2.2.27).  This file proves
DD Lemma 2.2.29: the scaffold norm is a bijection from sections onto `[0, ‖top‖]`.

The native proof differs from DD's in its organisation.

* Sections are pointwise frame-comparable (`Section.fLE_total`): two sections crossing between
  two base points would violate bimonotonicity of the arrow fibre.  So the norm is injective
  (`Section.norm_injective`) and the scaffold order is the pointwise frame order
  (`Section.norm_le_norm_iff`).
* The bottom and top sections are the fibrewise frame ends (`Bundle.botSection`,
  `Bundle.topSection`), sections because bordisms relate endpoints (DD Obs 2.1.50, BD3).
* Every non-top section has a successor of norm one more (`Section.exists_succ`), obtained by
  moving one element one step up its fibre, at the last regular or the first singular index.
  This is DD's successor construction, with the suspension replaced by the two boundary cases
  (all elements regular, all singular); the bimonotonicity arguments are
  `IsBordism.exists_fLT_right`, `exists_fLT_left`, `rel_succ_left_of_max`,
  `rel_succ_right_of_max` and `rel_succ_or`.

## Main declarations

* `Bundle.Section`, `Section.norm`, `Bundle.hght`.
* **`Section.range_norm`**: the image of the norm is `Set.Iic (topSection p).norm`;
  `Section.norm_botSection`: the bottom section has norm `0`.
* **`Bundle.scaffoldEquiv`**: sections are in bijection with `Fin ((topSection p).norm + 1)`,
  by the norm.
* `Bundle.Spacer` (DD Def 2.2.21): a strictly monotone `(m + 1)`-simplex projecting onto a
  degeneracy `Fin.predAbove j`; its faces `faceCast = d_j L` and `faceSucc = d_{j+1} L`, its
  lower and upper boundary sections `Spacer.lower`, `Spacer.upper` (DD Constr 2.2.31), with
  `Spacer.lower_isSucc_upper` (DD Rmk 2.2.32).
* **`Spacer.range_norm`, `Spacer.norm_injective`, `Bundle.spacerEquiv : p.Spacer ≃ Fin ‖top‖`**
  (DD Lemma 2.2.35): `Spacer.norm L = ‖∂₋ L‖` is DD's spacer norm minus `1/2`.  A spacer is
  recovered from its two faces (`Spacer.val_eq`), and every successor step bounds a spacer
  (`Spacer.ofFaces`, `Spacer.exists_lower_eq`).
-/

@[expose] public section

namespace FCT.Truss

open Finset

universe u v

/-! ### Bimonotonicity at a successor step -/

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

/-- If `a` has a singular frame-larger element and `R a b` with `b` regular, then `b` is not
frame-last. -/
theorem exists_fLT_right (h : IsBordism X Y R) {a c : T} {b : S} (hab : R a b)
    (hac : X.FLT a c) (hc : X.dim c = 0) (hb : Y.dim b = 1) : ∃ b', Y.FLT b b' := by
  obtain ⟨σ, hσ, hcσ⟩ := h.sing_exists c hc
  rcases Y.fLT_or_fLE b σ with h' | h'
  · exact ⟨σ, h'⟩
  · rcases eq_or_ne σ b with rfl | hne
    · exact absurd (hσ.symm.trans hb) (by decide)
    · exact (h.bimono hac (Y.fLT_of_fLE_of_ne h' hne) hab hcσ).elim

/-- If `b` has a regular frame-larger element and `R a b` with `a` singular, then `a` is not
frame-last. -/
theorem exists_fLT_left (h : IsBordism X Y R) {a : T} {b r : S} (hab : R a b)
    (hbr : Y.FLT b r) (hr : Y.dim r = 1) (ha : X.dim a = 0) : ∃ a', X.FLT a a' := by
  obtain ⟨ρ, hρ, hρr⟩ := h.reg_exists r hr
  rcases X.fLT_or_fLE a ρ with h' | h'
  · exact ⟨ρ, h'⟩
  · rcases eq_or_ne ρ a with rfl | hne
    · exact absurd (hρ.symm.trans ha) (by decide)
    · exact (h.bimono (X.fLT_of_fLE_of_ne h' hne) hbr hρr hab).elim

/-- Moving `a` up to a singular `c` keeps the relation with a frame-last `b`. -/
theorem rel_succ_left_of_max (h : IsBordism X Y R) {a c : T} {b : S} (hab : R a b)
    (hac : X.FLT a c) (hc : X.dim c = 0) (hb : ∀ y, Y.FLE y b) : R c b := by
  obtain ⟨σ, -, hcσ⟩ := h.sing_exists c hc
  rcases eq_or_ne σ b with rfl | hne
  · exact hcσ
  · exact (h.bimono hac (Y.fLT_of_fLE_of_ne (hb σ) hne) hab hcσ).elim

/-- Moving `b` up to a regular `r` keeps the relation with a frame-last `a`. -/
theorem rel_succ_right_of_max (h : IsBordism X Y R) {a : T} {b r : S} (hab : R a b)
    (hbr : Y.FLT b r) (hr : Y.dim r = 1) (ha : ∀ x, X.FLE x a) : R a r := by
  obtain ⟨ρ, -, hρr⟩ := h.reg_exists r hr
  rcases eq_or_ne ρ a with rfl | hne
  · exact hρr
  · exact (h.bimono (X.fLT_of_fLE_of_ne (ha ρ) hne) hbr hρr hab).elim

/-- **The successor step** (DD proof of Lemma 2.2.29): if `a` and `b` both have frame successors
`c` (singular) and `r` (regular), then `R c b` or `R a r`. -/
theorem rel_succ_or (h : IsBordism X Y R) {a c : T} {b r : S} (hab : R a b)
    (hac : X.FCov a c) (hc : X.dim c = 0) (hbr : Y.FCov b r) (hr : Y.dim r = 1) :
    R c b ∨ R a r := by
  obtain ⟨σ, hσ, hcσ⟩ := h.sing_exists c hc
  obtain ⟨ρ, hρ, hρr⟩ := h.reg_exists r hr
  rcases eq_or_ne σ b with rfl | hσb
  · exact Or.inl hcσ
  rcases eq_or_ne ρ a with rfl | hρa
  · exact Or.inr hρr
  exfalso
  rcases Y.fLT_or_fLE b σ with hbσ | hσb'
  · rcases X.fLT_or_fLE a ρ with haρ | hρa'
    · have h₁ : X.FLT c ρ := X.fLT_of_fLE_of_ne (X.fLE_of_fCov_of_fLT hac haρ) fun e => by
        subst e; exact absurd (hc.symm.trans hρ) (by decide)
      have h₂ : Y.FLT r σ := Y.fLT_of_fLE_of_ne (Y.fLE_of_fCov_of_fLT hbr hbσ) fun e => by
        subst e; exact absurd (hr.symm.trans hσ) (by decide)
      exact h.bimono h₁ h₂ hcσ hρr
    · exact h.bimono (X.fLT_of_fLE_of_ne hρa' hρa) (Y.fLT_of_fCov hbr) hρr hab
  · exact h.bimono (X.fLT_of_fCov hac) (Y.fLT_of_fLE_of_ne hσb' hσb) hab hcσ

end IsBordism

/-! ### Frame heights -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- The **frame height** of an element: its position in the frame order, from `0`. -/
noncomputable def hght (a : T) : ℕ := (X.pos (X.toFr a)).val

variable {X}

lemma hght_lt_hght {a b : T} (h : X.FLT a b) : X.hght a < X.hght b :=
  Fin.lt_def.1 ((X.pos.lt_iff_lt).2 h)

lemma hght_le_hght {a b : T} (h : X.FLE a b) : X.hght a ≤ X.hght b :=
  Fin.le_def.1 ((X.pos.le_iff_le).2 h)

lemma hght_succ {a c : T} (h : X.FCov a c) : X.hght c = X.hght a + 1 := by
  have hcov : X.pos (X.toFr a) ⋖ X.pos (X.toFr c) := (apply_covBy_apply_iff X.pos).2 h
  have hlt := Fin.lt_def.1 hcov.1
  unfold hght
  by_contra hne
  have hk : (X.pos (X.toFr a)).val + 1 < X.card := by have := (X.pos (X.toFr c)).2; omega
  exact hcov.2 (c := ⟨(X.pos (X.toFr a)).val + 1, hk⟩) (Fin.lt_def.2 (by simp))
    (Fin.lt_def.2 (by simp; omega))

lemma hght_eq_zero {a : T} (h : ∀ t, X.FLE a t) : X.hght a = 0 := by
  have := hght_le_hght (h (X.toFr.symm (X.pos.symm ⟨0, X.card_pos⟩)))
  simpa [hght] using this

end OneTrussStr

/-! ### Sections -/

namespace Bundle

variable {m : ℕ} {E : Type u} [PartialOrder E] (p : Bundle (Fin (m + 1)) E)

/-- A **section** of a 1-truss bundle over the simplex `[m]` (DD Def 2.2.20, base-surjective): a
monotone map `[m] → E` over the identity. -/
@[ext] structure Section where
  /-- The underlying simplex. -/
  val : Fin (m + 1) → E
  proj_val : ∀ i, p.proj (val i) = i
  mono : Monotone val

/-- The frame height of an element over `i`, in its fibre. -/
noncomputable def hght (i : Fin (m + 1)) (a : {e : E // p.proj e = i}) : ℕ := (p.fibre i).hght a

/-- The **top section**: the frame-last element of each fibre (DD Constr 2.2.28). -/
noncomputable def topSection : p.Section where
  val i := (p.fibre i).exists_fMax.choose.1
  proj_val i := (p.fibre i).exists_fMax.choose.2
  mono _ _ hij :=
    (p.arrow hij).rel_last (p.fibre _).exists_fMax.choose_spec (p.fibre _).exists_fMax.choose_spec

/-- The **bottom section**: the frame-first element of each fibre (DD Constr 2.2.28). -/
noncomputable def botSection : p.Section where
  val i := (p.fibre i).exists_fMin.choose.1
  proj_val i := (p.fibre i).exists_fMin.choose.2
  mono _ _ hij :=
    (p.arrow hij).rel_first (p.fibre _).exists_fMin.choose_spec (p.fibre _).exists_fMin.choose_spec

namespace Section

variable {p}

/-- The element of a section over `i`, in its fibre. -/
def pt (K : p.Section) (i : Fin (m + 1)) : {e : E // p.proj e = i} := ⟨K.val i, K.proj_val i⟩

/-- The **scaffold norm** (DD Def 2.2.27): the sum of the frame heights. -/
noncomputable def norm (K : p.Section) : ℕ := ∑ i, p.hght i (K.pt i)

/-- The pointwise frame order of sections. -/
def FLE (K K' : p.Section) : Prop := ∀ i, (p.fibre i).FLE (K.pt i) (K'.pt i)

lemma pt_le_pt (K : p.Section) {i j : Fin (m + 1)} (h : i ≤ j) : (K.pt i).1 ≤ (K.pt j).1 :=
  K.mono h

/-- **Sections are pointwise frame-comparable**: two sections crossing between two base points
would violate bimonotonicity. -/
theorem fLE_total (K K' : p.Section) : K.FLE K' ∨ K'.FLE K := by
  by_contra hc
  simp only [FLE, not_or, not_forall] at hc
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
  have hi' := ((p.fibre i).fLT_or_fLE (K'.pt i) (K.pt i)).resolve_right hi
  have hj' := ((p.fibre j).fLT_or_fLE (K.pt j) (K'.pt j)).resolve_right hj
  rcases le_total i j with hij | hji
  · exact (p.arrow hij).bimono hi' hj' (K'.mono hij) (K.mono hij)
  · exact (p.arrow hji).bimono hj' hi' (K.mono hji) (K'.mono hji)

lemma norm_le_norm_of_fLE {K K' : p.Section} (h : K.FLE K') : K.norm ≤ K'.norm :=
  sum_le_sum fun i _ => OneTrussStr.hght_le_hght (h i)

lemma norm_lt_norm_of_fLE {K K' : p.Section} (h : K.FLE K') (hne : K ≠ K') :
    K.norm < K'.norm := by
  obtain ⟨i, hi⟩ : ∃ i, K.val i ≠ K'.val i := by
    by_contra hc
    push Not at hc
    exact hne (Section.ext (funext hc))
  exact sum_lt_sum (fun j _ => OneTrussStr.hght_le_hght (h j))
    ⟨i, mem_univ _, OneTrussStr.hght_lt_hght
      ((p.fibre i).fLT_of_fLE_of_ne (h i) fun e => hi (congrArg Subtype.val e))⟩

/-- **The scaffold norm is injective** (DD Lemma 2.2.29). -/
theorem norm_injective : Function.Injective (norm (p := p)) := by
  intro K K' h
  by_contra hne
  rcases fLE_total K K' with h' | h'
  · exact (norm_lt_norm_of_fLE h' hne).ne h
  · exact (norm_lt_norm_of_fLE h' (Ne.symm hne)).ne h.symm

/-- **The scaffold order is the pointwise frame order.** -/
theorem norm_le_norm_iff {K K' : p.Section} : K.norm ≤ K'.norm ↔ K.FLE K' := by
  refine ⟨fun h => ?_, norm_le_norm_of_fLE⟩
  rcases fLE_total K K' with h' | h'
  · exact h'
  · rcases eq_or_ne K' K with rfl | hne
    · exact h'
    · exact absurd h (not_le.2 (norm_lt_norm_of_fLE h' hne))

lemma fLE_topSection (K : p.Section) : K.FLE p.topSection :=
  fun i => (p.fibre i).exists_fMax.choose_spec (K.pt i)

lemma botSection_fLE (K : p.Section) : p.botSection.FLE K :=
  fun i => (p.fibre i).exists_fMin.choose_spec (K.pt i)

lemma norm_le_topSection (K : p.Section) : K.norm ≤ p.topSection.norm :=
  norm_le_norm_of_fLE K.fLE_topSection

/-- The bottom section has norm `0`. -/
@[simp] theorem norm_botSection : p.botSection.norm = 0 :=
  sum_eq_zero fun i _ => OneTrussStr.hght_eq_zero (p.fibre i).exists_fMin.choose_spec

/-! ### Successors -/

/-- `K'` is obtained from `K` by moving one element one step up its fibre. -/
def IsSucc (K K' : p.Section) : Prop :=
  ∃ i, (∀ j, j ≠ i → K'.val j = K.val j) ∧ (p.fibre i).FCov (K.pt i) (K'.pt i)

/-- A one-step move raises the norm by one. -/
lemma IsSucc.norm_eq {K K' : p.Section} (h : K.IsSucc K') : K'.norm = K.norm + 1 := by
  obtain ⟨i, hoff, hc⟩ := h
  unfold norm
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have h₂ : ∀ j ∈ univ.erase i, p.hght j (K'.pt j) = p.hght j (K.pt j) := by
    intro j hj
    have : K'.pt j = K.pt j := Subtype.ext (hoff j (ne_of_mem_erase hj))
    rw [this]
  rw [sum_congr rfl h₂, hght, hght, OneTrussStr.hght_succ hc]
  omega

/-- Replace the element over `i` by `c`. -/
def update (K : p.Section) (i : Fin (m + 1)) (c : {e : E // p.proj e = i})
    (hl : ∀ j, j < i → K.val j ≤ c.1) (hr : ∀ j, i < j → c.1 ≤ K.val j) : p.Section where
  val := Function.update K.val i c.1
  proj_val j := by
    rcases eq_or_ne j i with rfl | h
    · simp [c.2]
    · simp [Function.update_of_ne h, K.proj_val]
  mono j k hjk := by
    rcases eq_or_ne j i with rfl | hj <;> rcases eq_or_ne k j with rfl | hk
    · exact le_rfl
    · rw [Function.update_self, Function.update_of_ne hk]
      exact hr k (lt_of_le_of_ne hjk (Ne.symm hk))
    · exact le_rfl
    · rcases eq_or_ne k i with rfl | hk'
      · rw [Function.update_self, Function.update_of_ne hj]
        exact hl j (lt_of_le_of_ne hjk hj)
      · rw [Function.update_of_ne hj, Function.update_of_ne hk']
        exact K.mono hjk

lemma isSucc_update (K : p.Section) {i : Fin (m + 1)} {c : {e : E // p.proj e = i}} (hl hr)
    (hc : (p.fibre i).FCov (K.pt i) c) : K.IsSucc (K.update i c hl hr) := by
  refine ⟨i, fun j hj => by simp [update, Function.update_of_ne hj], ?_⟩
  have h₁ : (K.update i c hl hr).pt i = c := Subtype.ext (by simp [pt, update])
  rwa [h₁]

lemma dim_pt (K : p.Section) (i : Fin (m + 1)) : (p.fibre i).dim (K.pt i) = p.dim (K.val i) :=
  (p.dim_coe_fibre (K.pt i)).symm

lemma dim_le_dim (K : p.Section) {i j : Fin (m + 1)} (h : i ≤ j) :
    p.dim (K.val j) ≤ p.dim (K.val i) := by
  rw [← K.dim_pt, ← K.dim_pt]
  exact (p.arrow h).dim_le (K.mono h)

lemma dim_eq_one_of_le (K : p.Section) {i j : Fin (m + 1)} (h : i ≤ j)
    (hj : p.dim (K.val j) = 1) : p.dim (K.val i) = 1 := by
  have := K.dim_le_dim h
  rw [hj] at this
  exact le_antisymm (Fin.le_last _) this

lemma dim_eq_zero_of_le (K : p.Section) {i j : Fin (m + 1)} (h : i ≤ j)
    (hi : p.dim (K.val i) = 0) : p.dim (K.val j) = 0 := by
  have := K.dim_le_dim h
  rw [hi] at this
  exact Fin.le_zero_iff.1 this

/-- Moving a regular element one step up its fibre gives a successor, provided the new singular
element lies below the rest of the section. -/
lemma exists_succ_of_reg (K : p.Section) {i : Fin (m + 1)} {c : {e : E // p.proj e = i}}
    (hc : (p.fibre i).FCov (K.pt i) c) (hi : p.dim (K.val i) = 1)
    (hr : ∀ j, i < j → c.1 ≤ K.val j) : ∃ K' : p.Section, K.IsSucc K' := by
  have hlt : K.pt i < c := (p.fibre i).lt_of_fAdj_of_dim_eq_one (Or.inl hc) ((K.dim_pt i).trans hi)
  exact ⟨K.update i c (fun j hj => (K.mono hj.le).trans hlt.le) hr, K.isSucc_update _ _ hc⟩

/-- Moving a singular element one step up its fibre gives a successor, provided the new regular
element lies above the rest of the section. -/
lemma exists_succ_of_sing (K : p.Section) {i : Fin (m + 1)} {r : {e : E // p.proj e = i}}
    (hc : (p.fibre i).FCov (K.pt i) r) (hi : p.dim (K.val i) = 0)
    (hl : ∀ j, j < i → K.val j ≤ r.1) : ∃ K' : p.Section, K.IsSucc K' := by
  have hr : (p.fibre i).dim r = 1 := by
    have := (p.fibre i).dim_ne_of_fAdj (Or.inl hc)
    rw [K.dim_pt, hi] at this
    exact OneTrussStr.dim_eq_one_of_ne_zero (Ne.symm this)
  have hlt : r < K.pt i := (p.fibre i).lt_of_fAdj_of_dim_eq_one (Or.inr hc) hr
  exact ⟨K.update i r hl (fun j hj => (show r.1 ≤ (K.pt i).1 from hlt.le).trans (K.mono hj.le)),
    K.isSucc_update _ _ hc⟩

lemma dim_succ_of_reg (K : p.Section) {i : Fin (m + 1)} {c : {e : E // p.proj e = i}}
    (hc : (p.fibre i).FCov (K.pt i) c) (hi : p.dim (K.val i) = 1) : (p.fibre i).dim c = 0 := by
  have := (p.fibre i).dim_ne_of_fAdj (Or.inl hc)
  rw [K.dim_pt, hi] at this
  rcases OneTrussStr.fin2_eq_zero_or_one ((p.fibre i).dim c) with h | h
  · exact h
  · exact absurd h.symm this

lemma dim_succ_of_sing (K : p.Section) {i : Fin (m + 1)} {c : {e : E // p.proj e = i}}
    (hc : (p.fibre i).FCov (K.pt i) c) (hi : p.dim (K.val i) = 0) : (p.fibre i).dim c = 1 := by
  have := (p.fibre i).dim_ne_of_fAdj (Or.inl hc)
  rw [K.dim_pt, hi] at this
  exact OneTrussStr.dim_eq_one_of_ne_zero (Ne.symm this)

/-- **Successor sections** (DD proof of Lemma 2.2.29): every section other than the top one has a
section of norm one more. -/
theorem exists_isSucc (K : p.Section) (hK : K ≠ p.topSection) :
    ∃ K' : p.Section, K.IsSucc K' := by
  -- some element is not frame-last
  obtain ⟨l, b, hl⟩ : ∃ l b, (p.fibre l).FLT (K.pt l) b := by
    by_contra hc
    push Not at hc
    refine hK (Section.ext (funext fun i => ?_))
    have h₁ := K.fLE_topSection i
    have h₂ := (p.fibre i).exists_fMax.choose_spec (K.pt i)
    by_contra hne
    exact hc i _ ((p.fibre i).fLT_of_fLE_of_ne h₁ fun e => hne (congrArg Subtype.val e))
  -- frame successors exist below frame-larger elements
  have succ_of : ∀ {i} {b}, (p.fibre i).FLT (K.pt i) b →
      ∃ c, (p.fibre i).FCov (K.pt i) c := fun h => by
    obtain ⟨c, hc, -⟩ := (p.fibre _).exists_fCov_of_fLT h
    exact ⟨c, hc⟩
  -- a regular element with a successor propagates a successor up to any later regular element
  have prop_reg : ∀ {i j}, i ≤ j → p.dim (K.val i) = 1 → p.dim (K.val j) = 1 →
      (∃ b, (p.fibre i).FLT (K.pt i) b) → ∃ b, (p.fibre j).FLT (K.pt j) b := by
    intro i j hij hi hj ⟨b, hb⟩
    obtain ⟨c, hc⟩ := succ_of hb
    exact (p.arrow hij).exists_fLT_right (K.pt_le_pt hij) ((p.fibre i).fLT_of_fCov hc)
      (K.dim_succ_of_reg hc hi) ((K.dim_pt j).trans hj)
  have prop_sing : ∀ {i j}, i ≤ j → p.dim (K.val i) = 0 → p.dim (K.val j) = 0 →
      (∃ b, (p.fibre j).FLT (K.pt j) b) → ∃ b, (p.fibre i).FLT (K.pt i) b := by
    intro i j hij hi hj ⟨b, hb⟩
    obtain ⟨c, hc⟩ := succ_of hb
    exact (p.arrow hij).exists_fLT_left (K.pt_le_pt hij) ((p.fibre j).fLT_of_fCov hc)
      (K.dim_succ_of_sing hc hj) ((K.dim_pt i).trans hi)
  have dim01 : ∀ i, p.dim (K.val i) = 0 ∨ p.dim (K.val i) = 1 := fun i =>
    OneTrussStr.fin2_eq_zero_or_one _
  by_cases hall : ∀ i, p.dim (K.val i) = 1
  · -- all regular: move the last element
    obtain ⟨b', hb'⟩ := prop_reg (Fin.le_last l) (hall l) (hall _) ⟨b, hl⟩
    obtain ⟨c, hc⟩ := succ_of hb'
    exact K.exists_succ_of_reg hc (hall _) fun j hj => absurd hj (not_lt.2 (Fin.le_last j))
  by_cases hnone : ∀ i, p.dim (K.val i) = 0
  · -- all singular: move the first element
    obtain ⟨b', hb'⟩ := prop_sing (Fin.zero_le l) (hnone 0) (hnone l) ⟨b, hl⟩
    obtain ⟨c, hc⟩ := succ_of hb'
    exact K.exists_succ_of_sing hc (hnone 0) fun j hj => absurd hj (not_lt.2 (Fin.zero_le j))
  -- a transition: the last regular index `i₀` is followed by a singular one
  push Not at hall hnone
  obtain ⟨j₀, hj₀⟩ := hall
  obtain ⟨i₁, hi₁⟩ := hnone
  have hi₁' : p.dim (K.val i₁) = 1 := (dim01 i₁).resolve_left hi₁
  have hj₀' : p.dim (K.val j₀) = 0 := (dim01 j₀).resolve_right hj₀
  classical
  let S := univ.filter fun i => p.dim (K.val i) = 1
  have hS : S.Nonempty := ⟨i₁, by simp [S, hi₁']⟩
  set i₀ := S.max' hS with hi₀def
  have hi₀ : p.dim (K.val i₀) = 1 := by simpa [S] using S.max'_mem hS
  have hmax : ∀ j, i₀ < j → p.dim (K.val j) = 0 := fun j hj =>
    (dim01 j).resolve_right fun h => absurd (S.le_max' j (by simp [S, h])) (not_le.2 hj)
  have hi₀last : i₀ ≠ Fin.last m := by
    intro e
    have : j₀ ≤ i₀ := e ▸ Fin.le_last j₀
    exact hj₀ (K.dim_eq_one_of_le this hi₀)
  obtain ⟨i, hi⟩ : ∃ i : Fin m, i.castSucc = i₀ := Fin.exists_castSucc_eq.2 hi₀last
  have hsucc : p.dim (K.val i.succ) = 0 := hmax _ (hi ▸ Fin.castSucc_lt_succ)
  have hreg : p.dim (K.val i.castSucc) = 1 := hi ▸ hi₀
  have harr := p.arrow (Fin.castSucc_le_succ i)
  have hab : (K.pt i.castSucc).1 ≤ (K.pt i.succ).1 := K.mono (Fin.castSucc_le_succ i)
  -- the moves at the transition
  have move_reg : ∀ c, (p.fibre _).FCov (K.pt i.castSucc) c → c.1 ≤ K.val i.succ →
      ∃ K' : p.Section, K.IsSucc K' := fun c hc hcb =>
    K.exists_succ_of_reg hc hreg fun j hj =>
      hcb.trans (K.mono (Fin.castSucc_lt_iff_succ_le.1 hj))
  have move_sing : ∀ r, (p.fibre _).FCov (K.pt i.succ) r → K.val i.castSucc ≤ r.1 →
      ∃ K' : p.Section, K.IsSucc K' := fun r hr har =>
    K.exists_succ_of_sing hr hsucc fun j hj => (K.mono (Fin.le_castSucc_iff.2 hj)).trans har
  -- one of the two transition elements has a successor
  have hone : (∃ b, (p.fibre _).FLT (K.pt i.castSucc) b) ∨
      (∃ b, (p.fibre _).FLT (K.pt i.succ) b) := by
    rcases dim01 l with hl0 | hl1
    · right
      refine prop_sing ?_ hsucc hl0 ⟨b, hl⟩
      by_contra hlt
      exact absurd (K.dim_eq_one_of_le (Fin.le_castSucc_iff.2 (not_le.1 hlt)) hreg)
        (by rw [hl0]; decide)
    · left
      refine prop_reg ?_ hl1 hreg ⟨b, hl⟩
      by_contra hlt
      exact absurd (hmax l (hi ▸ not_le.1 hlt)) (by rw [hl1]; decide)
  have hmaxL : (¬ ∃ b, (p.fibre i.castSucc).FLT (K.pt i.castSucc) b) →
      ∀ x, (p.fibre i.castSucc).FLE x (K.pt i.castSucc) := fun h x => by
    push Not at h
    rcases (p.fibre _).fLT_or_fLE (K.pt i.castSucc) x with h' | h'
    · exact absurd h' (h x)
    · exact h'
  have hmaxR : (¬ ∃ b, (p.fibre i.succ).FLT (K.pt i.succ) b) →
      ∀ x, (p.fibre i.succ).FLE x (K.pt i.succ) := fun h x => by
    push Not at h
    rcases (p.fibre _).fLT_or_fLE (K.pt i.succ) x with h' | h'
    · exact absurd h' (h x)
    · exact h'
  by_cases hA : ∃ b, (p.fibre _).FLT (K.pt i.castSucc) b
  · obtain ⟨b₁, hb₁⟩ := hA
    obtain ⟨c, hc⟩ := succ_of hb₁
    have hc0 := K.dim_succ_of_reg hc hreg
    by_cases hB : ∃ b, (p.fibre _).FLT (K.pt i.succ) b
    · obtain ⟨b₂, hb₂⟩ := hB
      obtain ⟨r, hr⟩ := succ_of hb₂
      rcases harr.rel_succ_or hab hc hc0 hr (K.dim_succ_of_sing hr hsucc) with h | h
      · exact move_reg c hc h
      · exact move_sing r hr h
    · exact move_reg c hc (harr.rel_succ_left_of_max hab ((p.fibre _).fLT_of_fCov hc) hc0
        (hmaxR hB))
  · obtain ⟨b₂, hb₂⟩ := hone.resolve_left hA
    obtain ⟨r, hr⟩ := succ_of hb₂
    exact move_sing r hr (harr.rel_succ_right_of_max hab ((p.fibre _).fLT_of_fCov hr)
      (K.dim_succ_of_sing hr hsucc) (hmaxL hA))

/-- **Successor sections** (DD proof of Lemma 2.2.29), in norm form. -/
theorem exists_succ (K : p.Section) (hK : K ≠ p.topSection) :
    ∃ K' : p.Section, K'.norm = K.norm + 1 :=
  (K.exists_isSucc hK).imp fun _ h => h.norm_eq

lemma norm_lt_topSection {K : p.Section} (hK : K ≠ p.topSection) :
    K.norm < p.topSection.norm :=
  norm_lt_norm_of_fLE K.fLE_topSection hK

/-- **Scaffold order of sections** (DD Lemma 2.2.29): the image of the scaffold norm is the
interval `[0, ‖top‖]`. -/
theorem range_norm : Set.range (norm (p := p)) = Set.Iic p.topSection.norm := by
  ext n
  refine ⟨fun ⟨K, hK⟩ => hK ▸ K.norm_le_topSection, fun hn => ?_⟩
  induction n with
  | zero => exact ⟨p.botSection, norm_botSection⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih (Nat.le_of_succ_le hn)
    have hne : K ≠ p.topSection := by
      rintro rfl
      exact absurd hn (by simp [Set.mem_Iic, hK])
    obtain ⟨K', hK'⟩ := K.exists_succ hne
    exact ⟨K', hK' ▸ hK ▸ rfl⟩

/-- The top section is the only section of maximal norm, and the bottom section the only one of
norm `0`. -/
lemma eq_botSection_of_norm_eq_zero {K : p.Section} (h : K.norm = 0) : K = p.botSection :=
  norm_injective (h.trans norm_botSection.symm)

end Section

/-- **The scaffold order** (DD Lemma 2.2.29): the scaffold norm is a bijection from the sections
of a 1-truss bundle over `[m]` onto `{0, …, ‖top‖}`. -/
noncomputable def scaffoldEquiv : p.Section ≃ Fin (p.topSection.norm + 1) :=
  Equiv.ofBijective (fun K => ⟨K.norm, Nat.lt_succ_of_le K.norm_le_topSection⟩) <| by
    refine ⟨fun K K' h => Section.norm_injective (congrArg Fin.val h), fun n => ?_⟩
    obtain ⟨K, hK⟩ : n.val ∈ Set.range (Section.norm (p := p)) := by
      rw [Section.range_norm]; exact Nat.le_of_lt_succ n.2
    exact ⟨K, Fin.ext hK⟩

@[simp] lemma scaffoldEquiv_apply (K : p.Section) : (p.scaffoldEquiv K).val = K.norm := rfl

/-! ### Spacers -/

/-- A **spacer** of a 1-truss bundle over `[m]` (DD Def 2.2.21, base-surjective): a nondegenerate
`(m + 1)`-simplex of `E` whose projection is degenerate.  A base-surjective degenerate monotone
map `[m + 1] → [m]` is a degeneracy `σ_j = Fin.predAbove j`, so the index `j` is recorded. -/
structure Spacer where
  /-- The base point covered twice. -/
  j : Fin (m + 1)
  /-- The underlying simplex. -/
  val : Fin (m + 2) → E
  proj_val : ∀ k, p.proj (val k) = j.predAbove k
  mono : StrictMono val

namespace Section

variable {p}

lemma strictMono (K : p.Section) : StrictMono K.val := fun i j h =>
  lt_of_le_of_ne (K.mono h.le) fun e => h.ne (by rw [← K.proj_val i, ← K.proj_val j, e])

end Section

namespace Spacer

variable {p}

lemma val_succAbove_castSucc (j i : Fin (m + 1)) :
    (j.castSucc.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all

lemma val_succAbove_succ (j i : Fin (m + 1)) :
    (j.succ.succAbove i).val = if i.val ≤ j.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all

lemma val_predAbove (j : Fin (m + 1)) (k : Fin (m + 2)) :
    (j.predAbove k).val = if j.val < k.val then k.val - 1 else k.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

lemma predAbove_succ_succAbove (j i : Fin (m + 1)) : j.predAbove (j.succ.succAbove i) = i := by
  ext
  rw [val_predAbove, val_succAbove_succ]
  split_ifs <;> simp_all <;> omega

/-- The face `d_j L`, omitting the source of the fibre morphism. -/
def faceCast (L : p.Spacer) : p.Section where
  val i := L.val (L.j.castSucc.succAbove i)
  proj_val i := by rw [L.proj_val, Fin.predAbove_succAbove]
  mono := L.mono.monotone.comp (Fin.strictMono_succAbove _).monotone

/-- The face `d_{j+1} L`, omitting the target of the fibre morphism. -/
def faceSucc (L : p.Spacer) : p.Section where
  val i := L.val (L.j.succ.succAbove i)
  proj_val i := by rw [L.proj_val, predAbove_succ_succAbove]
  mono := L.mono.monotone.comp (Fin.strictMono_succAbove _).monotone

lemma faceCast_val_of_ne (L : p.Spacer) {i : Fin (m + 1)} (hi : i ≠ L.j) :
    L.faceCast.val i = L.faceSucc.val i := by
  change L.val _ = L.val _
  congr 1
  ext
  rw [val_succAbove_castSucc, val_succAbove_succ]
  have : i.val ≠ L.j.val := fun e => hi (Fin.ext e)
  split_ifs <;> omega

lemma faceSucc_val_j (L : p.Spacer) : L.faceSucc.val L.j = L.val L.j.castSucc := by
  change L.val _ = _
  congr 1
  ext
  simp

lemma faceCast_val_j (L : p.Spacer) : L.faceCast.val L.j = L.val L.j.succ := by
  change L.val _ = _
  congr 1
  ext
  simp

/-- The **fibre morphism** of a spacer: the face-smaller vertex over `j` is that of `d_{j+1} L`. -/
lemma faceSucc_lt_faceCast (L : p.Spacer) : L.faceSucc.pt L.j < L.faceCast.pt L.j := by
  change L.faceSucc.val L.j < L.faceCast.val L.j
  rw [faceSucc_val_j, faceCast_val_j]
  exact L.mono Fin.castSucc_lt_succ

open Classical in
/-- The **lower boundary section** `∂₋ L` (DD Constr 2.2.31): the face containing the
frame-smaller vertex over `j`. -/
noncomputable def lower (L : p.Spacer) : p.Section :=
  if (p.fibre L.j).FLT (L.faceSucc.pt L.j) (L.faceCast.pt L.j) then L.faceSucc else L.faceCast

open Classical in
/-- The **upper boundary section** `∂₊ L` (DD Constr 2.2.31). -/
noncomputable def upper (L : p.Spacer) : p.Section :=
  if (p.fibre L.j).FLT (L.faceSucc.pt L.j) (L.faceCast.pt L.j) then L.faceCast else L.faceSucc

/-- **Upper boundaries succeed lower boundaries** (DD Rmk 2.2.32). -/
theorem lower_isSucc_upper (L : p.Spacer) : L.lower.IsSucc L.upper := by
  have hadj := ((p.fibre L.j).lt_or_gt_iff_fAdj _ _).1 (Or.inl L.faceSucc_lt_faceCast)
  unfold lower upper
  split_ifs with h
  · refine ⟨L.j, fun i hi => L.faceCast_val_of_ne hi, ?_⟩
    rcases hadj with hc | hc
    · exact hc
    · exact ((p.fibre L.j).not_fLT_of_fLE
        ((p.fibre L.j).fLE_of_fLT ((p.fibre L.j).fLT_of_fCov hc)) h).elim
  · refine ⟨L.j, fun i hi => (L.faceCast_val_of_ne hi).symm, ?_⟩
    rcases hadj with hc | hc
    · exact absurd ((p.fibre L.j).fLT_of_fCov hc) h
    · exact hc

lemma norm_upper (L : p.Spacer) : L.upper.norm = L.lower.norm + 1 :=
  L.lower_isSucc_upper.norm_eq

/-- The scaffold norm of a spacer, shifted down by `1/2`: DD's norm `‖L‖` (Def 2.2.33) is
`L.norm + 1/2`. -/
noncomputable def norm (L : p.Spacer) : ℕ := L.lower.norm

lemma lower_val_ne_upper_val (L : p.Spacer) : L.lower.val L.j ≠ L.upper.val L.j := by
  have h : L.faceSucc.val L.j ≠ L.faceCast.val L.j := fun e =>
    L.faceSucc_lt_faceCast.ne (Subtype.ext e)
  unfold lower upper
  split_ifs
  · exact h
  · exact Ne.symm h

/-- A spacer is recovered from its two faces over `j`. -/
lemma val_eq (L : p.Spacer) (k : Fin (m + 2)) :
    L.val k = if h : k.val ≤ L.j.val then L.faceSucc.val ⟨k.val, by omega⟩
      else L.faceCast.val ⟨k.val - 1, by omega⟩ := by
  split_ifs with h
  · change _ = L.val _
    congr 1
    ext
    rw [val_succAbove_succ]
    simp [h]
  · change _ = L.val _
    congr 1
    ext
    rw [val_succAbove_castSucc]
    simp only
    split_ifs <;> omega

lemma ext' {L L' : p.Spacer} (hj : L.j = L'.j) (hv : L.val = L'.val) : L = L' := by
  cases L
  cases L'
  cases hj
  cases hv
  rfl

/-- **The norm of spacers is injective** (DD Lemma 2.2.35). -/
theorem norm_injective : Function.Injective (norm (p := p)) := by
  intro L L' h
  have hlo : L.lower = L'.lower := Section.norm_injective h
  have hup : L.upper = L'.upper :=
    Section.norm_injective (by rw [norm_upper, norm_upper]; exact congrArg (· + 1) h)
  have hj : L.j = L'.j := by
    by_contra hne
    obtain ⟨i, hoff, -⟩ := L'.lower_isSucc_upper
    have hi : i = L'.j := by
      by_contra hi'
      obtain ⟨i', hoff', hc'⟩ := L'.lower_isSucc_upper
      exact absurd hi' (by
        by_contra hne'
        exact L'.lower_val_ne_upper_val (hoff L'.j (Ne.symm hne')).symm)
    subst hi
    exact L.lower_val_ne_upper_val (by rw [hlo, hup]; exact (hoff L.j hne).symm)
  have hpair : L.faceSucc = L'.faceSucc ∧ L.faceCast = L'.faceCast := by
    have h₁ := L.faceSucc_lt_faceCast
    have h₂ := L'.faceSucc_lt_faceCast
    have hval : ∀ (K K' : p.Section), K = K' → K.val L.j = K'.val L.j := fun _ _ e => e ▸ rfl
    unfold lower at hlo
    unfold upper at hup
    split_ifs at hlo hup with c₁ c₂ c₂
    · exact ⟨hlo, hup⟩
    · exfalso
      have a := hval _ _ hlo
      have b := hval _ _ hup
      change L.faceSucc.val L.j < L.faceCast.val L.j at h₁
      change L'.faceSucc.val L'.j < L'.faceCast.val L'.j at h₂
      rw [← hj] at h₂
      rw [a, b] at h₁
      exact lt_asymm h₁ h₂
    · exfalso
      have a := hval _ _ hlo
      have b := hval _ _ hup
      change L.faceSucc.val L.j < L.faceCast.val L.j at h₁
      change L'.faceSucc.val L'.j < L'.faceCast.val L'.j at h₂
      rw [← hj] at h₂
      rw [← a, ← b] at h₂
      exact lt_asymm h₁ h₂
    · exact ⟨hup, hlo⟩
  refine ext' hj (funext fun k => ?_)
  rw [L.val_eq, L'.val_eq]
  simp only [hj, hpair.1, hpair.2]

/-- The spacer with given faces `B = d_{j+1} L` and `A = d_j L`. -/
def ofFaces (B A : p.Section) (j : Fin (m + 1)) (_hoff : ∀ i, i ≠ j → A.val i = B.val i)
    (hlt : B.val j < A.val j) : p.Spacer where
  j := j
  val k := if h : k.val ≤ j.val then B.val ⟨k.val, by omega⟩ else A.val ⟨k.val - 1, by omega⟩
  proj_val k := by
    split_ifs with h
    · rw [B.proj_val]
      ext
      rw [val_predAbove]
      split_ifs <;> first | omega | simp
    · rw [A.proj_val]
      ext
      rw [val_predAbove]
      split_ifs <;> first | omega | simp
  mono k k' hk := by
    have hk' : k.val < k'.val := hk
    simp only
    split_ifs with h₁ h₂ h₂
    · exact B.strictMono (Fin.mk_lt_mk.2 hk')
    · refine lt_of_le_of_lt (B.mono (Fin.mk_le_mk.2 h₁ : (⟨k.val, _⟩ : Fin (m + 1)) ≤ j)) ?_
      exact lt_of_lt_of_le hlt (A.mono (Fin.mk_le_mk.2 (by omega) : j ≤ ⟨k'.val - 1, _⟩))
    · omega
    · exact A.strictMono (Fin.mk_lt_mk.2 (by omega))

lemma faceSucc_ofFaces (B A : p.Section) (j hoff hlt) : (ofFaces B A j hoff hlt).faceSucc = B := by
  refine Section.ext (funext fun i => ?_)
  change (ofFaces B A j hoff hlt).val _ = _
  simp only [ofFaces]
  by_cases hi : i.val ≤ j.val
  · have hv : (j.succ.succAbove i).val = i.val := by simp [val_succAbove_succ, hi]
    rw [dite_eq_left_of_eq_true (eq_true (hv ▸ hi))]
    congr 1
    ext
    exact hv
  · have hv : (j.succ.succAbove i).val = i.val + 1 := by simp [val_succAbove_succ, hi]
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), ← hoff i (fun e => hi (e ▸ le_rfl))]
    congr 1
    ext
    simp [hv]

lemma faceCast_ofFaces (B A : p.Section) (j hoff hlt) : (ofFaces B A j hoff hlt).faceCast = A := by
  refine Section.ext (funext fun i => ?_)
  change (ofFaces B A j hoff hlt).val _ = _
  simp only [ofFaces]
  by_cases hi : i.val < j.val
  · have hv : (j.castSucc.succAbove i).val = i.val := by simp [val_succAbove_castSucc, hi]
    rw [dite_eq_left_of_eq_true (eq_true (by omega)), hoff i (fun e => (e ▸ hi).false)]
    congr 1
    ext
    exact hv
  · have hv : (j.castSucc.succAbove i).val = i.val + 1 := by
      simp [val_succAbove_castSucc, hi]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    congr 1
    ext
    simp [hv]

/-- Every successor step is the boundary of a spacer. -/
lemma exists_lower_eq {K K' : p.Section} (h : K.IsSucc K') : ∃ L : p.Spacer, L.lower = K := by
  obtain ⟨i, hoff, hc⟩ := h
  rcases ((p.fibre i).lt_or_gt_iff_fAdj _ _).2 (Or.inl hc) with hlt | hlt
  · have hlt' : K.val i < K'.val i := hlt
    refine ⟨ofFaces K K' i hoff hlt', ?_⟩
    unfold lower
    rw [faceSucc_ofFaces, faceCast_ofFaces]
    exact ite_eq_left_of_eq_true _ _ (eq_true ((p.fibre i).fLT_of_fCov hc))
  · have hlt' : K'.val i < K.val i := hlt
    refine ⟨ofFaces K' K i (fun j hj => (hoff j hj).symm) hlt', ?_⟩
    unfold lower
    rw [faceSucc_ofFaces, faceCast_ofFaces]
    exact ite_eq_right_of_eq_false _ _
      (eq_false ((p.fibre i).not_fLT_of_fLE ((p.fibre i).fLE_of_fLT ((p.fibre i).fLT_of_fCov hc))))

/-- **Scaffold order for spacers** (DD Lemma 2.2.35): the shifted norm of spacers is a bijection
onto `[0, ‖top‖)`, so DD's norm takes exactly the half-integers between the extremal section
norms. -/
theorem range_norm : Set.range (norm (p := p)) = Set.Iio p.topSection.norm := by
  ext n
  refine ⟨fun ⟨L, hL⟩ => ?_, fun hn => ?_⟩
  · rw [← hL, Set.mem_Iio, norm, ← Nat.succ_le_iff, Nat.succ_eq_add_one, ← norm_upper]
    exact L.upper.norm_le_topSection
  · have hn' : n < p.topSection.norm := hn
    obtain ⟨K, hK⟩ : n ∈ Set.range (Section.norm (p := p)) := by
      rw [Section.range_norm]; exact le_of_lt hn'
    have hne : K ≠ p.topSection := by rintro rfl; exact absurd hK.symm hn'.ne
    obtain ⟨K', hK'⟩ := K.exists_isSucc hne
    obtain ⟨L, hL⟩ := exists_lower_eq hK'
    exact ⟨L, by rw [norm, hL, hK]⟩

end Spacer

/-- **The scaffold order of spacers** (DD Lemma 2.2.35): spacers are in bijection with
`Fin ‖top‖`, by the norm. -/
noncomputable def spacerEquiv : p.Spacer ≃ Fin p.topSection.norm :=
  Equiv.ofBijective (fun L => ⟨L.norm, by
    have := Set.mem_range_self (f := Spacer.norm (p := p)) L
    rwa [Spacer.range_norm] at this⟩) <| by
    refine ⟨fun L L' h => Spacer.norm_injective (congrArg Fin.val h), fun n => ?_⟩
    obtain ⟨L, hL⟩ : n.val ∈ Set.range (Spacer.norm (p := p)) := by
      rw [Spacer.range_norm]; exact n.2
    exact ⟨L, Fin.ext hL⟩

end Bundle

end FCT.Truss
