module

public import FCT.Truss.IntervalClassification
public import FCT.Truss.OpenBordism
public import Mathlib.Order.Atoms.Finite

/-!
# Singular determination of bordisms (DD Lemma 2.51)

A bordism of 1-trusses is determined by its singular map (Dorn–Douglas, arXiv:2112.14700,
Lemma 2.51 `lem:truss-trans-representations`, uniqueness half; Wei Lemma 2.1.63;
`docs/ReferenceResults.md` row `BD4`).  This file proves it for **all** 1-trusses, open or
closed, directly from the bordism axioms.

## Main declarations

* `IsBordism.dual`: a bordism `R : X ⇸ Y` is a bordism `Y† ⇸ X†` (DD Constr. 2.26 applied to
  bordisms).  It exchanges the singular and the regular conditions, so each statement below about
  singular rows has a dual about regular columns.
* `IsBordism.dim_eq_zero_of_rel`: a singular element is related only to singular elements (and,
  by `sing_unique`, to exactly one).  Dually `IsBordism.dim_eq_one_of_rel`: a regular element is
  related only from regular elements.
* `IsBordism.dim_le`: DD Lemma 2.49, `R a b → dim b ≤ dim a`.
* `IsBordism.exists_rel_right`, `IsBordism.exists_rel_left`: bordisms are total and cototal.
* `IsBordism.eq_of_sing`: **DD Lemma 2.51, uniqueness.**  Two bordisms that agree on singular
  rows are equal.  `Bordism.ext_sing` restates it with the stored singular maps.
* `Coord.eq_openBordism`: the coordinate form for open 1-trusses: a bordism `Open k ⇸ Open l` with
  singular map `f` is `openBordism f`.  With `Coord.isBordism_openRel` this is the full
  Lemma 2.51 for open 1-trusses.

The proofs are case analyses on the frame order that end in the bimonotonicity axiom; the frame
covering facts come from `Fr`, the frame-ordered synonym of `IntervalClassification`.  B0's
`Diagram.Theory.Comparison.eq_bordOfSing` proves the open case for its Boolean encoding by an
explicit formula; here the statement is the formula-free "agree on singular rows", which also
covers closed 1-trusses.
-/

@[expose] public section

namespace FCT.Truss

universe u v

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-! ### Frame-order facts -/

instance : Finite X.Fr := Finite.of_fintype _

lemma fLT_or_fLT_of_ne {a b : T} (h : a ≠ b) : X.FLT a b ∨ X.FLT b a :=
  lt_or_gt_of_ne (α := X.Fr) h

lemma fLT_trans {a b c : T} (h : X.FLT a b) (h' : X.FLT b c) : X.FLT a c :=
  lt_trans (α := X.Fr) h h'

lemma fLT_of_fLE_of_ne {a b : T} (h : X.FLE a b) (hne : a ≠ b) : X.FLT a b :=
  lt_of_le_of_ne (α := X.Fr) h hne

lemma fLT_of_fCov {a b : T} (h : X.FCov a b) : X.FLT a b := CovBy.lt (α := X.Fr) h

/-- Above any frame-larger element there is a frame successor. -/
lemma exists_fCov_of_fLT {a b : T} (h : X.FLT a b) : ∃ c, X.FCov a c ∧ X.FLE c b :=
  exists_covBy_le_of_lt (α := X.Fr) h

/-- Below any frame-smaller element there is a frame predecessor. -/
lemma exists_fCov_of_fLT' {a b : T} (h : X.FLT a b) : ∃ c, X.FCov c b ∧ X.FLE a c :=
  exists_covBy_le_of_gt (α := X.Fr) h

/-! ### Dimensions -/

variable {X}

lemma ne_of_dim_ne {a b : T} (h : X.dim a ≠ X.dim b) : a ≠ b := fun e => h (e ▸ rfl)

lemma dim_eq_one_of_ne_zero {a : T} (h : X.dim a ≠ 0) : X.dim a = 1 :=
  (fin2_eq_zero_or_one _).resolve_left h

lemma ne_of_dim_eq_zero_of_dim_eq_one {a b : T} (ha : X.dim a = 0) (hb : X.dim b = 1) : a ≠ b :=
  ne_of_dim_ne (by rw [ha, hb]; decide)

/-- A regular element is a face of each frame neighbour. -/
lemma lt_of_fAdj_of_dim_eq_one {a b : T} (h : X.FAdj a b) (ha : X.dim a = 1) : a < b :=
  X.lt_iff.2 ⟨h, ha⟩

/-- Each frame neighbour of a singular element is a face of it. -/
lemma lt_of_fAdj_of_dim_eq_zero {a b : T} (h : X.FAdj a b) (hb : X.dim b = 0) : a < b := by
  refine X.lt_iff.2 ⟨h, dim_eq_one_of_ne_zero fun ha => X.dim_ne_of_fAdj h ?_⟩
  rw [ha, hb]

variable (X)

lemma dual_dim_eq_zero {a : Tᵒᵈ} : X.dual.dim a = 0 ↔ X.dim (OrderDual.ofDual a) = 1 := by
  rcases fin2_eq_zero_or_one (X.dim (OrderDual.ofDual a)) with h | h <;> simp [h]

lemma dual_dim_eq_one {a : Tᵒᵈ} : X.dual.dim a = 1 ↔ X.dim (OrderDual.ofDual a) = 0 := by
  rcases fin2_eq_zero_or_one (X.dim (OrderDual.ofDual a)) with h | h <;> simp [h]

end OneTrussStr

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R R' : T → S → Prop}

open OneTrussStr

/-! ### Duality -/

/-- **Duality.**  A bordism `X ⇸ Y` is a bordism `Y† ⇸ X†` of the dual 1-trusses. -/
theorem dual (h : IsBordism X Y R) :
    IsBordism Y.dual X.dual (fun b a => R (OrderDual.ofDual a) (OrderDual.ofDual b)) where
  nonempty := by
    obtain ⟨a, b, hab⟩ := h.nonempty
    exact ⟨OrderDual.toDual b, OrderDual.toDual a, hab⟩
  mono := fun _ _ _ _ hb ha hba => h.mono ha hb hba
  sing_exists := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := h.reg_exists _ ((Y.dual_dim_eq_zero).1 hb)
    exact ⟨OrderDual.toDual a, (X.dual_dim_eq_zero).2 ha, hab⟩
  sing_unique := fun _ _ _ ha ha' h1 h2 hb =>
    h.reg_unique _ _ _ ((X.dual_dim_eq_zero).1 ha) ((X.dual_dim_eq_zero).1 ha') h1 h2
      ((Y.dual_dim_eq_zero).1 hb)
  reg_exists := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := h.sing_exists _ ((X.dual_dim_eq_one).1 ha)
    exact ⟨OrderDual.toDual b, (Y.dual_dim_eq_one).2 hb, hab⟩
  reg_unique := fun _ _ _ hb hb' h1 h2 ha =>
    h.sing_unique _ _ _ ((Y.dual_dim_eq_one).1 hb) ((Y.dual_dim_eq_one).1 hb') h1 h2
      ((X.dual_dim_eq_one).1 ha)
  bimono := fun _ _ _ _ hbb haa h1 h2 => h.bimono haa hbb h2 h1

/-! ### Singular rows and regular columns -/

/-- **Singular rows.**  A singular element is related only to singular elements. -/
theorem dim_eq_zero_of_rel (h : IsBordism X Y R) {a : T} {b : S} (ha : X.dim a = 0)
    (hab : R a b) : Y.dim b = 0 := by
  by_contra hb
  have hb : Y.dim b = 1 := dim_eq_one_of_ne_zero hb
  obtain ⟨a', ha', hab'⟩ := h.reg_exists b hb
  obtain ⟨s, hs, has⟩ := h.sing_exists a ha
  rcases X.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one ha ha') with h1 | h1
  · rcases Y.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one hs hb) with h2 | h2
    · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT h1
      have hca : c < a := lt_of_fAdj_of_dim_eq_zero (Or.inr hc) ha
      have : c = a' :=
        h.reg_unique c a' b (X.dim_of_lt hca).1 ha' (h.mono hca.le le_rfl hab) hab' hb
      subst this
      exact h.bimono h1 h2 hab (h.mono hca.le le_rfl has)
    · exact h.bimono h1 h2 has hab'
  · rcases Y.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one hs hb) with h2 | h2
    · exact h.bimono h1 h2 hab' has
    · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' h1
      have hca : c < a := lt_of_fAdj_of_dim_eq_zero (Or.inl hc) ha
      have : c = a' :=
        h.reg_unique c a' b (X.dim_of_lt hca).1 ha' (h.mono hca.le le_rfl hab) hab' hb
      subst this
      exact h.bimono h1 h2 (h.mono hca.le le_rfl has) hab

/-- **Regular columns.**  A regular element is related only from regular elements. -/
theorem dim_eq_one_of_rel (h : IsBordism X Y R) {a : T} {b : S} (hb : Y.dim b = 1)
    (hab : R a b) : X.dim a = 1 :=
  (X.dual_dim_eq_zero (a := OrderDual.toDual a)).1
    (h.dual.dim_eq_zero_of_rel (a := OrderDual.toDual b) (b := OrderDual.toDual a)
      ((Y.dual_dim_eq_zero).2 hb) hab)

/-- **DD Lemma 2.49 (dimension monotonicity).**  `R a b` implies `dim b ≤ dim a`. -/
theorem dim_le (h : IsBordism X Y R) {a : T} {b : S} (hab : R a b) : Y.dim b ≤ X.dim a := by
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · rw [h.dim_eq_zero_of_rel ha hab, ha]
  · rw [ha]; exact Fin.le_last _

/-- A singular row has exactly one element. -/
theorem rel_iff_of_dim_eq_zero (h : IsBordism X Y R) {a : T} {b₀ : S} (ha : X.dim a = 0)
    (hb₀ : Y.dim b₀ = 0) (h₀ : R a b₀) (b : S) : R a b ↔ b = b₀ := by
  constructor
  · intro hab
    exact h.sing_unique a b b₀ (h.dim_eq_zero_of_rel ha hab) hb₀ hab h₀ ha
  · rintro rfl
    exact h₀

/-! ### Totality -/

/-- Every element of the source is related to something. -/
theorem exists_rel_right (h : IsBordism X Y R) (a : T) : ∃ b, R a b := by
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · obtain ⟨b, -, hb⟩ := h.sing_exists a ha
    exact ⟨b, hb⟩
  obtain ⟨a₀, b₀, h₀⟩ := h.nonempty
  by_cases e : a₀ = a
  · exact ⟨b₀, e ▸ h₀⟩
  have hc : ∃ c, X.FAdj a c := by
    rcases X.fLT_or_fLT_of_ne e with h1 | h1
    · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' h1
      exact ⟨c, Or.inr hc⟩
    · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT h1
      exact ⟨c, Or.inl hc⟩
  obtain ⟨c, hc⟩ := hc
  have hac : a < c := lt_of_fAdj_of_dim_eq_one hc ha
  obtain ⟨b, -, hb⟩ := h.sing_exists c (X.dim_of_lt hac).2
  exact ⟨b, h.mono hac.le le_rfl hb⟩

/-- Every element of the target is related from something. -/
theorem exists_rel_left (h : IsBordism X Y R) (b : S) : ∃ a, R a b := by
  obtain ⟨a, ha⟩ := h.dual.exists_rel_right (OrderDual.toDual b)
  exact ⟨OrderDual.ofDual a, ha⟩

/-! ### Singular determination -/

/-- If `R'` contains the singular rows of `R`, it contains `R`. -/
theorem le_of_sing (h : IsBordism X Y R) (h' : IsBordism X Y R')
    (hs : ∀ a b, X.dim a = 0 → R a b → R' a b) (a : T) (b : S) (hab : R a b) : R' a b := by
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · exact hs a b ha hab
  -- the singular neighbours `c` of `a` and their images `b₁`
  have key : ∀ c, X.FAdj a c → ∃ b₁, Y.dim b₁ = 0 ∧ a < c ∧ X.dim c = 0 ∧ R c b₁ ∧ R' c b₁ := by
    intro c hc
    have hac : a < c := lt_of_fAdj_of_dim_eq_one hc ha
    obtain ⟨b₁, hb₁, hcb₁⟩ := h.sing_exists c (X.dim_of_lt hac).2
    exact ⟨b₁, hb₁, hac, (X.dim_of_lt hac).2, hcb₁, hs c b₁ (X.dim_of_lt hac).2 hcb₁⟩
  rcases fin2_eq_zero_or_one (Y.dim b) with hb | hb
  · -- singular target
    by_contra hn
    obtain ⟨b', hb'⟩ := h'.exists_rel_right a
    have hne : b ≠ b' := by rintro rfl; exact hn hb'
    rcases Y.fLT_or_fLT_of_ne hne with h1 | h1
    · obtain ⟨d, hd, hdb'⟩ := Y.exists_fCov_of_fLT h1
      have hdb : d < b := lt_of_fAdj_of_dim_eq_zero (Or.inr hd) hb
      have hd1 : Y.dim d = 1 := (Y.dim_of_lt hdb).1
      have hnd : ¬ R' a d := fun e => hn (h'.mono le_rfl hdb.le e)
      have hdb'' : Y.FLT d b' := Y.fLT_of_fLE_of_ne hdb' (by rintro rfl; exact hnd hb')
      obtain ⟨a'', ha'', had⟩ := h'.reg_exists d hd1
      have hne' : a ≠ a'' := by rintro rfl; exact hnd had
      rcases X.fLT_or_fLT_of_ne hne' with h2 | h2
      · exact h'.bimono h2 hdb'' hb' had
      · obtain ⟨c, hc, ha''c⟩ := X.exists_fCov_of_fLT' h2
        obtain ⟨b₁, hb₁, -, hc0, hcb₁, hcb₁'⟩ := key c (Or.inr hc)
        have ha''c' : X.FLT a'' c :=
          X.fLT_of_fLE_of_ne ha''c (ne_of_dim_eq_zero_of_dim_eq_one hc0 ha'').symm
        rcases Y.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one hb₁ hd1) with h3 | h3
        · exact h'.bimono ha''c' h3 had hcb₁'
        · exact h.bimono (X.fLT_of_fCov hc) (Y.fLT_trans (Y.fLT_of_fCov hd) h3) hcb₁ hab
    · obtain ⟨d, hd, hb'd⟩ := Y.exists_fCov_of_fLT' h1
      have hdb : d < b := lt_of_fAdj_of_dim_eq_zero (Or.inl hd) hb
      have hd1 : Y.dim d = 1 := (Y.dim_of_lt hdb).1
      have hnd : ¬ R' a d := fun e => hn (h'.mono le_rfl hdb.le e)
      have hb'd' : Y.FLT b' d := Y.fLT_of_fLE_of_ne hb'd (by rintro rfl; exact hnd hb')
      obtain ⟨a'', ha'', had⟩ := h'.reg_exists d hd1
      have hne' : a ≠ a'' := by rintro rfl; exact hnd had
      rcases X.fLT_or_fLT_of_ne hne' with h2 | h2
      · obtain ⟨c, hc, hca''⟩ := X.exists_fCov_of_fLT h2
        obtain ⟨b₁, hb₁, -, hc0, hcb₁, hcb₁'⟩ := key c (Or.inl hc)
        have hca''' : X.FLT c a'' :=
          X.fLT_of_fLE_of_ne hca'' (ne_of_dim_eq_zero_of_dim_eq_one hc0 ha'')
        rcases Y.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one hb₁ hd1) with h3 | h3
        · exact h.bimono (X.fLT_of_fCov hc) (Y.fLT_trans h3 (Y.fLT_of_fCov hd)) hab hcb₁
        · exact h'.bimono hca''' h3 hcb₁' had
      · exact h'.bimono h2 hb'd' had hb'
  · -- regular target: its regular preimages under `R` and `R'` agree
    obtain ⟨a', ha', ha'b⟩ := h'.reg_exists b hb
    suffices a' = a by subst this; exact ha'b
    by_contra hne
    rcases X.fLT_or_fLT_of_ne hne with h1 | h1
    · obtain ⟨c, hc, ha'c⟩ := X.exists_fCov_of_fLT' h1
      obtain ⟨b₁, hb₁, -, hc0, hcb₁, hcb₁'⟩ := key c (Or.inr hc)
      have ha'c' : X.FLT a' c :=
        X.fLT_of_fLE_of_ne ha'c (ne_of_dim_eq_zero_of_dim_eq_one hc0 ha').symm
      rcases Y.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one hb₁ hb) with h3 | h3
      · exact h'.bimono ha'c' h3 ha'b hcb₁'
      · exact h.bimono (X.fLT_of_fCov hc) h3 hcb₁ hab
    · obtain ⟨c, hc, hca'⟩ := X.exists_fCov_of_fLT h1
      obtain ⟨b₁, hb₁, -, hc0, hcb₁, hcb₁'⟩ := key c (Or.inl hc)
      have hca'' : X.FLT c a' :=
        X.fLT_of_fLE_of_ne hca' (ne_of_dim_eq_zero_of_dim_eq_one hc0 ha')
      rcases Y.fLT_or_fLT_of_ne (ne_of_dim_eq_zero_of_dim_eq_one hb₁ hb) with h3 | h3
      · exact h.bimono (X.fLT_of_fCov hc) h3 hab hcb₁
      · exact h'.bimono hca'' h3 hcb₁' ha'b

/-- **DD Lemma 2.51 (singular determination), uniqueness.**  Two bordisms of 1-trusses that agree
on singular rows are equal. -/
theorem eq_of_sing (h : IsBordism X Y R) (h' : IsBordism X Y R')
    (hs : ∀ a b, X.dim a = 0 → (R a b ↔ R' a b)) : R = R' :=
  funext fun a => funext fun b => propext
    ⟨h.le_of_sing h' (fun a b ha => (hs a b ha).1) a b,
      h'.le_of_sing h (fun a b ha => (hs a b ha).2) a b⟩

end IsBordism

namespace Bordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

/-- The singular row of `a` is `{sing a}`. -/
lemma rel_iff_sing (B : Bordism X Y) {a : T} (ha : X.dim a = 0) (b : S) :
    B.rel a b ↔ b = (B.sing ⟨a, ha⟩).1 :=
  B.isBordism.rel_iff_of_dim_eq_zero ha (B.sing ⟨a, ha⟩).2 (B.rel_sing ⟨a, ha⟩) b

/-- **DD Lemma 2.51, uniqueness**, for bordisms with stored singular maps: a bordism is
determined by its singular map. -/
theorem ext_sing {B B' : Bordism X Y} (h : B.sing = B'.sing) : B = B' :=
  Bordism.ext <| B.isBordism.eq_of_sing B'.isBordism fun a b ha => by
    rw [B.rel_iff_sing ha, B'.rel_iff_sing ha, h]

end Bordism

/-! ### The open coordinate case -/

namespace Coord

variable {k l : ℕ}

/-- **DD Lemma 2.51 for open 1-trusses.**  A bordism `Open k ⇸ Open l` whose singular map is
`f` is `openBordism f`. -/
theorem eq_openBordism (f : Fin k →o Fin l) (B : Bordism (str (2 * k + 1) 1) (str (2 * l + 1) 1))
    (hf : ∀ j, B.rel (Open.sing j) (Open.sing (f j))) : B = openBordism f := by
  refine Bordism.ext (B.isBordism.eq_of_sing (isBordism_openRel f) fun a b ha => ?_)
  have hodd : a.idx.val % 2 = 1 := by
    have : (str (2 * k + 1) 1).dim a = 0 := ha
    rw [str_dim, dim_eq_zero_iff] at this
    omega
  have hj : a.idx.val / 2 < k := by have := a.idx.isLt; omega
  have hsa : a = Open.sing ⟨a.idx.val / 2, hj⟩ := by
    ext; simp only [Open.sing]; omega
  obtain ⟨j, rfl⟩ : ∃ j, a = Open.sing j := ⟨_, hsa⟩
  show B.rel _ b ↔ openRel f _ b
  rw [B.isBordism.rel_iff_of_dim_eq_zero ha (Open.sing_dim (f j)) (hf j),
    (isBordism_openRel f).rel_iff_of_dim_eq_zero ha (Open.sing_dim (f j)) (openBordism_sing f j)]

end Coord

end FCT.Truss
