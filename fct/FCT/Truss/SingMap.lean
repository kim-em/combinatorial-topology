module

public import FCT.Truss.Composition
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Bordisms are singular maps (DD Lemma 2.51)

Dorn–Douglas, arXiv:2112.14700, Lemma 2.51 `lem:truss-trans-representations` (singular
determined case; `docs/ReferenceResults.md` row `BD4`): a frame-monotone map of singular elements
`f : sing X → sing Y` that preserves singular endpoints is the singular map of a unique bordism
`X ⇸ Y`.  `FCT.Truss.Determination` proves uniqueness; this file proves existence for **all**
1-trusses, open, closed or half-open, and packages both halves as an equivalence.

The relation is DD's: a singular `a` is related to `f a` only, and a regular `a` to every `b`
lying frame-between the images of the singular elements around it (`f s ≼ b` for `s ≺ a` and
`b ≼ f s` for `a ≺ s`).  This "separation" form needs no case split on endpoints: each bordism
axiom follows from monotonicity of `f`, frame covers, and, for the regular columns, the endpoint
conditions.

## Main declarations

* `SingMap X Y`: frame-monotone maps `sing X → sing Y` preserving the lower and upper singular
  endpoints (DD's "preserves singular endpoints").
* `Bordism.toSingMap`: the singular map of a bordism is a `SingMap` (monotonicity from
  bimonotonicity, endpoints from DD Lemma 2.50, `Bordism.sing_lower`, `Bordism.sing_upper`).
* `SingMap.rel`, `SingMap.isBordism_rel`, `SingMap.toBordism`: **DD Lemma 2.51, existence**.
* **`Bordism.singEquiv : Bordism X Y ≃ SingMap X Y`**: DD Lemma 2.51, both halves.
* `Tests.not_exists_bordism_sing_eq_zigF`: monotonicity cannot be dropped (an erratum to the
  AMS version's Lemma 2.1.53, which asks only for a function preserving singular endpoints).
-/

@[expose] public section

namespace FCT.Truss

universe u v

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

namespace OneTrussStr

variable (X)

lemma fLT_or_fLE (a b : T) : X.FLT a b ∨ X.FLE b a := lt_or_ge (α := X.Fr) a b

lemma fLE_of_fLT {a b : T} (h : X.FLT a b) : X.FLE a b := le_of_lt (α := X.Fr) h

lemma fLE_trans' {a b c : T} (h : X.FLE a b) (h' : X.FLE b c) : X.FLE a c :=
  le_trans (α := X.Fr) h h'

lemma fLT_of_fLT_of_fLE {a b c : T} (h : X.FLT a b) (h' : X.FLE b c) : X.FLT a c :=
  lt_of_lt_of_le (α := X.Fr) h h'

lemma fLT_of_fLE_of_fLT {a b c : T} (h : X.FLE a b) (h' : X.FLT b c) : X.FLT a c :=
  lt_of_le_of_lt (α := X.Fr) h h'

lemma not_fLT_of_fLE {a b : T} (h : X.FLE a b) : ¬ X.FLT b a := not_lt_of_ge (α := X.Fr) h

lemma fLE_antisymm' {a b : T} (h : X.FLE a b) (h' : X.FLE b a) : a = b :=
  le_antisymm (α := X.Fr) h h'

/-- Below a frame cover: `c ≺ b` and `a ⋖ b` give `c ≼ a`. -/
lemma fLE_of_fLT_of_fCov {a b c : T} (hab : X.FCov a b) (h : X.FLT c b) : X.FLE c a :=
  CovBy.le_of_lt (α := X.Fr) hab h

/-- Above a frame cover: `a ≺ c` and `a ⋖ b` give `b ≼ c`. -/
lemma fLE_of_fCov_of_fLT {a b c : T} (hab : X.FCov a b) (h : X.FLT a c) : X.FLE b c :=
  CovBy.ge_of_gt (α := X.Fr) hab h

variable {X}

/-- Between two regular elements there is a singular one. -/
lemma exists_sing_between {a a' : T} (h : X.FLT a a') (ha : X.dim a = 1) (ha' : X.dim a' = 1) :
    ∃ s, X.dim s = 0 ∧ X.FLT a s ∧ X.FLT s a' := by
  obtain ⟨c, hc, hca'⟩ := X.exists_fCov_of_fLT h
  have hc0 : X.dim c = 0 := by
    rcases fin2_eq_zero_or_one (X.dim c) with h0 | h1
    · exact h0
    · exact absurd (ha.trans h1.symm) (X.dim_ne_of_fAdj (Or.inl hc))
  exact ⟨c, hc0, X.fLT_of_fCov hc,
    X.fLT_of_fLE_of_ne hca' (ne_of_dim_eq_zero_of_dim_eq_one hc0 ha')⟩

/-- A frame-largest element exists. -/
lemma exists_fMax (X : OneTrussStr T) : ∃ m, ∀ t, X.FLE t m := by
  have := X.finite
  obtain ⟨m, -, hm⟩ := Set.exists_max_image (Set.univ : Set T) X.toFr (Set.toFinite _)
    (have := X.nonempty; Set.univ_nonempty)
  exact ⟨m, fun t => hm t trivial⟩

/-- A frame-smallest element exists. -/
lemma exists_fMin (X : OneTrussStr T) : ∃ m, ∀ t, X.FLE m t := by
  have := X.finite
  obtain ⟨m, -, hm⟩ := Set.exists_min_image (Set.univ : Set T) X.toFr (Set.toFinite _)
    (have := X.nonempty; Set.univ_nonempty)
  exact ⟨m, fun t => hm t trivial⟩

end OneTrussStr

open OneTrussStr

/-- A **singular map** `X → Y` (DD Lemma 2.51): a frame-monotone map of singular elements that
preserves singular endpoints, that is, sends a singular frame-least (frame-largest) element of `X`
to a frame-least (frame-largest) element of `Y`. -/
@[ext] structure SingMap (X : OneTrussStr T) (Y : OneTrussStr S) where
  /-- The underlying map of singular elements. -/
  toFun : {a // X.dim a = 0} → {b // Y.dim b = 0}
  mono : ∀ s t, X.FLE s.1 t.1 → Y.FLE (toFun s).1 (toFun t).1
  lower : ∀ s, (∀ t, X.FLE s.1 t) → ∀ t, Y.FLE (toFun s).1 t
  upper : ∀ s, (∀ t, X.FLE t s.1) → ∀ t, Y.FLE t (toFun s).1

namespace Bordism

variable (B : Bordism X Y)

/-- The singular map of a bordism is frame-monotone (from bimonotonicity). -/
theorem sing_mono (s t : {a // X.dim a = 0}) (h : X.FLE s.1 t.1) :
    Y.FLE (B.sing s).1 (B.sing t).1 := by
  rcases Y.fLT_or_fLE (B.sing t).1 (B.sing s).1 with h' | h'
  · rcases eq_or_ne s.1 t.1 with e | e
    · obtain rfl : s = t := Subtype.ext e
      exact absurd h' (Y.fLT_irrefl _)
    · exact (B.isBordism.bimono (X.fLT_of_fLE_of_ne h e) h' (B.rel_sing s) (B.rel_sing t)).elim
  · exact h'

/-- **DD Lemma 2.50 (lower endpoints).**  A bordism sends a singular lower endpoint to the lower
endpoint. -/
theorem sing_lower (s : {a // X.dim a = 0}) (hs : ∀ t, X.FLE s.1 t) (t : S) :
    Y.FLE (B.sing s).1 t := by
  obtain ⟨y, hy⟩ := Y.exists_fMin
  refine Y.fLE_trans' ?_ (hy t)
  rcases Y.fLT_or_fLE y (B.sing s).1 with h | h
  · exfalso
    obtain ⟨a, ha⟩ := B.isBordism.exists_rel_left y
    rcases eq_or_ne s.1 a with e | e
    · subst e
      have hy0 := B.isBordism.dim_eq_zero_of_rel s.2 ha
      have := B.isBordism.sing_unique _ _ _ hy0 (B.sing s).2 ha (B.rel_sing s) s.2
      exact Y.fLT_irrefl _ (this ▸ h)
    · exact B.isBordism.bimono (X.fLT_of_fLE_of_ne (hs a) e) h (B.rel_sing s) ha
  · exact h

/-- **DD Lemma 2.50 (upper endpoints).** -/
theorem sing_upper (s : {a // X.dim a = 0}) (hs : ∀ t, X.FLE t s.1) (t : S) :
    Y.FLE t (B.sing s).1 := by
  obtain ⟨y, hy⟩ := Y.exists_fMax
  refine Y.fLE_trans' (hy t) ?_
  rcases Y.fLT_or_fLE (B.sing s).1 y with h | h
  · exfalso
    obtain ⟨a, ha⟩ := B.isBordism.exists_rel_left y
    rcases eq_or_ne a s.1 with e | e
    · subst e
      have hy0 := B.isBordism.dim_eq_zero_of_rel s.2 ha
      have := B.isBordism.sing_unique _ _ _ hy0 (B.sing s).2 ha (B.rel_sing s) s.2
      exact Y.fLT_irrefl _ (this ▸ h)
    · exact B.isBordism.bimono (X.fLT_of_fLE_of_ne (hs a) e) h ha (B.rel_sing s)
  · exact h

/-- The singular map of a bordism as a `SingMap`. -/
def toSingMap : SingMap X Y := ⟨B.sing, B.sing_mono, B.sing_lower, B.sing_upper⟩

end Bordism

namespace SingMap

variable (f : SingMap X Y)

/-- **The bordism of a singular map** (proof of DD Lemma 2.51): a singular `a` is related to
`f a`, a regular `a` to the `b` separating the images of the singular elements below and above
`a`. -/
def rel (a : T) (b : S) : Prop :=
  (∃ h : X.dim a = 0, b = (f.toFun ⟨a, h⟩).1) ∨
    (X.dim a = 1 ∧ ∀ s : {a // X.dim a = 0},
      (X.FLT s.1 a → Y.FLE (f.toFun s).1 b) ∧ (X.FLT a s.1 → Y.FLE b (f.toFun s).1))

lemma dim_zero_ne_one {a : T} (h0 : X.dim a = 0) (h1 : X.dim a = 1) : False := by
  rw [h0] at h1; exact absurd h1 (by decide)

lemma rel_reg {a : T} (ha : X.dim a = 1) {b : S} (h : f.rel a b) :
    ∀ s : {a // X.dim a = 0},
      (X.FLT s.1 a → Y.FLE (f.toFun s).1 b) ∧ (X.FLT a s.1 → Y.FLE b (f.toFun s).1) := by
  rcases h with ⟨h0, -⟩ | ⟨-, h⟩
  · exact (dim_zero_ne_one h0 ha).elim
  · exact h

lemma rel_sing {a : T} (ha : X.dim a = 0) {b : S} (h : f.rel a b) :
    b = (f.toFun ⟨a, ha⟩).1 := by
  rcases h with ⟨_, rfl⟩ | ⟨h1, -⟩
  · rfl
  · exact (dim_zero_ne_one ha h1).elim

/-- **DD Lemma 2.51, existence.**  The relation of a singular map is a bordism. -/
theorem isBordism_rel : IsBordism X Y f.rel where
  nonempty := by
    obtain ⟨a⟩ := X.nonempty
    obtain ⟨b⟩ := Y.nonempty
    by_cases hs : ∃ s, X.dim s = 0
    · obtain ⟨s, hs⟩ := hs
      exact ⟨s, _, Or.inl ⟨hs, rfl⟩⟩
    · have ha : X.dim a = 1 := dim_eq_one_of_ne_zero fun h => hs ⟨a, h⟩
      exact ⟨a, b, Or.inr ⟨ha, fun s => (hs ⟨s.1, s.2⟩).elim⟩⟩
  mono := by
    intro a a' b b' ha hb hab
    rcases hab with ⟨h0, rfl⟩ | ⟨h1, hint⟩
    · rcases Y.le_iff.1 hb with rfl | ⟨-, hb1⟩
      swap
      · exact (dim_zero_ne_one (f.toFun ⟨a, h0⟩).2 hb1).elim
      rcases X.le_iff.1 ha with rfl | ⟨hadj, ha'⟩
      · exact Or.inl ⟨h0, rfl⟩
      refine Or.inr ⟨ha', fun s => ⟨fun hs => f.mono _ _ ?_, fun hs => f.mono _ _ ?_⟩⟩
      · rcases hadj with hc | hc
        · exact X.fLE_of_fLT (X.fLT_trans hs (X.fLT_of_fCov hc))
        · exact X.fLE_of_fLT_of_fCov hc hs
      · rcases hadj with hc | hc
        · exact X.fLE_of_fCov_of_fLT hc hs
        · exact X.fLE_of_fLT (X.fLT_trans (X.fLT_of_fCov hc) hs)
    · rcases X.le_iff.1 ha with rfl | ⟨hadj, ha'⟩
      swap
      · exact (X.dim_ne_of_fAdj hadj (ha'.trans h1.symm)).elim
      rcases Y.le_iff.1 hb with rfl | ⟨hadj, hb1⟩
      · exact Or.inr ⟨h1, hint⟩
      refine Or.inr ⟨h1, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
      · have hlt : Y.FLT (f.toFun s).1 b := Y.fLT_of_fLE_of_ne ((hint s).1 hs)
          (ne_of_dim_eq_zero_of_dim_eq_one (f.toFun s).2 hb1)
        rcases hadj with hc | hc
        · exact Y.fLE_of_fLT (Y.fLT_trans hlt (Y.fLT_of_fCov hc))
        · exact Y.fLE_of_fLT_of_fCov hc hlt
      · have hlt : Y.FLT b (f.toFun s).1 := Y.fLT_of_fLE_of_ne ((hint s).2 hs)
          (ne_of_dim_eq_zero_of_dim_eq_one (f.toFun s).2 hb1).symm
        rcases hadj with hc | hc
        · exact Y.fLE_of_fCov_of_fLT hc hlt
        · exact Y.fLE_of_fLT (Y.fLT_trans (Y.fLT_of_fCov hc) hlt)
  sing_exists a ha := ⟨_, (f.toFun ⟨a, ha⟩).2, Or.inl ⟨ha, rfl⟩⟩
  sing_unique a b b' _ _ hab hab' ha := (f.rel_sing ha hab).trans (f.rel_sing ha hab').symm
  reg_exists := by
    intro b hb
    by_cases hL : ∃ s : {a // X.dim a = 0}, Y.FLT (f.toFun s).1 b
    · have := X.finite
      let P : Set T := {t | ∃ h : X.dim t = 0, Y.FLT (f.toFun ⟨t, h⟩).1 b}
      obtain ⟨s₀, ⟨hs₀, hs₀b⟩, hmax⟩ := Set.exists_max_image P X.toFr (Set.toFinite _)
        (let ⟨s, hs⟩ := hL; ⟨s.1, s.2, hs⟩)
      have hnmax : ∃ t, X.FLT s₀ t := by
        by_contra hno
        push Not at hno
        have := f.upper ⟨s₀, hs₀⟩ (fun t => (X.fLT_or_fLE s₀ t).resolve_left (hno t)) b
        exact Y.not_fLT_of_fLE this hs₀b
      obtain ⟨t, ht⟩ := hnmax
      obtain ⟨a, hca, -⟩ := X.exists_fCov_of_fLT ht
      have ha : X.dim a = 1 := dim_eq_one_of_ne_zero fun h =>
        X.dim_ne_of_fAdj (Or.inl hca) (hs₀.trans h.symm)
      refine ⟨a, ha, Or.inr ⟨ha, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩⟩
      · exact Y.fLE_trans' (f.mono s ⟨s₀, hs₀⟩ (X.fLE_of_fLT_of_fCov hca hs)) (Y.fLE_of_fLT hs₀b)
      · rcases Y.fLT_or_fLE (f.toFun s).1 b with h | h
        · exact (X.not_fLT_of_fLE (hmax s.1 ⟨s.2, h⟩)
            (X.fLT_of_fLT_of_fLE (X.fLT_of_fCov hca) (X.fLE_of_fLT hs))).elim
        · exact h
    · push Not at hL
      obtain ⟨a, ha⟩ := X.exists_fMin
      have ha1 : X.dim a = 1 := dim_eq_one_of_ne_zero fun h => by
        have e := Y.fLE_antisymm' (f.lower ⟨a, h⟩ ha b)
          ((Y.fLT_or_fLE _ _).resolve_left (hL ⟨a, h⟩))
        exact ne_of_dim_eq_zero_of_dim_eq_one (f.toFun ⟨a, h⟩).2 hb e
      exact ⟨a, ha1, Or.inr ⟨ha1, fun s =>
        ⟨fun hs => (X.not_fLT_of_fLE (ha s.1) hs).elim,
          fun _ => (Y.fLT_or_fLE _ _).resolve_left (hL s)⟩⟩⟩
  reg_unique := by
    intro a a' b ha ha' hab ha'b hb
    have h := f.rel_reg ha hab
    have h' := f.rel_reg ha' ha'b
    by_contra hne
    rcases X.fLT_or_fLT_of_ne hne with hlt | hlt
    · obtain ⟨s, hs, h1, h2⟩ := exists_sing_between hlt ha ha'
      exact ne_of_dim_eq_zero_of_dim_eq_one (f.toFun ⟨s, hs⟩).2 hb
        (Y.fLE_antisymm' ((h' ⟨s, hs⟩).1 h2) ((h ⟨s, hs⟩).2 h1))
    · obtain ⟨s, hs, h1, h2⟩ := exists_sing_between hlt ha' ha
      exact ne_of_dim_eq_zero_of_dim_eq_one (f.toFun ⟨s, hs⟩).2 hb
        (Y.fLE_antisymm' ((h ⟨s, hs⟩).1 h2) ((h' ⟨s, hs⟩).2 h1))
  bimono := by
    intro a a' b b' haa hbb hab' ha'b
    rcases fin2_eq_zero_or_one (X.dim a) with ha | ha <;>
      rcases fin2_eq_zero_or_one (X.dim a') with ha' | ha'
    · rw [f.rel_sing ha hab', f.rel_sing ha' ha'b] at hbb
      exact Y.not_fLT_of_fLE (f.mono ⟨a, ha⟩ ⟨a', ha'⟩ (X.fLE_of_fLT haa)) hbb
    · rw [f.rel_sing ha hab'] at hbb
      exact Y.not_fLT_of_fLE ((f.rel_reg ha' ha'b ⟨a, ha⟩).1 haa) hbb
    · rw [f.rel_sing ha' ha'b] at hbb
      exact Y.not_fLT_of_fLE ((f.rel_reg ha hab' ⟨a', ha'⟩).2 haa) hbb
    · obtain ⟨s, hs, h1, h2⟩ := exists_sing_between haa ha ha'
      exact Y.not_fLT_of_fLE (Y.fLE_trans' ((f.rel_reg ha hab' ⟨s, hs⟩).2 h1)
        ((f.rel_reg ha' ha'b ⟨s, hs⟩).1 h2)) hbb

/-- **The bordism of a singular map**, with singular map `f`. -/
noncomputable def toBordism : Bordism X Y where
  rel := f.rel
  isBordism := f.isBordism_rel
  sing := f.toFun
  rel_sing s := Or.inl ⟨s.2, rfl⟩
  reg b := ⟨(f.isBordism_rel.reg_exists b.1 b.2).choose,
    (f.isBordism_rel.reg_exists b.1 b.2).choose_spec.1⟩
  rel_reg b := (f.isBordism_rel.reg_exists b.1 b.2).choose_spec.2

@[simp] lemma toBordism_sing : f.toBordism.sing = f.toFun := rfl

end SingMap

/-- **DD Lemma 2.51**: bordisms `X ⇸ Y` are exactly the singular maps, for all 1-trusses. -/
noncomputable def Bordism.singEquiv : Bordism X Y ≃ SingMap X Y where
  toFun B := B.toSingMap
  invFun f := f.toBordism
  left_inv _ := Bordism.ext_sing rfl
  right_inv _ := rfl

@[simp] lemma Bordism.singEquiv_apply_toFun (B : Bordism X Y) :
    (Bordism.singEquiv B).toFun = B.sing := rfl

/-! ### Erratum: the singular-determined case needs a monotone map

Douglas, *Framed combinatorial topology* (AMS version), Lemma 2.1.53 (singular-determined case;
arXiv Lemma 2.51) asks only for a *function* `sing T → sing S` preserving singular endpoints in the
sense of Term 2.1.52. Our `SingMap` also asks for frame-monotonicity, and it is needed: the singular
map of a bordism is monotone by bimonotonicity (`Bordism.sing_mono`). Below, `T` is the closed
1-truss `𝕋(7, 0)` with singular elements `s₀ ≺ s₂ ≺ s₄ ≺ s₆`, `S` is `𝕋(3, 0)` with singular
elements `t₀ ≺ t₂`, and `f = (t₀, t₂, t₀, t₂)`. It preserves singular endpoints but is the singular
map of no bordism; the relation of the book's proof leaves the regular element `s₃` related to
nothing. -/

namespace Tests

open Coord

/-- The index map `0, 2, 4, 6 ↦ 0, 2, 0, 2`, extended to all of `ℕ` by period `4`. -/
def zigIdx (i : ℕ) : ℕ := if i % 4 = 0 then 0 else 2

/-- The underlying map of `f`: `s₀, s₂, s₄, s₆ ↦ t₀, t₂, t₀, t₂` (and regular elements to `t₀`
or `t₂`, which is irrelevant). -/
def zigSing (a : Coord 7 0) : Coord 3 0 := ⟨⟨zigIdx a.idx.val, by unfold zigIdx; split <;> omega⟩⟩

lemma zigSing_dim (a : Coord 7 0) (ha : (str 7 0).dim a = 0) : (str 3 0).dim (zigSing a) = 0 := by
  revert a; decide

/-- The non-monotone map `f = (t₀, t₂, t₀, t₂)` of singular elements. -/
def zigF (a : {a : Coord 7 0 // (str 7 0).dim a = 0}) : {b : Coord 3 0 // (str 3 0).dim b = 0} :=
  ⟨zigSing a.1, zigSing_dim a.1 a.2⟩

/-- `f` preserves singular endpoints (the `lower` and `upper` fields of `SingMap`): `s₀ ↦ t₀` and
`s₆ ↦ t₂`. -/
theorem zigF_lower (s : {a : Coord 7 0 // (str 7 0).dim a = 0}) (hs : ∀ t, (str 7 0).FLE s.1 t)
    (t : Coord 3 0) : (str 3 0).FLE (zigF s).1 t := by
  revert s t; decide

theorem zigF_upper (s : {a : Coord 7 0 // (str 7 0).dim a = 0}) (hs : ∀ t, (str 7 0).FLE t s.1)
    (t : Coord 3 0) : (str 3 0).FLE t (zigF s).1 := by
  revert s t; decide

/-- `f` is not frame-monotone: `s₂ ≼ s₄` but `t₂ ⋠ t₀`. -/
theorem not_zigF_mono :
    ¬ ∀ s t : {a : Coord 7 0 // (str 7 0).dim a = 0},
      (str 7 0).FLE s.1 t.1 → (str 3 0).FLE (zigF s).1 (zigF t).1 := by
  decide

/-- **AMS Lemma 2.1.53 fails for non-monotone functions.** No bordism `𝕋(7, 0) ⇸ 𝕋(3, 0)`
relates every singular `a` to `f a`: `s₂ ↦ t₂` and `s₄ ↦ t₀` cross, against bimonotonicity. -/
theorem not_isBordism_zigSing (R : Coord 7 0 → Coord 3 0 → Prop)
    (hR : ∀ a, (str 7 0).dim a = 0 → R a (zigSing a)) : ¬ IsBordism (str 7 0) (str 3 0) R :=
  fun h => h.bimono (a := ⟨2⟩) (a' := ⟨4⟩) (b := ⟨0⟩) (b' := ⟨2⟩) (by decide) (by decide)
    (hR ⟨2⟩ rfl) (hR ⟨4⟩ rfl)

/-- In particular `f`, which preserves singular endpoints (`zigF_lower`, `zigF_upper`), is the
singular map of no bordism. -/
theorem not_exists_bordism_sing_eq_zigF :
    ¬ ∃ B : Bordism (str 7 0) (str 3 0), B.sing = zigF := by
  rintro ⟨B, hB⟩
  exact not_isBordism_zigSing B.rel (fun a ha => by simpa [hB, zigF] using B.rel_sing ⟨a, ha⟩)
    B.isBordism

/-- The relation of the book's proof of Lemma 2.1.53 for `f`: a singular `a` relates to `f a`, a
regular `a` (whose neighbours `a - 1`, `a + 1` both exist, `T` being closed) to the `b` with
`f (a - 1) ≼ b ≼ f (a + 1)`. -/
def zigBookRel (a : Coord 7 0) (b : Coord 3 0) : Prop :=
  if a.idx.val % 2 = 0 then b.idx.val = zigIdx a.idx.val
  else zigIdx (a.idx.val - 1) ≤ b.idx.val ∧ b.idx.val ≤ zigIdx (a.idx.val + 1)

instance : DecidableRel zigBookRel := fun a b => by unfold zigBookRel; infer_instance

/-- The book's relation leaves the regular element `s₃` related to nothing, since `f s₄ ≺ f s₂`. -/
theorem not_zigBookRel_three (b : Coord 3 0) : ¬ zigBookRel ⟨3⟩ b := by
  revert b; decide

/-- Hence the book's relation for `f` is not a bordism (it is not even total). -/
theorem not_isBordism_zigBookRel : ¬ IsBordism (str 7 0) (str 3 0) zigBookRel :=
  not_isBordism_zigSing _ (by decide)

end Tests

end FCT.Truss
