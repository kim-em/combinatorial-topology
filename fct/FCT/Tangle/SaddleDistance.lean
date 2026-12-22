module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Greedy band moves and the saddle distance (Wei's thesis Lemma 6.17)

A matching of `2n` points is a fixed-point-free involution of `Fin (2 * n)`
(`FCT.Saddle.Matching`); it is non-crossing if no two of its chords cross
(`Matching.NonCrossing`).  A planar move (a saddle) re-pairs two chords `{a, f a}`, `{b, f b}` into
`{a, b}`, `{f a, f b}` (`Matching.rejoin`).  For matchings `f`, `g` let `c f g` be the number of
components of their union, i.e. of classes of points under `f` and `g` (`Matching.c`).

* One move changes `c f g` by at most one (`Matching.c_le_c_rejoin_add_one`, `Matching.c_rejoin_le_c_add_one`).
* If `f ≠ g` are non-crossing, an innermost chord of `f` not in `g` can be re-paired with its
  `g`-partner without creating crossings, and this raises `c f g` by one (`Matching.greedy_step`).
* Iterating, there are `n - c f g` planar moves from `f` to `g` (`greedy_band_moves`), and the
  distance between `f` and `g` in the graph of non-crossing matchings and planar moves is exactly
  `n - c f g` (`dist_moveGraph`).

Row GE21 of `docs/ReferenceResults.md` (W `BandMoves.greedy_band_moves`,
`Saddle/Distance.saddle_distance`, statements only).
-/

@[expose] public section

namespace FCT.Saddle

open Relation

/-! ### Counting classes of setoids -/

section Setoids

variable {α : Type*}

/-- `t` with the classes of `a` and `b` merged. -/
def addPair (t : Setoid α) (a b : α) : Setoid α where
  r x y := t x y ∨ (t x a ∧ t y b) ∨ (t x b ∧ t y a)
  iseqv := by
    refine ⟨fun x => Or.inl (t.refl x), fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (t.symm h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl (t.trans h h')
      · exact Or.inr (Or.inl ⟨t.trans h h1', h2'⟩)
      · exact Or.inr (Or.inr ⟨t.trans h h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1, t.trans (t.symm h') h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
      · exact Or.inl (t.trans h1 (t.symm h2'))
      · exact Or.inr (Or.inr ⟨h1, t.trans (t.symm h') h2⟩)
      · exact Or.inl (t.trans h1 (t.symm h2'))
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)

lemma le_addPair (t : Setoid α) (a b : α) : t ≤ addPair t a b := fun _ _ h => Or.inl h

lemma addPair_rel (t : Setoid α) (a b : α) : addPair t a b a b :=
  Or.inr (Or.inl ⟨t.refl a, t.refl b⟩)

/-- Coarser setoids have fewer classes. -/
lemma addPair_le {t t' : Setoid α} {a b : α} (h : t ≤ t') (hab : t' a b) : addPair t a b ≤ t' :=
  fun x y hr => by
    rcases hr with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h hr
    · exact t'.trans (h h1) (t'.trans hab (t'.symm (h h2)))
    · exact t'.trans (h h1) (t'.trans (t'.symm hab) (t'.symm (h h2)))

lemma card_quotient_le_of_le [Finite α] {t t' : Setoid α} (h : t ≤ t') :
    Nat.card (Quotient t') ≤ Nat.card (Quotient t) :=
  Nat.card_le_card_of_surjective (Quotient.map' id h) (by
    rintro ⟨x⟩; exact ⟨⟦x⟧, rfl⟩)

/-- **Merging two distinct classes removes exactly one class.** -/
lemma card_addPair [Finite α] {t : Setoid α} {a b : α} (hab : ¬ t a b) :
    Nat.card (Quotient (addPair t a b)) + 1 = Nat.card (Quotient t) := by
  classical
  have := Fintype.ofFinite α
  let π : {q : Quotient t // q ≠ ⟦b⟧} → Quotient (addPair t a b) :=
    fun q => Quotient.map' id (le_addPair t a b) q.1
  have hπ : Function.Bijective π := by
    constructor
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ h
      induction q₁ using Quotient.inductionOn
      induction q₂ using Quotient.inductionOn
      rename_i x y
      have h' : addPair t a b x y := Quotient.exact h
      refine Subtype.ext (Quotient.sound ?_)
      rcases h' with h' | ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · exact (h₂ (Quotient.sound h')).elim
      · exact (h₁ (Quotient.sound h')).elim
    · rintro ⟨y⟩
      by_cases hy : (⟦y⟧ : Quotient t) = ⟦b⟧
      · refine ⟨⟨⟦a⟧, fun h => hab (Quotient.exact h)⟩, Quotient.sound ?_⟩
        exact Or.inr (Or.inl ⟨t.refl a, Quotient.exact hy⟩)
      · exact ⟨⟨⟦y⟧, hy⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective π hπ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient t) := Fintype.card_pos_iff.2 ⟨⟦b⟧⟩
  omega

lemma card_le_card_addPair_add_one [Finite α] (t : Setoid α) (a b : α) :
    Nat.card (Quotient t) ≤ Nat.card (Quotient (addPair t a b)) + 1 := by
  by_cases h : t a b
  · have : addPair t a b = t := le_antisymm (fun x y hr => by
      rcases hr with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hr
      · exact t.trans h1 (t.trans h (t.symm h2))
      · exact t.trans h1 (t.trans (t.symm h) (t.symm h2))) (le_addPair t a b)
    rw [this]; omega
  · rw [← card_addPair h]

end Setoids

/-! ### Matchings -/

/-- A **matching** of `2n` points: a fixed-point-free involution of `Fin (2 * n)`. Its orbits are
the `n` chords. -/
structure Matching (n : ℕ) where
  /-- The partner of a point. -/
  toFun : Fin (2 * n) → Fin (2 * n)
  invol : ∀ x, toFun (toFun x) = x
  no_fix : ∀ x, toFun x ≠ x

namespace Matching

variable {n : ℕ}

instance : CoeFun (Matching n) fun _ => Fin (2 * n) → Fin (2 * n) := ⟨Matching.toFun⟩

@[simp] lemma apply_apply (f : Matching n) (x : Fin (2 * n)) : f (f x) = x := f.invol x

lemma apply_ne (f : Matching n) (x : Fin (2 * n)) : f x ≠ x := f.no_fix x

lemma injective (f : Matching n) : Function.Injective f := fun x y h => by
  rw [← f.apply_apply x, h, f.apply_apply]

@[ext] lemma ext {f g : Matching n} (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨f, _, _⟩ := f; obtain ⟨g, _, _⟩ := g
  congr; exact funext h

instance : DecidableEq (Matching n) := fun f g =>
  decidable_of_iff (∀ x, f x = g x) ⟨Matching.ext, fun h _ => h ▸ rfl⟩

/-! ### Chords that cross -/

/-- `c` lies strictly between `a` and `b`. -/
def Btw {m : ℕ} (a b c : Fin m) : Prop := min a.val b.val < c.val ∧ c.val < max a.val b.val

instance {m : ℕ} (a b c : Fin m) : Decidable (Btw a b c) := by unfold Btw; infer_instance

/-- The chords `{a, b}` and `{c, d}` **cross**: `c` and `d` are off `{a, b}`, and exactly one of
them lies between `a` and `b`. -/
def Crosses {m : ℕ} (a b c d : Fin m) : Prop :=
  c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ (Btw a b c ↔ ¬ Btw a b d)

instance {m : ℕ} (a b c d : Fin m) : Decidable (Crosses a b c d) := by
  unfold Crosses; infer_instance

lemma btw_comm {m : ℕ} (a b c : Fin m) : Btw a b c ↔ Btw b a c := by
  unfold Btw; rw [min_comm, max_comm]

lemma crosses_swap_left {m : ℕ} {a b c d : Fin m} : Crosses a b c d ↔ Crosses b a c d := by
  unfold Crosses; rw [btw_comm a b c, btw_comm a b d]; tauto

lemma crosses_swap_right {m : ℕ} {a b c d : Fin m} : Crosses a b c d ↔ Crosses a b d c := by
  unfold Crosses; tauto

lemma crosses_comm {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hcd : c ≠ d) :
    Crosses a b c d ↔ Crosses c d a b := by
  unfold Crosses Btw
  have := Fin.val_injective.ne hab
  have := Fin.val_injective.ne hcd
  simp only [ne_eq, ← Fin.val_inj]
  omega

/-- A matching is **non-crossing** (planar) if no two of its chords cross. -/
def NonCrossing (f : Matching n) : Prop := ∀ x y, ¬ Crosses x (f x) y (f y)

instance (f : Matching n) : Decidable (NonCrossing f) := by unfold NonCrossing; infer_instance

/-! ### Re-pairing two chords -/

/-- **Re-pairing two chords**: `a` with `b` and `f a` with `f b`, for `b` off the chord of `a`.
Every saddle move on the chords of `a` and `b` is of this form. -/
def rejoin (f : Matching n) (a b : Fin (2 * n)) (h₁ : b ≠ a) (h₂ : b ≠ f a) : Matching n where
  toFun x := if x = a then b else if x = b then a else if x = f a then f b
    else if x = f b then f a else f x
  invol x := by
    have := f.invol a; have := f.invol b; have := f.injective.ne h₁; have := f.injective.ne h₂
    have := f.no_fix a; have := f.no_fix b; have := f.invol x; have := f.no_fix x
    split_ifs <;> grind
  no_fix x := by
    have := f.invol a; have := f.invol b; have := f.injective.ne h₁; have := f.injective.ne h₂
    have := f.no_fix a; have := f.no_fix b; have := f.invol x; have := f.no_fix x
    split_ifs <;> grind

/-! ### The number of components of `f ∪ g` -/

/-- Points joined by chords of `f` and of `g`: the components of the closure `f ∪ g`. -/
def rel (f g : Matching n) : Setoid (Fin (2 * n)) := EqvGen.setoid fun x y => y = f x ∨ y = g x

/-- **The number `c f g` of components** of the closure `f ∪ g`. -/
noncomputable def c (f g : Matching n) : ℕ := Nat.card (Quotient (rel f g))

lemma rel_apply_left (f g : Matching n) (x : Fin (2 * n)) : rel f g x (f x) :=
  EqvGen.rel _ _ (Or.inl rfl)

lemma rel_apply_right (f g : Matching n) (x : Fin (2 * n)) : rel f g x (g x) :=
  EqvGen.rel _ _ (Or.inr rfl)

lemma rel_le {f g : Matching n} {t : Setoid (Fin (2 * n))} (hf : ∀ x, t x (f x))
    (hg : ∀ x, t x (g x)) : rel f g ≤ t := fun x y h => by
  change EqvGen _ x y at h
  induction h with
  | rel x y h => rcases h with rfl | rfl; exacts [hf x, hg x]
  | refl x => exact t.refl x
  | symm x y _ ih => exact t.symm ih
  | trans x y z _ _ ih ih' => exact t.trans ih ih'

/-- A set closed under `f` and `g` is a union of components. -/
lemma mem_iff_of_rel {f g : Matching n} {S : Set (Fin (2 * n))} (hf : ∀ x ∈ S, f x ∈ S)
    (hg : ∀ x ∈ S, g x ∈ S) {x y : Fin (2 * n)} (h : rel f g x y) : x ∈ S ↔ y ∈ S := by
  change EqvGen _ x y at h
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨hf x, fun h => f.apply_apply x ▸ hf _ h⟩
    · exact ⟨hg x, fun h => g.apply_apply x ▸ hg _ h⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

lemma c_le_of_le {f g f' g' : Matching n} (h : rel f g ≤ rel f' g') : c f' g' ≤ c f g :=
  card_quotient_le_of_le h

/-- The chords of `f` are its components with itself. -/
lemma rel_self_iff (f : Matching n) (x y : Fin (2 * n)) : rel f f x y ↔ y = x ∨ y = f x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (mem_iff_of_rel (S := {z | z = x ∨ z = f x}) (f := f) (g := f)
      (fun z hz => by rcases hz with rfl | rfl <;> simp) (fun z hz => by
        rcases hz with rfl | rfl <;> simp) h).1 (Or.inl rfl)
    exact this
  · rcases h with rfl | rfl
    · exact (rel f f).refl y
    · exact rel_apply_left f f x

/-- **A matching on `2n` points has `n` chords.** -/
lemma c_self (f : Matching n) : c f f = n := by
  classical
  have key : ∀ q : Quotient (rel f f), Fintype.card {x // (⟦x⟧ : Quotient (rel f f)) = q} = 2 := by
    rintro ⟨y⟩
    rw [Fintype.card_of_subtype ({y, f y} : Finset (Fin (2 * n))), Finset.card_pair (f.apply_ne y).symm]
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      change _ ↔ (⟦x⟧ : Quotient (rel f f)) = ⟦y⟧
      rw [Quotient.eq]
      rw [(rel f f).comm', rel_self_iff]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : Fin (2 * n) => (⟦x⟧ : Quotient (rel f f))))
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  simp only [key, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [c, Nat.card_eq_fintype_card]
  omega

lemma rel_self_le (f g : Matching n) : rel f f ≤ rel f g :=
  rel_le (rel_apply_left f g) (rel_apply_left f g)

/-- **At most `n` components.** -/
lemma c_le (f g : Matching n) : c f g ≤ n := by
  have := c_le_of_le (rel_self_le f g); rwa [c_self] at this

/-- **`n` components only for equal matchings.** -/
lemma c_lt_of_ne {f g : Matching n} (h : f ≠ g) : c f g < n := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra hc; push Not at hc; exact h (Matching.ext hc)
  have hn : ¬ rel f f x (g x) := by
    rw [rel_self_iff]
    rintro (h' | h')
    · exact g.apply_ne x h'
    · exact hx h'.symm
  have h1 := card_addPair hn
  have h2 := card_quotient_le_of_le (addPair_le (rel_self_le f g) (rel_apply_right f g x))
  rw [← c, c_self] at h1
  change c f g ≤ _ at h2
  omega

section Rejoin

variable (f : Matching n) {a b : Fin (2 * n)} (h₁ : b ≠ a) (h₂ : b ≠ f a)

lemma rejoin_apply_a : rejoin f a b h₁ h₂ a = b := by
  change (if a = a then b else _) = b
  simp

lemma rejoin_apply_b : rejoin f a b h₁ h₂ b = a := by
  change (if b = a then b else if b = b then a else _) = a
  simp only [h₁, ↓reduceIte]

lemma rejoin_apply_fa : rejoin f a b h₁ h₂ (f a) = f b := by
  change (if f a = a then b else if f a = b then a else if f a = f a then f b else _) = f b
  simp only [f.apply_ne a, Ne.symm h₂, ↓reduceIte]

lemma rejoin_apply_fb : rejoin f a b h₁ h₂ (f b) = f a := by
  have h₃ : f b ≠ a := fun h => h₂ (by rw [← h, apply_apply])
  have h₄ : f b ≠ f a := f.injective.ne h₁
  change (if f b = a then b else if f b = b then a else if f b = f a then f b else
    if f b = f b then f a else _) = f a
  simp only [h₃, f.apply_ne b, h₄, ↓reduceIte]

lemma rejoin_apply_of_ne {x : Fin (2 * n)} (ha : x ≠ a) (hb : x ≠ b) (hfa : x ≠ f a)
    (hfb : x ≠ f b) : rejoin f a b h₁ h₂ x = f x := by
  change (if x = a then b else if x = b then a else if x = f a then f b else
    if x = f b then f a else f x) = f x
  simp only [ha, hb, hfa, hfb, ↓reduceIte]

/-- The values of a re-pairing. -/
lemma rejoin_cases (u : Fin (2 * n)) :
    (u = a ∧ rejoin f a b h₁ h₂ u = b) ∨ (u = b ∧ rejoin f a b h₁ h₂ u = a) ∨
      (u = f a ∧ rejoin f a b h₁ h₂ u = f b) ∨ (u = f b ∧ rejoin f a b h₁ h₂ u = f a) ∨
      (u ≠ a ∧ u ≠ b ∧ u ≠ f a ∧ u ≠ f b ∧ rejoin f a b h₁ h₂ u = f u) := by
  by_cases e1 : u = a
  · exact Or.inl ⟨e1, by rw [e1]; exact rejoin_apply_a f _ _⟩
  by_cases e2 : u = b
  · exact Or.inr (Or.inl ⟨e2, by rw [e2]; exact rejoin_apply_b f _ _⟩)
  by_cases e3 : u = f a
  · exact Or.inr (Or.inr (Or.inl ⟨e3, by rw [e3]; exact rejoin_apply_fa f _ _⟩))
  by_cases e4 : u = f b
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e4, by rw [e4]; exact rejoin_apply_fb f _ _⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3, e4, rejoin_apply_of_ne f _ _ e1 e2 e3 e4⟩)))

variable (g : Matching n)

lemma rel_rejoin_le : rel (rejoin f a b h₁ h₂) g ≤ addPair (rel f g) a b := by
  refine rel_le (fun x => ?_) (fun x => le_addPair _ _ _ (rel_apply_right f g x))
  by_cases ha : x = a
  · subst ha; rw [rejoin_apply_a]; exact addPair_rel _ _ _
  by_cases hb : x = b
  · subst hb; rw [rejoin_apply_b]; exact (addPair _ _ _).symm (addPair_rel _ _ _)
  by_cases hfa : x = f a
  · subst hfa; rw [rejoin_apply_fa]
    exact Or.inr (Or.inl ⟨(rel f g).symm (rel_apply_left f g a),
      (rel f g).symm (rel_apply_left f g b)⟩)
  by_cases hfb : x = f b
  · subst hfb; rw [rejoin_apply_fb]
    exact Or.inr (Or.inr ⟨(rel f g).symm (rel_apply_left f g b),
      (rel f g).symm (rel_apply_left f g a)⟩)
  rw [rejoin_apply_of_ne f h₁ h₂ ha hb hfa hfb]
  exact le_addPair _ _ _ (rel_apply_left f g x)

lemma rel_le_rejoin : rel f g ≤ addPair (rel (rejoin f a b h₁ h₂) g) a (f a) := by
  set f' := rejoin f a b h₁ h₂
  have hb : rel f' g b a := by
    have := rel_apply_left f' g b; rwa [rejoin_apply_b] at this
  have hfb : rel f' g (f b) (f a) := by
    have := rel_apply_left f' g (f b); rwa [rejoin_apply_fb] at this
  refine rel_le (fun x => ?_) (fun x => le_addPair _ _ _ (rel_apply_right f' g x))
  by_cases ha : x = a
  · subst ha; exact addPair_rel _ _ _
  by_cases hfa : x = f a
  · subst hfa; rw [apply_apply]; exact (addPair _ _ _).symm (addPair_rel _ _ _)
  by_cases hb' : x = b
  · subst hb'; exact Or.inr (Or.inl ⟨hb, hfb⟩)
  by_cases hfb' : x = f b
  · subst hfb'; rw [apply_apply]; exact Or.inr (Or.inr ⟨hfb, hb⟩)
  have := rel_apply_left f' g x
  rw [rejoin_apply_of_ne f h₁ h₂ ha hb' hfa hfb'] at this
  exact le_addPair _ _ _ this

/-- **A move changes the number of components by at most one.** -/
lemma c_le_c_rejoin_add_one : c f g ≤ c (rejoin f a b h₁ h₂) g + 1 :=
  (card_le_card_addPair_add_one _ a b).trans
    (Nat.add_le_add_right (card_quotient_le_of_le (rel_rejoin_le f h₁ h₂ g)) 1)

lemma c_rejoin_le_c_add_one : c (rejoin f a b h₁ h₂) g ≤ c f g + 1 :=
  (card_le_card_addPair_add_one _ a (f a)).trans
    (Nat.add_le_add_right (card_quotient_le_of_le (rel_le_rejoin f h₁ h₂ g)) 1)

end Rejoin

/-! ### The greedy move -/

section Greedy

variable {f g : Matching n}

/-- The length of the chord of `g` at `x`. -/
def len (g : Matching n) (x : Fin (2 * n)) : ℕ := max x.val (g x).val - min x.val (g x).val

lemma ne_of_btw {m : ℕ} {a b c : Fin m} (h : Btw a b c) : c ≠ a ∧ c ≠ b := by
  unfold Btw at h
  exact ⟨fun e => by subst e; omega, fun e => by subst e; omega⟩

/-- A non-crossing matching maps the points inside a chord inside it. -/
lemma btw_apply_of_btw {g : Matching n} (hg : NonCrossing g) {x y : Fin (2 * n)}
    (hy : Btw x (g x) y) : Btw x (g x) (g y) := by
  obtain ⟨h1, h2⟩ := ne_of_btw hy
  by_contra hc
  refine hg x y ⟨h1, h2, fun e => h2 ?_, fun e => h1 (g.injective e), ⟨fun _ => hc, fun _ => hy⟩⟩
  rw [← e, apply_apply]

/-- **An innermost disagreeing chord**: a chord of `g` off `f` inside which `f` and `g`
agree. It is a shortest chord of `g` off `f`. -/
lemma exists_inner (hg : NonCrossing g) (hne : f ≠ g) :
    ∃ x, f x ≠ g x ∧ ∀ y, Btw x (g x) y → f y = g y := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra hc; push Not at hc; exact hne (Matching.ext hc)
  obtain ⟨z, hz, hmin⟩ := (Finset.univ.filter fun x => f x ≠ g x).exists_min_image (len g)
    ⟨x, by simpa using hx⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hmin
  refine ⟨z, hz, fun y hy => ?_⟩
  by_contra h
  have h1 := hmin y h
  have h2 := btw_apply_of_btw hg hy
  unfold len Btw at *
  omega

variable (hf : NonCrossing f) (hg : NonCrossing g) {x : Fin (2 * n)} (hx : f x ≠ g x)
  (hin : ∀ y, Btw x (g x) y → f y = g y)
include hg hin

/-- Inside an innermost disagreeing chord, `f` keeps points inside. -/
lemma btw_iff_btw_apply (v : Fin (2 * n)) : Btw x (g x) v ↔ Btw x (g x) (f v) := by
  constructor
  · intro h; rw [hin v h]; exact btw_apply_of_btw hg h
  · intro h
    have e := hin _ h
    rw [apply_apply] at e
    rw [e]; exact btw_apply_of_btw hg h

lemma not_crosses_inner (v : Fin (2 * n)) : ¬ Crosses x (g x) v (f v) := fun h => by
  have e := btw_iff_btw_apply hg hin v
  have := h.2.2.2.2
  tauto

lemma not_btw_apply_left : ¬ Btw x (g x) (f x) := fun h =>
  (ne_of_btw ((btw_iff_btw_apply hg hin x).2 h)).1 rfl

lemma not_btw_apply_right : ¬ Btw x (g x) (f (g x)) := fun h =>
  (ne_of_btw ((btw_iff_btw_apply hg hin (g x)).2 h)).2 rfl

include hf hx in
/-- The new outer chord `{f x, f (g x)}` crosses no chord of `f` off the four points. -/
lemma not_crosses_outer {v : Fin (2 * n)} (h1 : v ≠ x) (h2 : v ≠ g x) (h3 : v ≠ f x)
    (h4 : v ≠ f (g x)) : ¬ Crosses (f x) (f (g x)) v (f v) := by
  intro h
  have c1 := hf x v
  have c2 := hf (g x) v
  have i1 := btw_iff_btw_apply hg hin v
  have o1 := not_btw_apply_left hg hin
  have o2 := not_btw_apply_right hg hin
  have d1 : f v ≠ x := fun e => h3 (by rw [← e, apply_apply])
  have d2 : f v ≠ g x := fun e => h4 (by rw [← e, apply_apply])
  have d3 : f v ≠ f x := fun e => h1 (f.injective e)
  have d4 : f v ≠ f (g x) := fun e => h2 (f.injective e)
  have d5 : f x ≠ x := f.apply_ne x
  have d6 : f (g x) ≠ g x := f.apply_ne (g x)
  have d7 : f (g x) ≠ x := fun e => by
    have e' := congrArg f e; rw [apply_apply] at e'; exact hx e'.symm
  have d8 : g x ≠ x := g.apply_ne x
  have d9 : f v ≠ v := f.apply_ne v
  simp only [Crosses, Btw, ne_eq, ← Fin.val_inj] at *
  omega

omit hg hin in
lemma crosses_variants {m : ℕ} {a b c d : Fin m} (h : Crosses a b c d) :
    Crosses b a c d ∧ Crosses a b d c ∧ Crosses b a d c :=
  ⟨crosses_swap_left.1 h, crosses_swap_right.1 h, crosses_swap_left.1 (crosses_swap_right.1 h)⟩

include hf hx in
/-- **The greedy move is planar**: re-pairing at an innermost disagreeing chord. -/
theorem nonCrossing_rejoin_inner :
    NonCrossing (rejoin f x (g x) (g.apply_ne x) (Ne.symm hx)) := by
  set f' := rejoin f x (g x) (g.apply_ne x) (Ne.symm hx)
  have d1 : f x ≠ x := f.apply_ne x
  have d2 : f (g x) ≠ x := fun e => by
    have e' := congrArg f e; rw [apply_apply] at e'; exact hx e'.symm
  have cls := rejoin_cases f (g.apply_ne x) (Ne.symm hx)
  have inner := not_crosses_inner hg hin
  have outer := fun {v} => not_crosses_outer hf hg hx hin (v := v)
  have o1 := not_btw_apply_left hg hin
  have o2 := not_btw_apply_right hg hin
  have hss : ¬ Crosses x (g x) (f x) (f (g x)) := fun h => o1 (h.2.2.2.2.2 o2)
  intro u v hc
  have hc' := (crosses_comm (f'.apply_ne u).symm (f'.apply_ne v).symm).1 hc
  rcases cls u with ⟨hu1, hu⟩ | ⟨hu1, hu⟩ | ⟨hu1, hu⟩ | ⟨hu1, hu⟩ | ⟨u1, u2, u3, u4, hu⟩ <;>
  rcases cls v with ⟨hv1, hv⟩ | ⟨hv1, hv⟩ | ⟨hv1, hv⟩ | ⟨hv1, hv⟩ | ⟨v1, v2, v3, v4, hv⟩ <;>
  rw [hu, hv] at hc hc' <;> (try rw [hu1] at hc hc') <;> (try rw [hv1] at hc hc') <;>
  obtain ⟨hc1, hc2, hc3⟩ := crosses_variants hc <;>
  obtain ⟨hc1', hc2', hc3'⟩ := crosses_variants hc' <;>
  first
  | exact hf _ _ hc
  | exact inner _ hc | exact inner _ hc1 | exact inner _ hc' | exact inner _ hc1'
  | exact outer v1 v2 v3 v4 hc | exact outer v1 v2 v3 v4 hc1
  | exact outer u1 u2 u3 u4 hc' | exact outer u1 u2 u3 u4 hc1'
  | exact hc.1 rfl | exact hc.2.1 rfl
  | exact hss hc | exact hss hc2 | exact hss hc1 | exact hss hc3
  | exact hss hc' | exact hss hc2' | exact hss hc1' | exact hss hc3'

omit hg in
include hx in
/-- **The greedy move raises the number of components by one**: the new chord `{x, g x}` is a
component of its own, cut from the component of `x`. -/
theorem c_rejoin_inner : c (rejoin f x (g x) (g.apply_ne x) (Ne.symm hx)) g = c f g + 1 := by
  set f' := rejoin f x (g x) (g.apply_ne x) (Ne.symm hx)
  have hle : rel f' g ≤ rel f g := by
    refine rel_le (fun u => ?_) (rel_apply_right f g)
    have rx := rel_apply_right f g x
    have rfx := rel_apply_left f g x
    have rfy := rel_apply_left f g (g x)
    rcases rejoin_cases f (g.apply_ne x) (Ne.symm hx) u with
      ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h] <;> (try rw [e])
    · exact rx
    · exact (rel f g).symm rx
    · exact (rel f g).trans ((rel f g).symm rfx) ((rel f g).trans rx rfy)
    · exact (rel f g).trans ((rel f g).symm rfy) ((rel f g).trans ((rel f g).symm rx) rfx)
    · exact rel_apply_left f g u
  have hn : ¬ rel f' g x (f x) := fun h => by
    have hS := (mem_iff_of_rel (S := {z | z = x ∨ z = g x}) (f := f') (g := g) (fun z hz => by
      rcases hz with rfl | rfl
      · exact Or.inr (rejoin_apply_a f _ _)
      · exact Or.inl (rejoin_apply_b f _ _)) (fun z hz => by
      rcases hz with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (g.apply_apply x)) h).1 (Or.inl rfl)
    rcases hS with e | e
    · exact f.apply_ne x e
    · exact hx e
  have h1 := card_addPair hn
  have h2 := card_quotient_le_of_le (addPair_le hle (rel_apply_left f g x))
  change _ + 1 = c f' g at h1
  change c f g ≤ _ at h2
  have h3 : c f' g ≤ c f g + 1 := c_rejoin_le_c_add_one f (g.apply_ne x) (Ne.symm hx) g
  omega

omit hin in
include hf in
/-- **The greedy step** (Wei's thesis Lemma 6.17): if `f ≠ g` are non-crossing, some planar
move on `f` raises the number of components of `f ∪ g` by one. -/
theorem greedy_step (hne : f ≠ g) : ∃ a b h₁ h₂, NonCrossing (rejoin f a b h₁ h₂) ∧
    c (rejoin f a b h₁ h₂) g = c f g + 1 := by
  obtain ⟨x, hx, hin⟩ := exists_inner hg hne
  exact ⟨x, g x, g.apply_ne x, Ne.symm hx, nonCrossing_rejoin_inner hf hg hx hin,
    c_rejoin_inner hx hin⟩

end Greedy

end Matching

/-! ### The move graph and the saddle distance -/

open Matching

/-- The non-crossing matchings of `2n` points. -/
abbrev NCMatching (n : ℕ) : Type := {f : Matching n // NonCrossing f}

/-- **The move graph** (Wei's thesis §6): non-crossing matchings, adjacent when one is obtained
from the other by re-pairing two chords (a planar saddle). -/
def moveGraph (n : ℕ) : SimpleGraph (NCMatching n) :=
  SimpleGraph.fromRel fun f f' => ∃ a b h₁ h₂, f'.val = rejoin f.val a b h₁ h₂

variable {n : ℕ}

lemma moveGraph_adj_rejoin (f : NCMatching n) {a b : Fin (2 * n)} (h₁ : b ≠ a) (h₂ : b ≠ f.val a)
    (h : NonCrossing (rejoin f.val a b h₁ h₂)) : (moveGraph n).Adj f ⟨_, h⟩ := by
  refine ⟨fun e => ?_, Or.inl ⟨a, b, h₁, h₂, rfl⟩⟩
  have := congrArg (fun k : NCMatching n => k.val a) e
  simp only [rejoin_apply_a] at this
  exact h₂ this.symm

/-- Adjacent matchings differ by at most one in their number of components with `g`. -/
lemma c_le_of_adj {f f' : NCMatching n} (h : (moveGraph n).Adj f f') (g : Matching n) :
    c f.val g ≤ c f'.val g + 1 := by
  rcases h.2 with ⟨a, b, h₁, h₂, e⟩ | ⟨a, b, h₁, h₂, e⟩
  · rw [e]; exact c_le_c_rejoin_add_one _ _ _ g
  · rw [e]; exact c_rejoin_le_c_add_one _ _ _ g

/-- **Lower bound**: every path from `f` to `g` has at least `n - c f g` moves. -/
lemma sub_c_le_length {f g : NCMatching n} (w : (moveGraph n).Walk f g) :
    n - c f.val g.val ≤ w.length := by
  induction w with
  | nil => rw [c_self]; simp
  | @cons u v w h p ih =>
    have := c_le_of_adj h.symm w.val
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- **The greedy band moves** (Wei's thesis Lemma 6.17): from `f` to `g` there is a sequence of
`n - c f g` planar moves, each raising the number of components with `g` by one. -/
theorem greedy_band_moves (f g : NCMatching n) :
    ∃ s : Fin (n - c f.val g.val + 1) → NCMatching n, s 0 = f ∧
      s (Fin.last _) = g ∧ ∀ k : Fin (n - c f.val g.val), (moveGraph n).Adj (s k.castSucc) (s k.succ) ∧
        c (s k.succ).val g.val = c (s k.castSucc).val g.val + 1 := by
  suffices ∀ d (f : NCMatching n), n - c f.val g.val = d → ∃ s : Fin (d + 1) → NCMatching n,
      s 0 = f ∧ s (Fin.last _) = g ∧ ∀ k : Fin d, (moveGraph n).Adj (s k.castSucc) (s k.succ) ∧
        c (s k.succ).val g.val = c (s k.castSucc).val g.val + 1 from this _ f rfl
  intro d
  induction d with
  | zero =>
    intro f hd
    have : f = g := by
      by_contra hne
      have := c_lt_of_ne (fun e => hne (Subtype.ext e))
      omega
    exact ⟨fun _ => f, rfl, this, fun k => k.elim0⟩
  | succ d ih =>
    intro f hd
    have hne : f.val ≠ g.val := fun e => by rw [e, c_self] at hd; omega
    obtain ⟨a, b, h₁, h₂, hnc, hc⟩ := greedy_step f.2 g.2 hne
    obtain ⟨s, h0, hl, hs⟩ := ih ⟨_, hnc⟩ (by
      change n - c (rejoin f.val a b h₁ h₂) g.val = d
      have := c_le (rejoin f.val a b h₁ h₂) g.val
      omega)
    refine ⟨Fin.cons f s, rfl, by rw [← hl]; rfl, fun k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨?_, ?_⟩
      · change (moveGraph n).Adj f (s 0); rw [h0]; exact moveGraph_adj_rejoin f h₁ h₂ hnc
      · change c (s 0).val g.val = c f.val g.val + 1; rw [h0]; exact hc
    · exact hs j

/-- A walk along a sequence of adjacent vertices. -/
lemma exists_walk_of_seq {V : Type*} {G : SimpleGraph V} : ∀ {d : ℕ} (s : Fin (d + 1) → V),
    (∀ k : Fin d, G.Adj (s k.castSucc) (s k.succ)) →
      ∃ w : G.Walk (s 0) (s (Fin.last d)), w.length = d
  | 0, s, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | d + 1, s, h => by
    obtain ⟨w, hw⟩ := exists_walk_of_seq (fun k : Fin (d + 1) => s k.succ) fun k => h k.succ
    have h0 := h 0
    rw [Fin.castSucc_zero] at h0
    exact ⟨.cons h0 w, by simp only [SimpleGraph.Walk.length_cons, hw]⟩

/-- **The saddle distance** (Wei's thesis Lemma 6.17): the distance between non-crossing matchings
of `2n` points in the move graph is `n - c f g`. -/
theorem dist_moveGraph (f g : NCMatching n) : (moveGraph n).dist f g = n - c f.val g.val := by
  obtain ⟨s, h0, hl, hs⟩ := greedy_band_moves f g
  have key : ∃ w : (moveGraph n).Walk f g, w.length = n - c f.val g.val := by
    obtain ⟨w, hw⟩ := exists_walk_of_seq s fun k => (hs k).1
    exact ⟨w.copy h0 hl, by rw [SimpleGraph.Walk.length_copy, hw]⟩
  obtain ⟨w, hw⟩ := key
  refine le_antisymm (hw ▸ SimpleGraph.dist_le w) ?_
  obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
  rw [← hw']
  exact sub_c_le_length w'

end FCT.Saddle