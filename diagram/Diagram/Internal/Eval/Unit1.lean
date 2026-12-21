module

public import Diagram.Internal.Eval.IdLevel

/-!
# Diagram.Internal.Eval.Unit1 — a unit strand through a rewrite (PLAN §7.1 K1, §7.2 N4)

A rewrite whose cones avoid a marked cospan `x` of its domain word (no cone source contains `x`
and no cone target is `x`) carries `x` to a marked cospan of its codomain. Deleting the marked
cospan from both words, and lowering the index of every cone to its right, gives a rewrite between
the shorter words.

* `dropC P ks`: lower by one the index of every cone with index `> P`.
* `posF pos q ks`, `posB pos q ks`: where a forward (backward) splice from offset `pos` takes the
  marked cospan at relative position `q` of its input.
* `spliceFwd_drop`, `spliceBwd_drop`: splicing commutes with deleting the marked cospan.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core


section Lists

variable {α : Type}

theorem drop_mark (u v : List α) (x : α) {g : Nat} (hg : u.length < g) :
    (u ++ x :: v).drop g = (u ++ v).drop (g - 1) := by
  induction u generalizing g with
  | nil =>
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
    simp
  | cons a u ih =>
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
    simp only [List.cons_append, List.drop_succ_cons, Nat.add_sub_cancel]
    rw [ih (by simp at hg; omega)]
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
    simp

theorem take_mark (u v : List α) (x : α) {g : Nat} (hg : u.length < g) :
    (u ++ x :: v).take g = u ++ x :: v.take (g - 1 - u.length) ∧
      (u ++ v).take (g - 1) = u ++ v.take (g - 1 - u.length) := by
  constructor
  · rw [List.take_append, List.take_of_length_le (by omega),
      show g - u.length = (g - 1 - u.length) + 1 by omega, List.take_succ_cons]
  · rw [List.take_append, List.take_of_length_le (by omega)]

theorem mem_block (u v : List α) (x : α) {g l : Nat} (h1 : g ≤ u.length) (h2 : u.length < g + l) :
    x ∈ ((u ++ x :: v).drop g).take l := by
  rw [List.drop_append_of_le_length h1, List.take_append]
  apply List.mem_append_right
  rw [show l - (u.drop g).length = (l - (u.drop g).length - 1) + 1 by simp; omega,
    List.take_succ_cons]
  exact List.mem_cons_self

end Lists

section Splice

variable {D R : Type} (o : LevelOps D R)

/-- Lower the index of a cone by one. -/
def Cone.dec (k : Cone R) : Cone R := { k with index := k.index - 1 }

/-- Lower by one the index of every cone strictly to the right of position `P`. -/
def dropC (P : Nat) (ks : List (Cone R)) : List (Cone R) :=
  ks.map fun k => if P < k.index then Cone.dec k else k

/-- A cone avoids `x`: its source does not contain `x`, and its target is not `x`. -/
def AvoidC (x : Cospan R) (k : Cone R) : Prop := x ∉ k.body.source ∧ k.body.target ≠ x

/-- Where a forward splice from offset `pos` takes the cospan at relative position `q` of its
input (relative to the output). -/
def posF : Nat → Nat → List (Cone R) → Nat
  | _, q, [] => q
  | pos, q, k :: ks =>
    if k.index - pos + k.body.source.length ≤ q then
      k.index - pos + 1 + posF (k.index + k.body.source.length) (q - (k.index - pos) -
        k.body.source.length) ks
    else q

/-- Where a backward splice from offset `pos` takes the cospan at relative position `q` of its
input (relative to the output). -/
def posB : Nat → Nat → List (Cone R) → Nat
  | _, q, [] => q
  | pos, q, k :: ks =>
    if k.index - pos < q then
      k.index - pos + k.body.source.length + posB (k.index + k.body.source.length)
        (q - (k.index - pos) - 1) ks
    else q

theorem dropC_cons (P : Nat) (k : Cone R) (ks : List (Cone R)) :
    dropC P (k :: ks) = (if P < k.index then Cone.dec k else k) :: dropC P ks := rfl

theorem dropC_all {P : Nat} {ks : List (Cone R)} (h : ∀ k ∈ ks, P < k.index) :
    dropC P ks = ks.map Cone.dec := by
  unfold dropC
  apply List.map_congr_left
  intro k hk
  rw [ite_eq_left_iff.mpr (fun hn => absurd (h k hk) hn)]

theorem spliceFwd_index : ∀ (ks : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceFwd o pos ks cs = .ok cs' → ∀ k ∈ ks, pos ≤ k.index
  | [], _, _, _, _ => by simp
  | c :: ks, pos, cs, cs', h => by
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, -⟩ := bind_ok.mp h
    have ih := spliceFwd_index ks _ _ _ htl
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · have := ih k hk; omega

theorem spliceBwd_index : ∀ (ks : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceBwd o pos ks cs = .ok cs' → ∀ k ∈ ks, pos ≤ k.index
  | [], _, _, _, _ => by simp
  | c :: ks, pos, cs, cs', h => by
    simp only [spliceBwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    rcases hdr : cs.drop (c.index - pos) with _ | ⟨t, rest⟩
    · rw [hdr] at h; simp [raise] at h
    rw [hdr] at h
    simp only at h
    by_cases h3 : cs.length < c.index - pos + 1 ∨ t ≠ c.body.target
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, -⟩ := bind_ok.mp h
    have ih := spliceBwd_index ks _ _ _ htl
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · have := ih k hk; omega

/-- Lowering every index and the offset by one does not change a forward splice. -/
theorem spliceFwd_dec : ∀ (ks : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceFwd o (pos + 1) ks cs = .ok cs' → spliceFwd o pos (ks.map Cone.dec) cs = .ok cs'
  | [], _, _, _, h => h
  | c :: ks, pos, cs, cs', h => by
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos + 1
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : cs.length < c.index - (pos + 1) + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : (cs.drop (c.index - (pos + 1))).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    have e1 : (Cone.dec c).index - pos = c.index - (pos + 1) := by simp only [Cone.dec]; omega
    have e2 : (Cone.dec c).index + c.body.source.length + 1 = c.index + c.body.source.length := by
      simp only [Cone.dec]; omega
    have ih := spliceFwd_dec ks _ _ _ (e2 ▸ htl)
    simp only [List.map_cons, spliceFwd]
    have h1' : ¬ (Cone.dec c).index < pos := by simp only [Cone.dec]; omega
    simp only [Cone.dec] at e1 e2 h1' ih ⊢
    simp only [h1', ↓reduceIte, e1, h2, h3, ih]
    exact h

/-- Lowering every index and the offset by one does not change a backward splice. -/
theorem spliceBwd_dec : ∀ (ks : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceBwd o (pos + 1) ks cs = .ok cs' → spliceBwd o pos (ks.map Cone.dec) cs = .ok cs'
  | [], _, _, _, h => h
  | c :: ks, pos, cs, cs', h => by
    simp only [spliceBwd] at h
    by_cases h1 : c.index < pos + 1
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    rcases hdr : cs.drop (c.index - (pos + 1)) with _ | ⟨t, rest⟩
    · rw [hdr] at h; simp [raise] at h
    rw [hdr] at h
    simp only at h
    by_cases h3 : cs.length < c.index - (pos + 1) + 1 ∨ t ≠ c.body.target
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    have e1 : (Cone.dec c).index - pos = c.index - (pos + 1) := by simp only [Cone.dec]; omega
    have e2 : (Cone.dec c).index + c.body.source.length + 1 = c.index + c.body.source.length := by
      simp only [Cone.dec]; omega
    have ih := spliceBwd_dec ks _ _ _ (e2 ▸ htl)
    simp only [List.map_cons, spliceBwd]
    have h1' : ¬ (Cone.dec c).index < pos := by simp only [Cone.dec]; omega
    simp only [Cone.dec] at e1 e2 h1' ih ⊢
    simp only [h1', ↓reduceIte, e1, hdr, h3, ih]
    exact h

/-- **A forward splice carries the marked cospan**, and commutes with deleting it. -/
theorem spliceFwd_drop (x : Cospan R) : ∀ (ks : List (Cone R)) (pos : Nat)
    (u v out : List (Cospan R)), (∀ k ∈ ks, AvoidC x k) →
    spliceFwd o pos ks (u ++ x :: v) = .ok out →
    ∃ o₁ o₂, out = o₁ ++ x :: o₂ ∧ o₁.length = posF pos u.length ks ∧
      spliceFwd o pos (dropC (pos + u.length) ks) (u ++ v) = .ok (o₁ ++ o₂)
  | [], pos, u, v, out, _, h => ⟨u, v, (Except.ok.inj h).symm, rfl, rfl⟩
  | c :: ks, pos, u, v, out, hA, h => by
    have hidx := spliceFwd_index o _ _ _ _ h
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : (u ++ x :: v).length < c.index - pos + c.body.source.length
    · simp only [h2, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : ((u ++ x :: v).drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp only [h3, ne_eq, not_false_eq_true, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hA' : ∀ k ∈ ks, AvoidC x k := fun k hk => hA k (List.mem_cons_of_mem _ hk)
    simp only [ne_eq, not_not] at h3
    by_cases hc : c.index - pos + c.body.source.length ≤ u.length
    · have ed : (u ++ x :: v).drop (c.index - pos) = u.drop (c.index - pos) ++ x :: v :=
        List.drop_append_of_le_length (by omega)
      have ed2 : (u.drop (c.index - pos) ++ x :: v).drop c.body.source.length =
          (u.drop (c.index - pos)).drop c.body.source.length ++ x :: v :=
        List.drop_append_of_le_length (by simp; omega)
      rw [ed, ed2] at htl
      obtain ⟨o₁, o₂, rfl, hlen, hs⟩ := spliceFwd_drop x ks _ _ _ _ hA' htl
      have ep : c.index + c.body.source.length +
          ((u.drop (c.index - pos)).drop c.body.source.length).length = pos + u.length := by
        simp; omega
      rw [ep] at hs
      refine ⟨u.take (c.index - pos) ++ c.body.target :: o₁, o₂, ?_, ?_, ?_⟩
      · simp [List.take_append_of_le_length (show c.index - pos ≤ u.length by omega)]
      · have hl' : ((u.drop (c.index - pos)).drop c.body.source.length).length =
            u.length - (c.index - pos) - c.body.source.length := by simp; omega
        simp only [posF, if_pos hc, List.length_append, List.length_take, List.length_cons, hlen,
          hl']
        rw [Nat.min_eq_left (by omega)]
        omega
      · rw [dropC_cons, if_neg (by omega)]
        simp only [spliceFwd]
        have h2' : ¬ (u ++ v).length < c.index - pos + c.body.source.length := by simp; omega
        have ed' : (u ++ v).drop (c.index - pos) = u.drop (c.index - pos) ++ v :=
          List.drop_append_of_le_length (by omega)
        have et' : (u.drop (c.index - pos) ++ v).take c.body.source.length =
            (u.drop (c.index - pos)).take c.body.source.length :=
          List.take_append_of_le_length (by simp; omega)
        have et : (u.drop (c.index - pos) ++ x :: v).take c.body.source.length =
            (u.drop (c.index - pos)).take c.body.source.length :=
          List.take_append_of_le_length (by simp; omega)
        have ed2' : (u.drop (c.index - pos) ++ v).drop c.body.source.length =
            (u.drop (c.index - pos)).drop c.body.source.length ++ v :=
          List.drop_append_of_le_length (by simp; omega)
        rw [ed, et] at h3
        simp only [h1, ↓reduceIte, h2', ed', et', h3, ne_eq, not_true_eq_false, ed2', hs,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        simp [List.take_append_of_le_length (show c.index - pos ≤ u.length by omega)]
    · have hg : u.length < c.index - pos := by
        by_contra hg
        exact (hA c List.mem_cons_self).1 (h3 ▸ mem_block u v x (by omega) (by omega))
      obtain ⟨tk, tk'⟩ := take_mark u v x hg
      refine ⟨u, v.take (c.index - pos - 1 - u.length) ++ c.body.target :: tl, ?_, ?_, ?_⟩
      · rw [tk]; simp
      · simp only [posF, if_neg hc]
      · have hall : ∀ k ∈ c :: ks, pos + u.length < k.index := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · have := spliceFwd_index o _ _ _ _ htl k hk; omega
        rw [dropC_all hall]
        apply spliceFwd_dec
        simp only [spliceFwd]
        have h1' : ¬ c.index < pos + 1 := by omega
        have h2' : ¬ (u ++ v).length < c.index - (pos + 1) + c.body.source.length := by
          simp at h2 ⊢; omega
        have ed : (u ++ v).drop (c.index - (pos + 1)) = (u ++ x :: v).drop (c.index - pos) := by
          rw [drop_mark u v x hg]; congr 1
        have et : (u ++ v).take (c.index - (pos + 1)) = u ++ v.take (c.index - pos - 1 - u.length) := by
          rw [show c.index - (pos + 1) = c.index - pos - 1 by omega]
          try exact tk'
        simp only [h1', ↓reduceIte, h2', ed, h3, ne_eq, not_true_eq_false, htl, et,
          bind, Except.bind, pure, Except.pure, List.append_assoc]

/-- **A backward splice carries the marked cospan**, and commutes with deleting it. The
forward position of its image is where it came from. -/
theorem spliceBwd_drop (x : Cospan R) : ∀ (ks : List (Cone R)) (pos : Nat)
    (u v out : List (Cospan R)), (∀ k ∈ ks, AvoidC x k) →
    spliceBwd o pos ks (u ++ x :: v) = .ok out →
    ∃ o₁ o₂, out = o₁ ++ x :: o₂ ∧ o₁.length = posB pos u.length ks ∧
      posF pos o₁.length ks = u.length ∧
      spliceBwd o pos (dropC (pos + o₁.length) ks) (u ++ v) = .ok (o₁ ++ o₂)
  | [], pos, u, v, out, _, h => ⟨u, v, (Except.ok.inj h).symm, rfl, rfl, rfl⟩
  | c :: ks, pos, u, v, out, hA, h => by
    simp only [spliceBwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    rcases hdr : (u ++ x :: v).drop (c.index - pos) with _ | ⟨t, rest⟩
    · rw [hdr] at h; simp [raise] at h
    rw [hdr] at h
    simp only at h
    by_cases h3 : (u ++ x :: v).length < c.index - pos + 1 ∨ t ≠ c.body.target
    · simp only [h3, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hA' : ∀ k ∈ ks, AvoidC x k := fun k hk => hA k (List.mem_cons_of_mem _ hk)
    simp only [not_or, not_lt, ne_eq, not_not] at h3
    by_cases hc : c.index - pos < u.length
    · obtain ⟨t', u', hu⟩ : ∃ t' u', u.drop (c.index - pos) = t' :: u' := by
        rcases h' : u.drop (c.index - pos) with _ | ⟨t', u'⟩
        · have := congrArg List.length h'; simp at this; omega
        · exact ⟨t', u', rfl⟩
      have ed : (u ++ x :: v).drop (c.index - pos) = t' :: (u' ++ x :: v) := by
        rw [List.drop_append_of_le_length (by omega), hu]; rfl
      rw [ed] at hdr
      obtain ⟨rfl, rfl⟩ := List.cons.inj hdr
      have hu' : u'.length = u.length - (c.index - pos) - 1 := by
        have := congrArg List.length hu; simp at this; omega
      obtain ⟨o₁, o₂, rfl, hlen, hF, hs⟩ := spliceBwd_drop x ks _ _ _ _ hA' htl
      have hlo : (u.take (c.index - pos) ++ c.body.source ++ o₁).length =
          c.index - pos + c.body.source.length + o₁.length := by
        simp; omega
      refine ⟨u.take (c.index - pos) ++ c.body.source ++ o₁, o₂, ?_, ?_, ?_, ?_⟩
      · simp [List.take_append_of_le_length (show c.index - pos ≤ u.length by omega)]
      · rw [hlo]; simp only [posB, if_pos hc, hlen, hu']
      · rw [hlo]; simp only [posF, if_pos (show c.index - pos + c.body.source.length ≤
          c.index - pos + c.body.source.length + o₁.length by omega)]
        rw [show c.index - pos + c.body.source.length + o₁.length - (c.index - pos) -
          c.body.source.length = o₁.length by omega, hF]
        omega
      · rw [hlo, dropC_cons, if_neg (by omega)]
        simp only [spliceBwd]
        have ed' : (u ++ v).drop (c.index - pos) = t' :: (u' ++ v) := by
          rw [List.drop_append_of_le_length (by omega), hu]; rfl
        have h3' : ¬ ((u ++ v).length < c.index - pos + 1 ∨ t' ≠ c.body.target) := by
          simp only [List.length_append, not_or, not_lt, ne_eq, not_not]
          exact ⟨by omega, h3.2⟩
        rw [show pos + (c.index - pos + c.body.source.length + o₁.length) =
          c.index + c.body.source.length + o₁.length by omega]
        simp only [h1, ↓reduceIte, ed', h3', hs, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq]
        simp [List.take_append_of_le_length (show c.index - pos ≤ u.length by omega)]
    · have hg : u.length < c.index - pos := by
        by_contra hg
        have e : c.index - pos = u.length := by omega
        rw [e, List.drop_left'  rfl] at hdr
        obtain ⟨rfl, -⟩ := List.cons.inj hdr
        exact (hA c List.mem_cons_self).2 h3.2.symm
      obtain ⟨tk, tk'⟩ := take_mark u v x hg
      refine ⟨u, v.take (c.index - pos - 1 - u.length) ++ c.body.source ++ tl, ?_, ?_, ?_, ?_⟩
      · rw [tk]; simp
      · simp only [posB, if_neg hc]
      · simp only [posF]; rw [if_neg (by omega)]
      · have hall : ∀ k ∈ c :: ks, pos + u.length < k.index := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · have := spliceBwd_index o _ _ _ _ htl k hk; omega
        rw [dropC_all hall]
        apply spliceBwd_dec
        simp only [spliceBwd]
        have h1' : ¬ c.index < pos + 1 := by omega
        have ed : (u ++ v).drop (c.index - (pos + 1)) = t :: rest := by
          rw [← hdr, drop_mark u v x hg]; congr 1
        have h3' : ¬ ((u ++ v).length < c.index - (pos + 1) + 1 ∨ t ≠ c.body.target) := by
          simp only [List.length_append, not_or, not_lt, ne_eq, not_not]
          simp only [List.length_append, List.length_cons] at h3
          exact ⟨by omega, h3.2⟩
        have et : (u ++ v).take (c.index - (pos + 1)) = u ++ v.take (c.index - pos - 1 - u.length) := by
          rw [show c.index - (pos + 1) = c.index - pos - 1 by omega]
          try exact tk'
        simp only [h1', ↓reduceIte, ed, h3', htl, et, bind, Except.bind, pure, Except.pure,
          List.append_assoc]

end Splice

/-! ## Cone checks read the slices at their own positions -/

section Cones

variable {D R : Type} {o : LevelOps D R}

theorem nth?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat), nth? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [nth?, nth?_eq_getElem? l i]

theorem checkWitness_congr {sl sl' : List D} {ci ci' p p' : Nat} {w : R} {ts : D}
    (h : nth? sl p = nth? sl' p') (hw : checkWitness o sl ci p w ts = .ok ()) :
    checkWitness o sl' ci' p' w ts = .ok () := by
  unfold checkWitness nthE at *
  rw [← h]
  rcases hn : nth? sl p with _ | a
  · rw [hn] at hw; simp [raise, bind, Except.bind] at hw
  · rw [hn] at hw
    simp only [bind, Except.bind] at hw ⊢
    rcases hc : o.checkR w a with e | b
    · rw [hc] at hw; cases hw
    · rw [hc] at hw
      simp only at hw ⊢
      split_ifs at hw ⊢ with h1
      · cases hw
      · rfl

theorem nthE_congr {sl sl' : List D} {p p' i : Nat} {a : D} (h : nth? sl p = nth? sl' p')
    (ha : nthE i sl p = .ok a) : nthE i sl' p' = .ok a := by
  unfold nthE at *
  rw [← h]
  rcases hn : nth? sl p with _ | b
  · rw [hn] at ha; simp [raise] at ha
  · rw [hn] at ha; exact ha

/-- `coneSteps` reads the slices between its first and last positions only. -/
theorem coneSteps_shift {sl sl' : List D} {ci ci' base base' : Nat} {ts : D} (d : Nat)
    (hb : base = base' + d) : ∀ (cs : List (Cospan R)) (j : Nat) (ss rs : List R),
    (∀ q, 2 * (base + j) ≤ q → q ≤ 2 * (base + j + cs.length) → nth? sl q = nth? sl' (q - 2 * d)) →
    coneSteps o sl ci base ts j cs ss rs = .ok () → coneSteps o sl' ci' base' ts j cs ss rs = .ok ()
  | [], j, ss, rs, h, hw => by
    match ss, rs with
    | [], [r] =>
      simp only [coneSteps] at hw ⊢
      exact checkWitness_congr ((h _ (le_refl _) (by simp)).trans (by congr 1; omega)) hw
    | [], [] => simp [coneSteps, raise] at hw
    | [], _ :: _ :: _ => simp [coneSteps, raise] at hw
    | _ :: _, _ => simp [coneSteps, raise] at hw
  | c :: cs, j, ss, rs, h, hw => by
    match ss, rs with
    | s :: ss, r :: r' :: rs =>
      simp only [coneSteps] at hw ⊢
      have e0 : 2 * (base' + j) = 2 * (base + j) - 2 * d := by omega
      have e1 : 2 * (base' + j) + 1 = 2 * (base + j) + 1 - 2 * d := by omega
      have e2 : 2 * (base' + j + 1) = 2 * (base + j + 1) - 2 * d := by omega
      have h0 := h (2 * (base + j)) (le_refl _) (by simp; omega)
      have h1 := h (2 * (base + j) + 1) (by omega) (by simp; omega)
      have h2 := h (2 * (base + j + 1)) (by omega) (by simp; omega)
      rw [← e0] at h0; rw [← e1] at h1; rw [← e2] at h2
      obtain ⟨u1, w1, hw⟩ := bind_ok.mp hw
      obtain ⟨u2, w2, hw⟩ := bind_ok.mp hw
      obtain ⟨rj, hrj, hw⟩ := bind_ok.mp hw
      obtain ⟨rj₁, hrj₁, hw⟩ := bind_ok.mp hw
      obtain ⟨e₁, he₁, hw⟩ := bind_ok.mp hw
      split at hw
      · simp [raise, bind, Except.bind] at hw
      obtain ⟨e₂, he₂, hw⟩ := bind_ok.mp hw
      split at hw
      · simp [raise, bind, Except.bind] at hw
      cases u1; cases u2
      have ih := coneSteps_shift (ci' := ci') d hb cs (j + 1) ss (r' :: rs)
        (fun q hq1 hq2 => h q (by omega) (by simp; omega)) hw
      refine bind_ok.mpr ⟨(), checkWitness_congr h0 w1, ?_⟩
      refine bind_ok.mpr ⟨(), checkWitness_congr h1 w2, ?_⟩
      refine bind_ok.mpr ⟨rj, nthE_congr h0 hrj, ?_⟩
      refine bind_ok.mpr ⟨rj₁, nthE_congr h2 hrj₁, ?_⟩
      refine bind_ok.mpr ⟨e₁, he₁, ?_⟩
      split
      · contradiction
      refine bind_ok.mpr ⟨e₂, he₂, ?_⟩
      split
      · contradiction
      exact ih
    | [], _ => simp [coneSteps, raise] at hw
    | _ :: _, [] => simp [coneSteps, raise] at hw
    | _ :: _, [_] => simp [coneSteps, raise] at hw

/-- `checkCone` reads the slices between its first and last positions only. -/
theorem checkCone_shift {sl sl' : List D} {k : Cone R} (d : Nat) (hd : d ≤ k.index)
    (h : ∀ q, 2 * k.index ≤ q → q ≤ 2 * (k.index + k.body.source.length) →
      nth? sl q = nth? sl' (q - 2 * d))
    (hw : checkCone o sl k = .ok ()) : checkCone o sl' ⟨k.index - d, k.body⟩ = .ok () := by
  unfold checkCone at hw ⊢
  simp only at hw ⊢
  split at hw
  · simp [raise, bind, Except.bind] at hw
  split at hw
  · simp [raise, bind, Except.bind] at hw
  obtain ⟨r₀, hr₀, hw⟩ := bind_ok.mp hw
  obtain ⟨rₘ, hrₘ, hw⟩ := bind_ok.mp hw
  obtain ⟨ts, hts, hw⟩ := bind_ok.mp hw
  obtain ⟨ts', hts', hw⟩ := bind_ok.mp hw
  split at hw
  · simp [raise, bind, Except.bind] at hw
  split at hw
  · simp [raise, bind, Except.bind] at hw
  split at hw
  · simp [raise, bind, Except.bind] at hw
  have h0 := h (2 * k.index) (le_refl _) (by omega)
  have hm := h (2 * (k.index + k.body.source.length)) (by omega) (le_refl _)
  rw [show 2 * k.index - 2 * d = 2 * (k.index - d) by omega] at h0
  rw [show 2 * (k.index + k.body.source.length) - 2 * d =
    2 * (k.index - d + k.body.source.length) by omega] at hm
  split
  · contradiction
  refine bind_ok.mpr ⟨r₀, nthE_congr h0 hr₀, ?_⟩
  refine bind_ok.mpr ⟨rₘ, nthE_congr hm hrₘ, ?_⟩
  refine bind_ok.mpr ⟨ts, hts, ?_⟩
  refine bind_ok.mpr ⟨ts', hts', ?_⟩
  split
  · contradiction
  exact coneSteps_shift d (by omega) _ 0 _ _ (fun q h1 h2 => h q (by omega) (by omega)) hw

end Cones

end Diagram.Internal.Eval
