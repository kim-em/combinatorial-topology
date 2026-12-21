module

public import Diagram.Internal.Walk
public import Diagram.Internal.Eval.Model

/-!
# Diagram.Internal.Eval.Place — where the checker puts the cones of a cospan (PLAN §7.1 K1)

A cospan `⟨F, B⟩` out of the slice `w` splices its forward cones `F` into `w`
(`spliceFwd 0 F w = sing`) and its backward cones `B` out of the singular slice
(`spliceBwd 0 B sing = w'`). `Placed pos posb w F B w'` says that the two legs pair up cone by
cone: `w` and `w'` split into the same gaps, with the source of the `q`-th forward cone in
`w` and the source of the `q`-th backward cone in `w'` between them. Forward indices are
offsets in `w`, backward indices are offsets in `w'`.

`placed_of_splice`: the legs of a cospan are placed when they have the same number of cones,
paired cones have the same target, and a predicate `Pr` holds of every cone target but of no
cospan of `w` or `w'`. Then the `q`-th cone target is the `q`-th cospan of the singular slice
satisfying `Pr`, from either side.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

variable {D R : Type}

/-- The cones `F` (offsets in `w`) and `B` (offsets in `w'`) pair up on common gaps. -/
inductive Placed : Nat → Nat → List (Cospan R) → List (Cone R) → List (Cone R) →
    List (Cospan R) → Prop
  | nil {pos posb : Nat} {w : List (Cospan R)} : Placed pos posb w [] [] w
  | cons {pos posb : Nat} {u v v' : List (Cospan R)} {k kb : Cone R} {F B : List (Cone R)} :
      k.index = pos + u.length → kb.index = posb + u.length →
      Placed (k.index + k.body.source.length) (kb.index + kb.body.source.length) v F B v' →
      Placed pos posb (u ++ k.body.source ++ v) (k :: F) (kb :: B) (u ++ kb.body.source ++ v')

/-- Two decompositions at the first element satisfying `Pr` agree. -/
theorem split_first {α : Type} (Pr : α → Prop) : ∀ {g h : List α} {t t' : α} {r r' : List α},
    g ++ t :: r = h ++ t' :: r' → (∀ x ∈ g, ¬ Pr x) → (∀ x ∈ h, ¬ Pr x) → Pr t → Pr t' →
    g = h ∧ t = t' ∧ r = r'
  | [], [], _, _, _, _, e, _, _, _, _ => by simpa using e
  | [], x :: h, t, _, _, _, e, _, hh, ht, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    exact absurd (e.1 ▸ ht) (hh x (by simp))
  | x :: g, [], _, t', _, _, e, hg, _, _, ht' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    exact absurd (e.1 ▸ ht') (hg x (by simp))
  | x :: g, y :: h, _, _, _, _, e, hg, hh, ht, ht' => by
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨h1, h2, h3⟩ := split_first Pr e (fun z hz => hg z (by simp [hz]))
      (fun z hz => hh z (by simp [hz])) ht ht'
    exact ⟨by rw [h1], h2, h3⟩

variable (o : LevelOps D R)

/-- **Splice placement.** Paired cones of the two legs of a cospan sit on common gaps. -/
theorem placed_of_splice (Pr : Cospan R → Prop) : ∀ (F B : List (Cone R)) (pos posb : Nat)
    (w sing w' : List (Cospan R)), spliceFwd o pos F w = .ok sing →
    spliceBwd o posb B sing = .ok w' → F.length = B.length →
    (∀ (q : Nat) (k kb : Cone R), F[q]? = some k → B[q]? = some kb → kb.body.target = k.body.target ∧
      Pr k.body.target) →
    (∀ x ∈ w, ¬ Pr x) → (∀ x ∈ w', ¬ Pr x) → Placed pos posb w F B w'
  | [], [], pos, posb, w, sing, w', hf, hb, _, _, _, _ => by
    simp only [spliceFwd, Except.ok.injEq] at hf
    subst hf
    simp only [spliceBwd, Except.ok.injEq] at hb
    subst hb
    exact Placed.nil
  | [], _ :: _, _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | k :: F, kb :: B, pos, posb, w, sing, w', hf, hb, hl, hc, hw, hw' => by
    simp only [spliceFwd] at hf
    split_ifs at hf with h1 h2 h3
    · cases hf
    · cases hf
    · cases hf
    obtain ⟨tail, htail, hf⟩ := bind_ok.mp hf
    simp only [pure, Except.pure, Except.ok.injEq] at hf
    have h3' := not_not.mp h3
    simp only [spliceBwd] at hb
    split_ifs at hb with g1
    · cases hb
    split at hb
    · rename_i t rest hdrop
      split_ifs at hb with g2
      · cases hb
      obtain ⟨tail', htail', hb⟩ := bind_ok.mp hb
      simp only [pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      obtain ⟨ht, hP⟩ := hc 0 k kb rfl rfl
      have g2' : t = kb.body.target := by
        by_contra hne; exact g2 (Or.inr hne)
      have hsplit : sing = sing.take (kb.index - posb) ++ t :: rest := by
        rw [← hdrop, List.take_append_drop]
      have hlt : kb.index - posb < sing.length := by
        have := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at this
        omega
      obtain ⟨e1, -, e3⟩ := split_first Pr (hf.trans hsplit)
        (fun x hx => hw x (List.mem_of_mem_take hx))
        (fun x hx => hw' x (by simp [hx])) hP (by rw [g2', ht]; exact hP)
      have hgap : (w.take (k.index - pos)).length = k.index - pos := by
        simp only [List.length_take]; omega
      have hgap' : kb.index - posb = k.index - pos := by
        have := congrArg List.length e1
        rw [hgap, List.length_take] at this
        omega
      subst e3
      have ih := placed_of_splice Pr F B _ _ _ _ _ htail htail' (by simpa using hl)
        (fun q k' kb' hk hkb => hc (q + 1) k' kb' (by simpa using hk) (by simpa using hkb))
        (fun x hx => hw x (List.mem_of_mem_drop (List.mem_of_mem_drop hx)))
        (fun x hx => hw' x (by simp [hx]))
      have hw0 : w = w.take (k.index - pos) ++ k.body.source ++
          (w.drop (k.index - pos)).drop k.body.source.length := by
        have e := (List.take_append_drop (k.index - pos) w).symm
        rw [← List.take_append_drop k.body.source.length (w.drop (k.index - pos)), h3'] at e
        simpa only [List.append_assoc] using e
      rw [← e1]
      conv => enter [3]; rw [hw0]
      exact Placed.cons (by rw [hgap]; omega) (by rw [hgap]; omega) ih
    · cases hb

end Diagram.Internal.Eval
