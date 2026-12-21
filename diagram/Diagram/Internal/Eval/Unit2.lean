module

public import Diagram.Internal.Eval.Unit1

/-!
# Diagram.Internal.Eval.Unit2 — deleting a unit strand from a 2-code (PLAN §7.1 K1, §7.2 N4)

A weak unit `u0 = ⟨id, id⟩` in a slice of a 2-code whose cones avoid it (`AvoidD`: no cone source
contains it and no cone target is it) is carried from each regular slice to the next: it forms a
*strand*. Deleting the strand, slice by slice, and lowering the indices of the cones to its
right gives `erase2`.

* `u0`, `Marked r r₀ p`: `r₀` is `r` with the unit at position `p` deleted.
* `erase2 P cs`: the cospans with the strand starting at position `P` deleted; `pos2 P cs` lists
  its position in every slice.
* `walk_erase2`, `slices_erase2`: the check of a 2-code and its slices survive the deletion.
* `BdUnitFree`/`bdUnitFreeB`: no declared boundary of a 2-generator contains the weak unit.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-- The weak unit cospan of a 1-diagram. -/
abbrev u0 : Cospan (Rew 0) := ⟨Rew0.id, Rew0.id⟩

/-- The forward cones of a cospan of a 2-code. -/
def cf (c : Cospan (Rew 1)) : List (Cone Rew0) := c.fwd
/-- The backward cones of a cospan of a 2-code. -/
def cb (c : Cospan (Rew 1)) : List (Cone Rew0) := c.bwd

/-- Every cone of a 2-code avoids the weak unit. -/
def AvoidD (cs : List (Cospan (Rew 1))) : Prop :=
  ∀ c ∈ cs, (∀ k ∈ (cf c), AvoidC u0 k) ∧
    (∀ k ∈ (cb c), AvoidC u0 k)

/-- `r₀` is the 1-diagram `r` with the weak unit at position `p` deleted. -/
def Marked (r r₀ : Diag 1) (p : Nat) : Prop :=
  ∃ (src : Cell0) (a b : List (Cospan (Rew 0))),
    (show DiagN Cell0 Rew0 from r) = ⟨src, a ++ u0 :: b⟩ ∧
    (show DiagN Cell0 Rew0 from r₀) = ⟨src, a ++ b⟩ ∧ a.length = p

/-- The cospans of a 2-code with the unit strand starting at position `P` deleted. -/
def erase2 : Nat → List (Cospan (Rew 1)) → List (Cospan (Rew 1))
  | _, [] => []
  | P, c :: cs =>
    let P' := posB 0 (posF 0 P (cf c)) (cb c)
    ⟨Rew.mk (dropC P (cf c)),
      Rew.mk (dropC P' (cb c))⟩ :: erase2 P' cs

/-- The position of the unit strand starting at `P`, in every slice (interleaved). -/
def pos2 : Nat → List (Cospan (Rew 1)) → List Nat
  | P, [] => [P]
  | P, c :: cs =>
    let q := posF 0 P (cf c)
    P :: q :: pos2 (posB 0 q (cb c)) cs

/-- The position of the unit strand in the last slice. -/
def posEnd : Nat → List (Cospan (Rew 1)) → Nat
  | P, [] => P
  | P, c :: cs =>
    posEnd (posB 0 (posF 0 P (cf c)) (cb c)) cs

variable {sig : Signature}

theorem fwd0_u0 (d : Cell0) : (ops sig 0).fwd u0.fwd d = .ok d := rfl
theorem bwd0_u0 (d : Cell0) : (ops sig 0).bwd u0.bwd d = .ok d := rfl

theorem avoidD_cons {c : Cospan (Rew 1)} {cs : List (Cospan (Rew 1))} (h : AvoidD (c :: cs)) :
    ((∀ k ∈ (cf c), AvoidC u0 k) ∧
      (∀ k ∈ (cb c), AvoidC u0 k)) ∧ AvoidD cs :=
  ⟨h c List.mem_cons_self, fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

/-- **The walk of a 2-code survives deleting a unit strand.** -/
theorem walk_erase2 : ∀ (cs : List (Cospan (Rew 1))) (i : Nat) (src : Cell0)
    (a b : List (Cospan (Rew 0))), AvoidD cs →
    walkCheck (ops sig 1) i (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) cs = .ok () →
    walkCheck (ops sig 1) i (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length cs) = .ok ()
  | [], _, _, _, _, _, _ => rfl
  | c :: cs, i, src, a, b, hA, h => by
    obtain ⟨⟨hAf, hAb⟩, hA⟩ := avoidD_cons hA
    simp only [walkCheck] at h
    obtain ⟨s, hs, h1⟩ := bind_ok.mp h
    obtain ⟨r', hr', h2⟩ := bind_ok.mp h1
    obtain ⟨u1, hu, h3⟩ := bind_ok.mp h2
    obtain ⟨s', hs', h4⟩ := bind_ok.mp h3
    cases u1
    rw [withCtx_ok] at hs hr' hu hs'
    split at h4
    · simp [raise, bind, Except.bind] at h4
    rename_i hss
    simp only [ne_eq, not_not] at hss
    subst hss
    obtain ⟨o₁, o₂, rfl, hq, hs₀⟩ := checkR_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAf hs
    obtain ⟨a', b', rfl, hP', hF, hr₀⟩ := bwd_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAb hr'
    have hu₀ := checkD_drop (o := ops sig 0) fwd0_u0 bwd0_u0 (Diagram.Internal.fwdSound_ops0 sig) hu
    obtain ⟨o₁', o₂', he, hq', hs'₀⟩ := checkR_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAb hs'
    have hl : o₁'.length = o₁.length := by rw [hq', hF]
    obtain ⟨rfl, he2⟩ := List.append_inj (DiagN.mk.inj he).2 hl.symm
    obtain rfl := (List.cons.inj he2).2
    have ih := walk_erase2 cs (i + 1) src a' b' hA h4
    have eP : posB 0 (posF 0 a.length (cf c)) (cb c) = a'.length := by rw [hP', hq]; rfl
    simp only [erase2, eP]
    simp only [walkCheck]
    refine bind_ok.mpr ⟨_, (withCtx_ok _ _ _).mpr hs₀, ?_⟩
    refine bind_ok.mpr ⟨_, (withCtx_ok _ _ _).mpr hr₀, ?_⟩
    refine bind_ok.mpr ⟨(), (withCtx_ok _ _ _).mpr hu₀, ?_⟩
    refine bind_ok.mpr ⟨_, (withCtx_ok _ _ _).mpr hs'₀, ?_⟩
    split
    · contradiction
    exact ih

theorem pos2_zero : ∀ (P : Nat) (cs : List (Cospan (Rew 1))), (pos2 P cs).getD 0 0 = P
  | _, [] => rfl
  | _, _ :: _ => rfl

/-- **The slices of a 2-code survive deleting a unit strand**: each is the old slice with the
unit deleted at the strand's position. -/
theorem slices_erase2 [Inhabited (Diag 1)] : ∀ (cs : List (Cospan (Rew 1))) (src : Cell0)
    (a b : List (Cospan (Rew 0))) (sl : List (Diag 1)), AvoidD cs →
    slicesAux (ops sig 1) (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) cs = .ok sl →
    ∃ sl₀, slicesAux (ops sig 1) (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length cs) = .ok sl₀ ∧
      sl₀.length = sl.length ∧ (pos2 a.length cs).length = sl.length ∧
      (∀ i, i < sl.length → Marked (sl.getD i default) (sl₀.getD i default)
        ((pos2 a.length cs).getD i 0)) ∧
      ∀ (j : Nat) (hj : j < cs.length), posF 0 ((pos2 a.length cs).getD (2 * j + 2) 0) (cb cs[j]) =
        (pos2 a.length cs).getD (2 * j + 1) 0
  | [], src, a, b, sl, _, h => by
    obtain rfl := (Except.ok.inj h).symm
    refine ⟨[⟨src, a ++ b⟩], rfl, rfl, rfl, fun i hi => ?_, fun j hj => absurd hj (by simp)⟩
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    exact ⟨src, a, b, rfl, rfl, rfl⟩
  | c :: cs, src, a, b, sl, hA, h => by
    obtain ⟨⟨hAf, hAb⟩, hA⟩ := avoidD_cons hA
    simp only [slicesAux] at h
    obtain ⟨s, hs, h1⟩ := bind_ok.mp h
    obtain ⟨r', hr', h2⟩ := bind_ok.mp h1
    obtain ⟨tl, htl, h3⟩ := bind_ok.mp h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3
    subst h3
    obtain ⟨o₁, o₂, rfl, hq, hs₀⟩ := fwd_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAf hs
    obtain ⟨a', b', rfl, hP', hF, hr₀⟩ := bwd_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAb hr'
    obtain ⟨tl₀, htl₀, hlen, hplen, hm, hE⟩ := slices_erase2 cs src a' b' tl hA htl
    have eP : posB 0 (posF 0 a.length (cf c)) (cb c) = a'.length := by rw [hP', hq]; rfl
    refine ⟨⟨src, a ++ b⟩ :: ⟨src, o₁ ++ o₂⟩ :: tl₀, ?_,
      by show tl₀.length + 1 + 1 = tl.length + 1 + 1; rw [hlen], ?_, fun i hi => ?_,
      fun j hj => ?_⟩
    · simp only [erase2, eP, slicesAux]
      exact bind_ok.mpr ⟨_, hs₀, bind_ok.mpr ⟨_, hr₀, bind_ok.mpr ⟨_, htl₀, rfl⟩⟩⟩
    · simp only [pos2, eP, List.length_cons, hplen]
      rfl
    · simp only [pos2, eP]
      match i, hi with
      | 0, _ => exact ⟨src, a, b, rfl, rfl, rfl⟩
      | 1, _ => exact ⟨src, o₁, o₂, rfl, rfl, by rw [hq]; rfl⟩
      | i + 2, hi =>
        simp only [List.getD_cons_succ]
        exact hm i (by have : i + 2 < tl.length + 2 := hi; omega)
    · simp only [pos2, eP]
      match j, hj with
      | 0, _ =>
        show posF 0 ((pos2 a'.length cs).getD 0 0) (cb c) = posF 0 a.length (cf c)
        rw [pos2_zero]
        exact hF.trans hq
      | j + 1, hj =>
        show posF 0 ((pos2 a'.length cs).getD (2 * j + 2) 0) (cb (cs[j]'(by simp at hj; omega))) =
          (pos2 a'.length cs).getD (2 * j + 1) 0
        exact hE j (by simp at hj; omega)

/-- **The target of a 2-code survives deleting a unit strand.** -/
theorem walkEnd_erase2 : ∀ (cs : List (Cospan (Rew 1))) (src : Cell0)
    (a b : List (Cospan (Rew 0))) (t : Diag 1), AvoidD cs →
    walkEnd (ops sig 1) (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) cs = .ok t →
    ∃ t₀, walkEnd (ops sig 1) (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length cs) = .ok t₀ ∧
      Marked t t₀ (posEnd a.length cs)
  | [], src, a, b, t, _, h => by
    obtain rfl := (Except.ok.inj h).symm
    exact ⟨_, rfl, src, a, b, rfl, rfl, rfl⟩
  | c :: cs, src, a, b, t, hA, h => by
    obtain ⟨⟨hAf, hAb⟩, hA⟩ := avoidD_cons hA
    simp only [walkEnd] at h
    obtain ⟨s, hs, h1⟩ := bind_ok.mp h
    obtain ⟨r', hr', h2⟩ := bind_ok.mp h1
    obtain ⟨o₁, o₂, rfl, hq, hs₀⟩ := fwd_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAf hs
    obtain ⟨a', b', rfl, hP', -, hr₀⟩ := bwd_drop (o := ops sig 0) fwd0_u0 bwd0_u0 hAb hr'
    obtain ⟨t₀, ht₀, hm⟩ := walkEnd_erase2 cs src a' b' t hA h2
    have eP : posB 0 (posF 0 a.length (cf c)) (cb c) = a'.length := by rw [hP', hq]; rfl
    refine ⟨t₀, ?_, by simp only [posEnd, eP]; exact hm⟩
    simp only [erase2, eP, walkEnd]
    exact bind_ok.mpr ⟨_, hs₀, bind_ok.mpr ⟨_, hr₀, ht₀⟩⟩

/-- **A checked 2-code stays checked when a unit strand is deleted.** -/
theorem check_erase2 {src : Cell0} {a b : List (Cospan (Rew 0))} {cs : List (Cospan (Rew 1))}
    (hA : AvoidD cs)
    (h : (Diag.mk (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) cs : Diag 2).check sig = .ok ()) :
    (Diag.mk (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length cs) : Diag 2).check sig = .ok () := by
  change ((ops sig 1).checkD (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) >>= fun _ =>
    walkCheck (ops sig 1) 0 (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) cs) = Except.ok () at h
  obtain ⟨w, hsrc, hw⟩ := bind_ok.mp h
  cases w
  change ((ops sig 1).checkD (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) >>= fun _ =>
    walkCheck (ops sig 1) 0 (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length cs)) = Except.ok ()
  exact bind_ok.mpr ⟨(), checkD_drop (o := ops sig 0) fwd0_u0 bwd0_u0
    (Diagram.Internal.fwdSound_ops0 sig) hsrc, walk_erase2 cs 0 src a b hA hw⟩

theorem length_erase2 : ∀ (P : Nat) (cs : List (Cospan (Rew 1))), (erase2 P cs).length = cs.length
  | _, [] => rfl
  | P, c :: cs => by simp only [erase2, List.length_cons, length_erase2 _ cs]

/-- The cospans of `erase2`, by position. -/
theorem erase2_get : ∀ (cs : List (Cospan (Rew 1))) (P j : Nat) (hj : j < cs.length),
    (erase2 P cs)[j]'(by rw [length_erase2]; exact hj) =
      ⟨Rew.mk (dropC ((pos2 P cs).getD (2 * j) 0) (cf cs[j])),
        Rew.mk (dropC ((pos2 P cs).getD (2 * j + 2) 0) (cb cs[j]))⟩ ∧
      (pos2 P cs).getD (2 * j + 1) 0 = posF 0 ((pos2 P cs).getD (2 * j) 0) (cf cs[j])
  | [], _, _, hj => absurd hj (by simp)
  | c :: cs, P, 0, _ => by
    simp only [erase2, pos2, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add,
      List.getD_cons_zero, List.getD_cons_succ, pos2_zero]
    exact ⟨by first | rfl | trivial, by first | rfl | trivial⟩
  | c :: cs, P, j + 1, hj => by
    have ih := erase2_get cs (posB 0 (posF 0 P (cf c)) (cb c)) j (by simp at hj; omega)
    simp only [erase2, pos2, List.getElem_cons_succ]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, show 2 * j + 1 + 1 + 2 = 2 * j + 2 + 1 + 1 by omega,
      show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    exact ih

/-! ## The presentation check -/

section Check

variable (P : CheckedPres)

/-- No declared source or target of a 2-generator contains the weak unit. Then the cones of a
resolved 2-code, which are shifted atomic cones, never cover a weak unit. -/
def BdUnitFree : Prop :=
  ∀ i s t, bd2 P .cell i = some (s, t) → u0 ∉ s.cospans ∧ u0 ∉ t.cospans

/-- Decide `BdUnitFree` (declarations beyond the list have no boundary). -/
def bdUnitFreeB : Bool :=
  (List.range P.pres.gens.length).all fun i =>
    match bd2 P .cell i with
    | some (s, t) => decide (u0 ∉ s.cospans) && decide (u0 ∉ t.cospans)
    | none => true

theorem bdUnitFree_of_bdUnitFreeB (h : bdUnitFreeB P = true) : BdUnitFree P := by
  intro i s t hst
  by_cases hi : i < P.pres.gens.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · rw [bd2_none P (Nat.le_of_not_lt hi)] at hst
    exact absurd hst (by simp)

end Check

end Diagram.Internal.Eval
