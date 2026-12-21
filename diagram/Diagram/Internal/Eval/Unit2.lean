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

end Diagram.Internal.Eval
