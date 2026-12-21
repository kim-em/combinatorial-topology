module

public import Diagram.Internal.Build

/-!
# Diagram.Typing.ShiftComp — composing shifts

Shifting a rewrite twice is shifting it by the pointwise sum of the offsets (`shift_shift`).
In particular a shift by `e :: es` is the shift by `[e]` after the shift by `0 :: es`
(`shift_cons`): an embedding into a context is the embedding at the top level after the
embedding into the slice. This is the decomposition step for attaching in dimension ≥ 3.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Internal

/-- Pointwise sum of offset vectors (missing offsets are `0`). -/
def addOff : List Nat → List Nat → List Nat
  | [], l => l
  | l, [] => l
  | a :: as, b :: bs => (a + b) :: addOff as bs

theorem addOff_nil_right : ∀ l, addOff l [] = l
  | [] => rfl
  | _ :: _ => rfl

theorem shift_nil : ∀ (n : Nat) (r : Rew n), Rew.shift n [] r = r
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem shift_shift : ∀ (n : Nat) (es es' : List Nat) (r : Rew n),
    Rew.shift n es (Rew.shift n es' r) = Rew.shift n (addOff es es') r
  | 0, _, _, _ => rfl
  | n + 1, [], es', r => by rw [shift_nil]; rfl
  | n + 1, e :: es, [], r => by rw [shift_nil (n + 1) r, addOff_nil_right]
  | n + 1, e :: es, e' :: es', r => by
    show List.map _ (List.map _ (show List (Cone (Rew n)) from r)) = List.map _ _
    rw [List.map_map]
    congr 1
    funext c
    have h1 : (Rew.shift n es ∘ Rew.shift n es') = Rew.shift n (addOff es es') :=
      funext (shift_shift n es es')
    have h2 : ((fun c : Cospan (Rew n) => (⟨Rew.shift n es c.fwd, Rew.shift n es c.bwd⟩ : Cospan (Rew n))) ∘
        fun c : Cospan (Rew n) => (⟨Rew.shift n es' c.fwd, Rew.shift n es' c.bwd⟩ : Cospan (Rew n))) =
        fun c => ⟨Rew.shift n (addOff es es') c.fwd, Rew.shift n (addOff es es') c.bwd⟩ :=
      funext fun c => by simp [shift_shift n es es']
    simp only [Function.comp, List.map_map, h1, h2, shift_shift n es es', Nat.add_assoc,
      Nat.add_comm e' e]

theorem shift_cons (n : Nat) (e : Nat) (es : List Nat) (r : Rew n) :
    Rew.shift n (e :: es) r = Rew.shift n [e] (Rew.shift n (0 :: es) r) := by
  rw [shift_shift]
  simp [addOff]

end Diagram.Typing
