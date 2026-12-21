import Diagram.Internal.Eval
import Diagram.Typing.RegMin
import Diagram.Typing.UnitDelM
import Diagram.Tactic.Internal

/-!
# Why normalising needs `RegMin` (K1-eval)

The 2-code `d` below is checked and is its own normal form, but one of its slices contains a
weak unit (`nfUnitFree` is false). Its regular slice `A` is `f → f ← x → f ← f`, whose end
points are the 1-cell `f`. `A` maps onto the weak unit on `f`, sending both heights to the
unit's height. So the fibre over a weak unit can contain heights that are not weak units.
`d` fails `RegMin`, since `f` is not a 0-cell, and it is not locally typed.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Typing Diagram.Theory.Shape

namespace K1EvalRegMinTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- The word `f`, whose leg supplies a step `x → f`. -/
def w : Diag 1 := diagram% Mag (f)

def toL : Rew0 → LMor
  | .step a b l => (a, l, b)
  | .id => (w.src, none, w.src)

/-- The step `x → f` from the source port. -/
def lF : LMor := toL (show DiagN Cell0 Rew0 from w).cospans[0]!.fwd
def xp : Cell0 := lF.1
def fp : Cell0 := lF.2.2

/-- `f →id f ← x → f ←id f`. -/
def A : Zigzag (labLevel Mag.sig) where
  len := 2
  reg := fun i => match i with | 0 => fp | 1 => xp | 2 => fp
  sing := fun _ => fp
  fwd := fun i => match i with | 0 => (fp, none, fp) | 1 => lF
  bwd := fun i => match i with | 0 => lF | 1 => (fp, none, fp)

/-- The weak unit on `f`. -/
def B : Zigzag (labLevel Mag.sig) where
  len := 1
  reg := fun _ => fp
  sing := fun _ => fp
  fwd := fun _ => (fp, none, fp)
  bwd := fun _ => (fp, none, fp)

/-- `A → B`, sending both heights to the unit's height, with identity components. -/
def F : ZMap (labLevel Mag.sig) where
  dom := A
  cod := B
  sing := fun _ => ⟨0, by decide⟩
  reg := regDual (fun _ : Fin 2 => (⟨0, by decide⟩ : Fin 1))
  singC := fun _ => (fp, none, fp)
  regC := fun _ => (fp, none, fp)

/-- `A → B ← A`. -/
def N : Zigzag (LL Mag.sig 1) where
  len := 1
  reg := fun _ => A
  sing := fun _ => B
  fwd := fun _ => F
  bwd := fun _ => F

def d : Diag 2 := enc2 N

example : d.check Mag.sig = .ok () := by decide +kernel

example : nfCode Mag.sig d = some d := by decide +kernel

example : nfUnitFree Mag.sig d = false := by decide +kernel

example : ¬ RegMin Mag.sig d := by decide +kernel

example : ¬ LocalTyped Mag 2 d := fun h =>
  absurd ((checkLocal_iff Mag 2 d).mpr h) (by decide +kernel)

end K1EvalRegMinTest
