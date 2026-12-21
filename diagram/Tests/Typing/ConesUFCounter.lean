import Diagram.Internal.Eval
import Diagram.Typing.ColAtomicProof
import Diagram.Tactic.Internal

/-!
# `ConesNormal` does not imply `ConesUF` (K2)

`colAtomic_of_typed` and `cone3_classify_typed` assume `ConesUF` (every atomic cone decodes to
a unit-free diagram) next to `ConesNormal` (every atomic cone is its own normal form). This file
shows that `ConesUF` does not follow from `ConesNormal` alone.

The 2-code `d` is K1-eval's example from `Tests/Internal/EvalRegMin.lean`: it is checked and
normal, but its singular slice is the weak unit on the 1-cell `f`. A 3-generator `g : d ⇛ id`
has an atomic cone that is checked, decodes and is normal, so the presentation satisfies
`ConesNormal`. Its source slice is `d`, so the cone is not unit-free.

The labels of this presentation are not lawful: the point `f` in the weak unit has no 0-cell
below it, so `x →(target) f → g` has no composite. Whether `LabelLawful` together with
`ConesNormal` implies `ConesUF` is open. `ConesUF` stays a hypothesis, decided by `conesUF?`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Typing Diagram.Theory.Shape

namespace K2ConesUFCounter

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

def w : Diag 1 := diagram% Mag (f)

def toL : Rew0 → LMor
  | .step a b l => (a, l, b)
  | .id => (w.src, none, w.src)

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

/-- `Mag` with a 3-generator `g : d ⇛ id`. -/
def pres : Presentation :=
  ⟨Mag.pres.gens ++ [{ name := "g", bdry := some ⟨2, d, Diag.mk d.src []⟩ }]⟩

set_option maxRecDepth 100000

def sigP : Signature := match pres.compile with | .ok c => c.sig | .error _ => ⟨[], []⟩

def conesP : List (Option (Σ n, Diag n)) :=
  match pres.compile with | .ok c => c.diags | .error _ => []

theorem validP : (pres.compile).map (fun c => (c.sig, c.diags)) = .ok (sigP, conesP) := by
  decide +kernel

def P : CheckedPres := ⟨pres, sigP, conesP, validP⟩

def gG : Gen := ⟨3, 3⟩

def cg : Diag 3 := match coneOf P gG with | some ⟨3, c⟩ => c | _ => Diag.mk d []

theorem hcone : coneOf P gG = some ⟨3, cg⟩ := by decide +kernel

/-- The atomic cones are normal. -/
theorem normal : ConesNormal P := conesNormal?_sound (by decide +kernel)

/-- The decoded cone of `g` is not unit-free. -/
theorem not_uf : (decD P.sig 3 cg).map (ufB P.sig 3) = some false := by decide +kernel

/-- **`ConesNormal` without `ConesUF`.** -/
theorem not_conesUF : ¬ ConesUF P := by
  intro h
  have e := not_uf
  rcases hd : decD P.sig 3 cg with _ | G
  · rw [hd] at e; cases e
  · rw [hd, Option.map_some, (ufB_iff P.sig 3 G).mpr (h gG 3 cg hcone G hd)] at e
    cases e

/-- The labels are not lawful. -/
theorem not_lawful : labelLawful? P.sig = false := by decide +kernel

end K2ConesUFCounter

/-- info: 'K2ConesUFCounter.not_conesUF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2ConesUFCounter.not_conesUF

/-- info: 'K2ConesUFCounter.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2ConesUFCounter.normal
