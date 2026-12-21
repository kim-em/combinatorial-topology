import Diagram.Theory.Normalize.ZTotal
import Diagram.Theory.Normalize.Relative.NfEq

/-!
# Tests.Normalize.ZTotal — unfolding, reclassification and top-first normalisation at height 3

A dense 3-diagram over the point, labelled in the poset `false < true`.  Every 1-diagram is
`Z0`, with a nontrivial singular `s₀ = true` and a trivial singular `s₁`, and every leg at
heights 2 and 3 is an identity.  Unfolding twice gives a dense bundle labelled in `Bool`
over the total poset of the total poset.  Top-first normalisation:
- stage 1 over that base deletes `s₁` in every 1-diagram;
- the reclassification is a valid dense bundle labelled in `Level.zz`, by kernel evaluation
  and by `reclass_ok`;
- the next stage deletes the (now trivial) singular of every 2-diagram;
- the last stage deletes the singular of the 3-diagram.
-/

namespace Tests.Normalize.ZTotal

-- validity instances at height 3 are deep
set_option synthInstance.maxSize 4096

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

abbrev PB : Level := Level.ofPreorder Bool

/-- `r₀ = r₁ = r₂ = false`, `s₀ = true`, `s₁ = false`. -/
def Z0 : Zigzag PB where
  len := 2
  reg _ := false
  sing j := decide (j.val = 0)
  fwd j := (false, decide (j.val = 0))
  bwd j := (false, decide (j.val = 0))

/-- One cospan of identities on `Z0`. -/
def D2 : Zigzag (Level.zz PB) := ⟨1, fun _ => Z0, fun _ => Z0, fun _ => ZMap.id Z0, fun _ => ZMap.id Z0⟩

/-- One cospan of identities on `D2`. -/
def D3 : Zigzag (Level.zz (Level.zz PB)) :=
  ⟨1, fun _ => D2, fun _ => D2, fun _ => ZMap.id D2, fun _ => ZMap.id D2⟩

/-- The 3-diagram as a dense bundle over the point. -/
def E3 : ZBundle Graph.point (Level.zz (Level.zz PB)) := ⟨fun _ => D3, Fin.elim0⟩

theorem E3_ok : E3.OK := by decide +kernel

theorem lawful_PB : Relative.Lawful PB := Relative.Lawful.ofPartialOrder Bool

/-- Height-2 view: labelled in `Level.zz PB` over the total poset of `E3`. -/
abbrev U1 := E3.unfold E3_ok.typed
theorem U1_ok : U1.OK := unfold_ok E3_ok
/-- Height-1 view: labelled in `PB` over the total poset of the total poset. -/
abbrev U2 := U1.unfold U1_ok.typed
theorem U2_ok : U2.OK := unfold_ok U1_ok

/-- Stage 1 at the innermost level, reclassified. -/
abbrev R1 := reclass (U2.stage1 U2_ok.typed)

theorem R1_ok_kernel : R1.OK := by decide +kernel
theorem R1_ok_thm : R1.OK := reclass_ok lawful_PB U1_ok _

-- the innermost stage deletes `s₁` of every 1-diagram
example : (List.finRange 3).all (fun v => (R1.fib v).len == 1 &&
    ((R1.fib v).reg ⟨0, Nat.succ_pos _⟩).len == 1) = true := by decide +kernel

/-- The next stage, over the total poset of `E3`. -/
abbrev R2 := fold (E3.toO E3_ok.typed) (nfOf (R1.stage1 R1_ok_thm.typed))

theorem R2_ok_kernel : R2.OK := by decide +kernel

-- it deletes the singular of every 2-diagram
example : ((R2.fib 0).reg 0).len = 0 := by decide +kernel

/-- The last stage, over the point. -/
abbrev NF := nfOf (R2.stage1 R2_ok_kernel.typed)

theorem NF_ok_kernel : NF.OK := by decide +kernel

-- the normal form: a 3-diagram of length 0, whose 2-diagram has length 0, whose 1-diagram
-- has length 1
example : (NF.fib 0).len = 0 ∧ ((NF.fib 0).reg 0).len = 0 ∧ (((NF.fib 0).reg 0).reg 0).len = 1 := by
  decide +kernel

end Tests.Normalize.ZTotal
