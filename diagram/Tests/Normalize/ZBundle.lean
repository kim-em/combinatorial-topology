import Diagram.Theory.Normalize.ZBundle
import Diagram.Theory.Normalize.Relative.NfEq

/-!
# Tests.Normalize.ZBundle — stage 1 over a base with a cross arrow

A dense bundle over the base `0 → 1`, labelled in the poset `false < true` (thin, hence
lawful).  The fibre over `0` has a nontrivial singular `s₀ = true` and a trivial singular
`s₁`; the fibre over `1` is constantly `true`, with one singular.  The map over the arrow
sends both source singulars to the target singular.  Stage 1 keeps `s₀` over `0`, deletes
`s₁` over `0`, and keeps the target singular over `1` (it receives `s₀`, by forward
closure).  Validity of the input and of the output is checked by `decide +kernel`, and also
follows from `ZBundle.nf_ok`.
-/

namespace Tests.Normalize.ZBundle

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

abbrev PB : Level := Level.ofPreorder Bool

/-- The base `0 → 1`. -/
def G : Graph := ⟨2, 1, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩

/-- `r₀ = r₁ = r₂ = false`, `s₀ = true`, `s₁ = false`. -/
def Z0 : Zigzag PB where
  len := 2
  reg _ := false
  sing j := decide (j.val = 0)
  fwd j := (false, decide (j.val = 0))
  bwd j := (false, decide (j.val = 0))

/-- The constant `true` zigzag with one singular. -/
def Z1 : Zigzag PB where
  len := 1
  reg _ := true
  sing _ := true
  fwd _ := (true, true)
  bwd _ := (true, true)

/-- Both singulars of `Z0` go to the singular of `Z1`. -/
def f : ZMap PB where
  dom := Z0
  cod := Z1
  sing _ := ⟨0, by decide⟩
  reg := regDual fun _ : Fin 2 => (0 : Fin 1)
  singC j := (decide (j.val = 0), true)
  regC _ := (false, true)

def E : ZBundle G PB where
  fib b := if b.val = 0 then Z0 else Z1
  map _ := f

theorem E_ok : E.OK := by decide +kernel

theorem lawful_PB : Relative.Lawful PB := Relative.Lawful.ofPartialOrder Bool

-- Stage 1 keeps `s₀` and deletes `s₁` over `0`, and keeps the singular over `1`.
example : List.ofFn (fun j => (E.stage1 E_ok.typed).ret ⟨0, by decide⟩ j) = [true, false] := by decide +kernel
example : List.ofFn (fun j => (E.stage1 E_ok.typed).ret ⟨1, by decide⟩ j) = [true] := by decide +kernel
example : ((E.nf E_ok.typed).fib ⟨0, by decide⟩).len = 1 := by decide +kernel
example : ((E.nf E_ok.typed).map ⟨0, by decide⟩).sing ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide +kernel

/-- The stage-1 output is valid, by kernel evaluation. -/
theorem nf_ok_kernel : (E.nf E_ok.typed).OK := by decide +kernel

/-- ... and by the general theorem. -/
theorem nf_ok_thm : (E.nf E_ok.typed).OK := nf_ok lawful_PB E_ok

end Tests.Normalize.ZBundle
