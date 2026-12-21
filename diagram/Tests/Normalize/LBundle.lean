import Diagram.Theory.Normalize.Total
import Tests.Normalize.Oracle

/-!
# Tests.Normalize.LBundle — cross labels, exact pins, reclassification at height 3

Kernel-checked (`decide`) runs of the three stages of a height-3 tower over a point:
stage 1 on the top bundle with cross labels (`normalizeLB`), reclassification into
`BX` (`reclassX`, `reclassCr`), stage 2 on the middle bundle with the reclassified
cross labels as pins, reclassification into `BX (BX PB)`, stage 3 on the bottom
interval.
-/

namespace Tests.Normalize.LBundle

open Diagram.Theory.Shape Diagram.Theory.Normalize Tests.Normalize

/-! ### One fixed base: pins -/

/-- Two base points `0 → 1`, fibres of length 1, the identity singular function. -/
abbrev B2 : OBundle := ⟨2, fun _ => 1, 1, fun _ => 0, fun _ => 1, fun _ j => j⟩

/-- Both fibres trivially labelled. -/
def X2 : B2.Labels PB := fun _ => thin 1 [false, false, false]

/-- Cross labels: `(false, true)` at the singular of the source fibre, identities elsewhere. -/
def cr2 : B2.Cross PB := fun _ x => if x.val = 1 then (false, true) else (false, false)

-- The source singular is trivially labelled but pinned; the pin propagates forward.
example : nonTriv (X2 0) 0 = false := by decide +kernel
example : B2.pin cr2 0 0 = true := by decide +kernel
example : B2.pin cr2 1 0 = false := by decide +kernel
example : B2.closureFam (B2.aug X2 cr2) 0 0 = true := by decide +kernel
example : B2.closureFam (B2.aug X2 cr2) 1 0 = true := by decide +kernel
-- Without the cross labels nothing is retained.
example : B2.closureFam X2 0 0 = false := by decide +kernel

/-! ### A height-3 tower over a point -/

/-- Bottom: one interval with two singulars over the point. -/
def E1 : GBundle Graph.point := ⟨fun _ => 2, fun a => a.elim0⟩
def φ1 : E1.CrossTgt := fun a => a.elim0

/-- Middle: fibres of length 1 over the five elements of the bottom interval. -/
def E2 : GBundle (E1.total φ1) := ⟨fun _ => 1, fun _ j => j⟩
def φ2 : E2.CrossTgt := fun _ x => x

/-- The cross incidence of the middle bundle at `ρ₀` of the fibre over `r₁`, over the
leg `r₁ → s₀` of the bottom interval. -/
def special : Fin (E2.total φ2).na :=
  E2.cross φ2 (E1.leg φ1 0 (⟨1, by decide⟩ : Fin 4)) (⟨0, by decide⟩ : Fin 3)

/-- Top: fibres of length 2, the identity singular function except over `special`. -/
def E3 : GBundle (E2.total φ2) :=
  ⟨fun _ => 2, fun e j => if e = special then 0 else j⟩

/-- Top labels: both singulars nontrivially labelled in every fibre. -/
def X3 : E3.toO.Labels PB := fun _ => thin 2 [false, true, false, true, false]

/-- Top cross labels: identities on the source objects (no pins beyond `nonTriv`). -/
def cr3 : E3.toO.Cross PB := fun e x => PB.id ((X3 (E3.toO.src e)).obj x)

/-- The index `0` of a one-element type. -/
def j0 : Fin 1 := ⟨0, Nat.one_pos⟩

def c3 : LBCoarsening E3.toO X3 cr3 := normalizeLB _ _ _
def c2 : LBCoarsening E2.toO (reclassX c3) (reclassCr c3) := normalizeLB _ _ _
def c1 : LBCoarsening E1.toO (reclassX c2) (reclassCr c2) := normalizeLB _ _ _

-- Stage 1 retains everything (every top singular is nontrivially labelled).
example : (List.finRange 15).all (fun i => (List.finRange 2).all fun j => c3.ret i j) = true := by
  decide +kernel

-- The reclassified middle bundle is trivially labelled; the cross label at `special`
-- differs from those at `t` and `ρ₁` of the same fibre, which pins `t` over `r₁`.
example : (List.finRange 5).all (fun i => !nonTriv (reclassX c3 i) j0) = true := by
  decide +kernel
example : List.ofFn (fun i : Fin 5 => E2.toO.pin (reclassCr c3) i j0) =
    [false, false, true, false, false] := by decide +kernel

/-- Stage 2 retains the pin over `r₁` and its forward images over `s₀` and `s₁`. -/
theorem stage2_ret : List.ofFn (fun i : Fin 5 => c2.ret i j0) = [false, true, true, true, false] := by
  decide +kernel

/-- Stage 3: the fibres over `r₁` and `r₂` differ, so both bottom singulars are retained. -/
theorem stage3_ret : List.ofFn (fun j : Fin 2 => c1.ret j0 j) = [true, true] := by decide +kernel

-- The coarse middle fibres have lengths `0, 1, 1, 1, 0`.
example : List.ofFn (fun i : Fin 5 => (c2.fib i).m) = [0, 1, 1, 1, 0] := by decide +kernel

end Tests.Normalize.LBundle
