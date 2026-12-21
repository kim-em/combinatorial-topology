import Diagram.Theory.Decide
import Tests.Normalize.ZTotal

/-!
# Tests.Decide.Equiv — deciding equivalence of dense diagrams by kernel evaluation

Labels in the poset `false < true` (`PB`).  `Z0` is the 1-diagram `false → true ← false → false
← false` of `Tests.Normalize.ZTotal` (one nontrivial and one trivial singular), `D2` one cospan
of identities on `Z0`, `D3` one cospan of identities on `D2`.

* Dimension 2: `D2` is equivalent to the identity 2-diagram on `Z0`, and not to the identity on
  the trivial 1-diagram `Z1`.
* Dimension 3: `D3` is equivalent to the identity 3-diagram on `D2`, and not to the identity on
  the identity on `Z1`.
* Fixed boundaries: the boundaries of `D2` are not normal (`Z0` has a trivial singular), but
  those of its normal form are.
-/

namespace Tests.Decide.Equiv

set_option synthInstance.maxSize 4096

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Decide Tests.Normalize.ZTotal

instance : Fact (Relative.Lawful PB) := ⟨lawful_PB⟩

/-- `false → false ← false`: a trivially labelled 1-diagram. -/
def Z1 : Zigzag PB := ⟨1, fun _ => false, fun _ => false, fun _ => (false, false), fun _ => (false, false)⟩

/-! ## Dimension 2 -/

def v2 : VDiag PB 1 := ⟨D2, (by decide +kernel : Zigzag.OK (L := Level.zz PB) D2)⟩
def v2id : VDiag PB 1 :=
  ⟨Zigzag.identity Z0, (by decide +kernel : Zigzag.OK (L := Level.zz PB) (Zigzag.identity Z0))⟩
def v2id' : VDiag PB 1 :=
  ⟨Zigzag.identity Z1, (by decide +kernel : Zigzag.OK (L := Level.zz PB) (Zigzag.identity Z1))⟩

/-- A true equivalence in dimension 2. -/
theorem equiv2 : Equivalent PB 1 v2 v2id := by decide +kernel

/-- A false equivalence in dimension 2. -/
theorem not_equiv2 : ¬ Equivalent PB 1 v2 v2id' := by decide +kernel

/-! ## Dimension 3 -/

def v3 : VDiag PB 2 := ⟨D3, (by decide +kernel : Zigzag.OK (L := Level.zz (Level.zz PB)) D3)⟩
def v3id : VDiag PB 2 :=
  ⟨Zigzag.identity D2, (by decide +kernel :
    Zigzag.OK (L := Level.zz (Level.zz PB)) (Zigzag.identity D2))⟩
/-- The identity 2-diagram on `Z1`. -/
def I1 : Zigzag (Level.zz PB) := Zigzag.identity Z1

def v3id' : VDiag PB 2 :=
  ⟨Zigzag.identity I1, (by decide +kernel : Zigzag.OK (L := Level.zz (Level.zz PB)) (Zigzag.identity I1))⟩

/-- A true equivalence in dimension 3. -/
theorem equiv3 : Equivalent PB 2 v3 v3id := by decide +kernel

/-- A false equivalence in dimension 3. -/
theorem not_equiv3 : ¬ Equivalent PB 2 v3 v3id' := by decide +kernel

/-! ## Fixed boundaries -/

example : ¬ NormalBoundary v2 := by decide +kernel
example : NormalBoundary (nfV lawful_PB v2) := by decide +kernel

/-- The same decisions through the theorem (positive witness and negative comparison). -/
example : Equivalent PB 1 v2 v2id := (equivalent_iff lawful_PB _ _).2 (by decide +kernel)
example : ¬ Equivalent PB 2 v3 v3id' := not_equivalent_of_nfZ_ne lawful_PB (by decide +kernel)

/-! ## Canonical codes -/

/-- `false ↦ 0`, `true ↦ 1`. -/
def S : SerL PB := Thin.ser Bool Bool.toNat (fun a b h => by cases a <;> cases b <;> simp_all)

example : canon S v2 = canon S v2id := by decide +kernel
example : canon S v2 ≠ canon S v2id' := by decide +kernel
example : canon S v3 = canon S v3id := by decide +kernel
example : canon S v3 ≠ canon S v3id' := by decide +kernel
example : decideEquiv S v3 v3id = true := by decide +kernel

/-- The decision through the canonical-code theorem. -/
theorem equiv3_canon : Equivalent PB 2 v3 v3id := (canon_eq_iff lawful_PB S _ _).1 (by decide +kernel)

end Tests.Decide.Equiv
