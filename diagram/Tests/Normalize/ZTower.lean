import Diagram.Theory.Normalize.ZDiagram
import Tests.Normalize.ZTotal

/-!
# Tests.Normalize.ZTower — the top-first normal form of a dense 3-diagram is terminal

The dense 3-diagram `E3` of `Tests.Normalize.ZTotal`, labelled in the poset `false < true`,
as a dense tower of height 3 over the point.  Its normaliser `TC.N 2` is terminal among all
tower coarsenings (`TC.isTop_N`, no hypotheses beyond lawfulness and validity), and its
normal form `NF 2`, computed by kernel evaluation, is the 3-diagram of length 0 whose
2-diagram has length 0 and whose 1-diagram has length 1.
-/

namespace Tests.Normalize.ZTower

open scoped Diagram.Theory.Normalize.IterDec

set_option synthInstance.maxSize 4096

open Diagram.Theory.Shape Diagram.Theory.Normalize Tests.Normalize.ZTotal

/-- `E3` as a tower of height 3. -/
abbrev T3 : ZBundle Graph.point (PB.iter 2) := E3

theorem T3_ok : T3.OK := E3_ok

/-- **Terminality at height 3.** -/
theorem T3_isTop : IsTop (TC.N 2 T3 T3_ok) := TC.isTop_N lawful_PB 2 T3 T3_ok

theorem T3_nf_ok : (NF 2 T3 T3_ok).OK := NF_ok lawful_PB 2 T3 T3_ok

-- the normal form, by kernel evaluation
example : ((NF 2 T3 T3_ok).fib 0).len = 0 ∧ (((NF 2 T3 T3_ok).fib 0).reg 0).len = 0 ∧
    ((((NF 2 T3 T3_ok).fib 0).reg 0).reg 0).len = 1 := by
  decide +kernel

/-- The same 3-diagram, normalised as an object of `PB.iter 3`. -/
theorem D3_isTop : IsTop (normalizeZC 2 D3 (E3_ok.fib_ok 0)) :=
  isTop_normalizeZC lawful_PB 2 D3 _

example : (normalizeZ 2 D3 (E3_ok.fib_ok 0)).len = 0 ∧
    ((normalizeZ 2 D3 (E3_ok.fib_ok 0)).reg 0).len = 0 := by
  decide +kernel

end Tests.Normalize.ZTower
