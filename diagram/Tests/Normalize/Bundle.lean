import Diagram.Theory.Normalize.OracleBundle
import Tests.Normalize.Oracle

/-!
# Tests.Normalize.Bundle — normalisation over a fixed base

Essential identities, the HRV "required negative test" shape of PLAN §7.2 N3 in
our (absolute, fixed-base) setting, and exhaustive kernel checks (`decide`) that
the brute-force bundle oracle (N1) agrees with the closure normaliser (N2).
-/

namespace Tests.Normalize

open Diagram.Theory.Shape Diagram.Theory.Normalize

/-- A bundle over `n` base points with all fibres of length `k` and arrows
`arr i : src → tgt` with singular function `f i`. -/
abbrev uniform (n k : ℕ) (arr : List (Fin n × Fin n × (Fin k → Fin k))) : OBundle where
  n := n
  len _ := k
  na := arr.length
  src a := (arr.get a).1
  tgt a := (arr.get a).2.1
  sing a := (arr.get a).2.2

/-! ### Essential identity

Over the base `0 → 1`, fibre `0` is a point appearing (`false → true ← false`,
nontrivial) and fibre `1` a weak unit on `true` (trivial).  The singular of
fibre `0` is sent to that of fibre `1`, so the identity is **essential**: it is
retained, although fibrewise normalisation would delete it. -/

abbrev ess : OBundle := uniform 2 1 [(0, 1, id)]
def essX : ess.Labels PB := fun b => if b.val = 0 then thin 1 [false, true, false] else thin 1 [true, true, true]

example : nonTriv (essX 1) 0 = false := by decide
example : ess.closureFam essX 1 0 = true := by decide
example : oracleB ess essX = some [[true, true], [true, true]] := by decide
example : oracleB ess essX = some (nfCand ess essX) := by decide

/-- Reversing the arrow (`1 → 0`) makes nothing propagate into fibre `1`: the weak
unit is deleted. -/
abbrev essRev : OBundle := uniform 2 1 [(1, 0, id)]
example : essRev.closureFam essX 1 0 = false := by decide
example : oracleB essRev essX = some [[true, true], [false, false]] := by decide

/-! ### The N3 negative-test shape

Take the one-cospan all-identity zigzag `T` with an incoming map from a weak unit
`A` (singular map the identity).  With `A` free to coarsen (absolute
normalisation of the bundle) both levels disappear.  If `A` is rigid — modelled
here by a nontrivial label on its singular, as for a fixed source of a relative
normalisation — deleting `T`'s level would need a singular map from a singleton
to the empty set, and the closure retains it. -/

abbrev sinkB : OBundle := uniform 2 1 [(0, 1, id)]
def freeA : sinkB.Labels PB := fun _ => thin 1 [false, false, false]
def rigidA : sinkB.Labels PB := fun b =>
  if b.val = 0 then thin 1 [false, true, false] else thin 1 [false, false, false]

example : oracleB sinkB freeA = some [[false, false], [false, false]] := by decide
example : oracleB sinkB rigidA = some [[true, true], [true, true]] := by decide

/-! ### Over an open interval base (a 2-diagram shape)

Base `r₀ → s₀ ← r₁` (three points, two arrows).  Propagation runs from both
regular fibres into the singular fibre, never backwards. -/

abbrev cospanB : OBundle := uniform 3 2 [(0, 1, id), (2, 1, fun _ => 1)]
def cospanX : cospanB.Labels PB := fun b =>
  if b.val = 0 then thin 2 [false, true, false, false, false]       -- s₀ of r₀ nontrivial
  else if b.val = 1 then thin 2 [false, false, false, false, false] -- all trivial
  else thin 2 [false, false, false, true, false]                    -- s₁ of r₁ nontrivial

example : (List.finRange 2).map (cospanB.closureFam cospanX 1) = [true, true] := by decide
example : oracleB cospanB cospanX = some (nfCand cospanB cospanX) := by decide

/-! ### Exhaustive agreement of N1 and N2 -/

/-- All thin labellings of `n` fibres of length `k`. -/
def allLabels (n k : ℕ) : List (Fin n → LInt PB k) :=
  (listProd (List.replicate n (allThin k))).map fun ls b => ls.getD b.val (thin k [])

/-- N1 and N2 agree over a base (Boolean form). -/
def agreeB (B : OBundle) (X : B.Labels PB) : Bool := oracleB B X == some (nfCand B X)

/-- Base `0 → 1`, fibres of length 1: all 64 labellings. -/
theorem agreeB_arrow_1 : (allLabels 2 1).all (agreeB (uniform 2 1 [(0, 1, id)])) = true := by
  decide

set_option maxRecDepth 100000 in
/-- Base `0 → 1 → 2`, fibres of length 1: all 512 labellings. -/
theorem agreeB_chain_1 :
    (allLabels 3 1).all (agreeB (uniform 3 1 [(0, 1, id), (1, 2, id)])) = true := by
  decide

/-- Base `0 → 1`, fibres of length 2, each of the four singular functions; the
source fibre ranges over all 32 labellings, the target is all-`false`
(trivial everywhere, so every retained target singular is forced). -/
theorem agreeB_arrow_2 :
    [id, fun _ => 0, fun _ => 1, fun j : Fin 2 => if j = 0 then 1 else 0].all (fun f =>
      (allThin 2).all fun Y =>
        agreeB (uniform 2 2 [(0, 1, f)]) fun b => if b.val = 0 then Y else thin 2 []) = true := by
  decide

end Tests.Normalize
