import Diagram.Theory.Normalize.Oracle

/-!
# Tests.Normalize.Oracle — N1 vs N2 by kernel evaluation

`oracle_eq` proves agreement of the brute-force oracle (N1) and the strict
normaliser (N2) for all inputs.  These tests re-check it by `decide` (kernel
evaluation, no `native_decide`) on every interval of small length labelled in the
two-element poset `false < true` (thin labels: an incidence `r ⊴ s` is labelled
by the pair `(L r, L s)`), and in a level with a nonidentity endomorphism.
-/

namespace Tests.Normalize

open Diagram.Theory.Shape Diagram.Theory.Normalize

/-- Thin labels in the poset `Bool`. -/
abbrev PB : Level := Level.ofPreorder Bool

instance : DecidableEq PB.Obj := inferInstanceAs (DecidableEq Bool)
instance : DecidableEq PB.Mor := inferInstanceAs (DecidableEq (Bool × Bool))

/-- The thin labelled interval with object labels `l` (positions `0 … 2k`). -/
def thin (k : ℕ) (l : List Bool) : LInt PB k where
  obj p := l.getD p.val false
  fwd j := (l.getD (2 * j.val) false, l.getD (2 * j.val + 1) false)
  bwd j := (l.getD (2 * j.val + 2) false, l.getD (2 * j.val + 1) false)

/-- All thin intervals of length `k`. -/
def allThin (k : ℕ) : List (LInt PB k) := (allBits (2 * k + 1)).map (thin k)

/-- N1 and N2 agree on one input (Boolean form). -/
def agree {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] {k : ℕ} (X : LInt L k) : Bool :=
  oracle X == some (stepBits (normalize X).map)

theorem agree_thin_0 : (allThin 0).all agree = true := by decide
theorem agree_thin_1 : (allThin 1).all agree = true := by decide
theorem agree_thin_2 : (allThin 2).all agree = true := by decide
theorem agree_thin_3 : (allThin 3).all agree = true := by decide

/-! ### Exact counts and outputs on fixtures

Over the two-element poset, lengths `k = 0 … 3`: there are `2^{2k+1}` thin
intervals, `2^{2k}` quotient candidates each, `2·5^k` labelled coarsenings in
total (each singular independently: four labellings that must be retained, one
weak unit that may be deleted, the weak unit on either label), and `2·3^k`
normal intervals. -/

set_option maxRecDepth 100000 in
theorem count_inputs : (List.range 4).map (fun k => (allThin k).length) = [2, 8, 32, 128] := by
  decide
set_option maxRecDepth 100000 in
theorem count_coarsenings :
    (List.range 4).map (fun k => ((allThin k).map fun X => (candidates X).length).sum) =
      [2, 10, 50, 250] := by decide
set_option maxRecDepth 100000 in
theorem count_normal :
    (List.range 4).map (fun k => ((allThin k).filter fun X => (normalize X).m == k).length) =
      [2, 6, 18, 54] := by decide

/-- `r₀ = s₀ = r₁ = false`: a weak unit, deleted. -/
example : oracle (thin 1 [false, false, false]) = some [false, false] := by decide
/-- A point appearing (`false → true ← false`): retained. -/
example : oracle (thin 1 [false, true, false]) = some [true, true] := by decide
/-- Two cospans, the second a weak unit on `true`. -/
example : oracle (thin 2 [false, true, true, true, true]) = some [true, true, false, false] := by decide
/-- Number of checked candidates (labelled coarsenings) of the all-`false`
interval of length 2: all four retained subsets. -/
example : (candidates (thin 2 [false, false, false, false, false])).length = 4 := by decide
/-- …and of a fully nontrivial one: only the identity. -/
example : (candidates (thin 2 [false, true, false, true, false])).length = 1 := by decide

/-! ### Non-thin labels: an identity must be an identity, not merely an endomorphism -/

/-- One object, two endomorphisms `id = false` and `e = true`. -/
def Endo : Level where
  Obj := Unit
  Mor := Bool
  src _ := ()
  tgt _ := ()
  id _ := false
  comp a b := a || b
  ObjOK _ := True
  MorOK _ := True

instance : DecidableEq Endo.Obj := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq Endo.Mor := inferInstanceAs (DecidableEq Bool)

/-- The interval with legs `f`, `b` at the single singular. -/
def endo1 (f b : Bool) : LInt Endo 1 where
  obj _ := ()
  fwd _ := f
  bwd _ := b

example : oracle (endo1 false false) = some [false, false] := by decide
example : oracle (endo1 true false) = some [true, true] := by decide
example : oracle (endo1 false true) = some [true, true] := by decide

/-- All `Endo`-labelled intervals of length `≤ 2` (legs arbitrary). -/
def allEndo (k : ℕ) : List (LInt Endo k) :=
  (allBits (2 * k)).map fun l =>
    { obj := fun _ => (), fwd := fun j => l.getD (2 * j.val) false,
      bwd := fun j => l.getD (2 * j.val + 1) false }

theorem agree_endo_2 : (allEndo 2).all agree = true := by decide
theorem agree_endo_3 : (allEndo 3).all agree = true := by decide

end Tests.Normalize

