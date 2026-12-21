import Diagram.Theory.Normalize.Canonical
import Tests.Normalize.Oracle

/-!
# Tests.Normalize.Canonical — canonical codes under residual symmetry (N4)

Kernel checks (`decide`) of `FB.canon` on bundles over unframed bases.  The
classification theorem `FB.canon_eq_iff` turns each code equality into an
`Equivalent` statement and each code inequality into its negation.
-/

namespace Tests.Normalize

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.FB

/-- A canonical serialization of the thin Boolean level. -/
def serPB : Ser PB where
  obj b := b.toNat
  mor f := 2 * f.1.toNat + f.2.toNat
  obj_inj a b h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  mor_inj f g h := by
    obtain ⟨a, b⟩ := f; obtain ⟨c, d⟩ := g
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

/-- Two points, all fibres of length one, arrows given as a list. -/
abbrev twoF (arr : List (Fin 2 × Fin 2)) (X : Fin 2 → LInt PB 1) : FB PB 2 arr.length where
  len _ := 1
  src a := (arr.get a).1
  tgt a := (arr.get a).2
  sing _ j := j
  X := X

def pt : LInt PB 1 := thin 1 [false, true, false]
def wu : LInt PB 1 := thin 1 [true, true, true]

/-- `cEss`: the point over `0`, a weak unit over `1`, the arrow `0 → 1` makes the
weak unit essential. -/
abbrev cEss := twoF [(0, 1)] fun b => if b.val = 0 then pt else wu
/-- The same bundle with the base points swapped (`1 → 0`, the point over `1`). -/
abbrev cEssSwap := twoF [(1, 0)] fun b => if b.val = 0 then wu else pt
/-- The arrow reversed: the weak unit is no longer essential. -/
abbrev cEssRev := twoF [(1, 0)] fun b => if b.val = 0 then pt else wu

/-- A relabelling of the base. -/
example : canon serPB cEss = canon serPB cEssSwap := by decide
example : Equivalent cEss cEssSwap := (canon_eq_iff serPB _ _).mp (by decide)

/-- Not equivalent: in `cEssRev` the weak unit normalises away. -/
example : canon serPB cEss ≠ canon serPB cEssRev := by decide
example : ¬ Equivalent cEss cEssRev := fun h => by
  have := (canon_eq_iff serPB _ _).mpr h
  revert this; decide

/-- Discrete base: swapping fibres is a symmetry; the normal forms are not equal
as coded bundles (`code` sees the numbering), only after the least code. -/
abbrev disc1 := twoF [] fun b => if b.val = 0 then pt else wu
abbrev disc2 := twoF [] fun b => if b.val = 0 then wu else pt
example : code serPB (nf disc1) ≠ code serPB (nf disc2) := by decide
example : canon serPB disc1 = canon serPB disc2 := by decide

/-- A coarsening generator: a weak unit over a discrete base normalises to the
empty fibre, so it is equivalent to the bundle with that fibre already empty. -/
abbrev discPt := twoF [] fun _ => pt
example : canon serPB disc1 ≠ canon serPB discPt := by decide
example : nf (nf disc1) = nf disc1 := nf_nf _

end Tests.Normalize
