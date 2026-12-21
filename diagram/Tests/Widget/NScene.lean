import Diagram.Widget
import Tests.Widget.NSceneFixtures

/-!
# The n-dimensional viewer: headless tests of slicing and the `diagram.nscene` producer

The same functions `rpcSlice` calls (`sliceAt`, `nsceneAt`), on the Eckmann–Hilton half braid
(a 3-cell) and the 4-cell `w : h ; k ⇛ id (a ; b)` of `Tests.Widget.NSceneFixtures`.  The
slices are compared, by kernel evaluation, with the codes the cells were checked against: the
bottom and top slices are the checked source and target (in general: `Cell.sliceOnce_bottom`,
`Cell.sliceOnce_top`), and the interior slices are the expected intermediate diagrams.  The
end-to-end test through a real Lean server is `widget/test/protocol.mjs` (`ONLY=view`).
-/

open Lean Diagram.Core Diagram.Internal Diagram.Widget Diagram.Tests.NScene
open K1EckmannHiltonTest (EH ab ba side halfBraid)

namespace Diagram.Tests.NScene

/-- The slice at `path` as a `k`-diagram. -/
def sliceD (sig : Signature) (d : Σ n, Diag n) (path : List Nat) (k : Nat) : Option (Diag k) :=
  (sliceAt sig d path).toOption.bind (asDim k)

/-! ## The Eckmann–Hilton half braid (dimension 3) -/

/-- Its boundaries are the checked source and target, for every cell. -/
example : sliceOnce EH.sig ⟨3, halfBraidCell.code⟩ 0 = .ok ⟨2, ab⟩ := halfBraidCell.sliceOnce_bottom
example : sliceOnce EH.sig ⟨3, halfBraidCell.code⟩ (2 * halfBraidCell.code.size) = .ok ⟨2, ba⟩ :=
  halfBraidCell.sliceOnce_top

/-- Five heights `R0 S0 R1 S1 R2`: `a ; b`, the contraction, `a | b` side by side, the
expansion, `b ; a`. -/
example : heightsOf ⟨3, halfBraid⟩ = 5 := by decide
example : sliceD EH.sig ⟨3, halfBraid⟩ [0] 2 = some ab := by decide
example : sliceD EH.sig ⟨3, halfBraid⟩ [1] 2 = some side := by decide
example : sliceD EH.sig ⟨3, halfBraid⟩ [2] 2 = some side := by decide
example : sliceD EH.sig ⟨3, halfBraid⟩ [3] 2 = some side := by decide
example : sliceD EH.sig ⟨3, halfBraid⟩ [4] 2 = some ba := by decide
example : eventsOf ⟨3, halfBraid⟩ = [1, 3] := by decide

/-- Nested slices: the 1-dimensional slices of the bottom frame are the slices of `a ; b`. -/
example : sliceD EH.sig ⟨3, halfBraid⟩ [0, 1] 1 = sliceD EH.sig ⟨2, ab⟩ [1] 1 := by decide
/-- Out of range and too deep. -/
example : (sliceAt EH.sig ⟨3, halfBraid⟩ [5]).toOption.isNone := by decide
example : (sliceAt EH.sig ⟨3, halfBraid⟩ [0, 0, 0, 0]).toOption.isNone := by decide

/-! ## The 4-cell `w` (dimension 4) -/

example : sliceOnce EH4.sig ⟨4, wCell.code⟩ 0 = .ok ⟨3, hk⟩ := wCell.sliceOnce_bottom
example : sliceOnce EH4.sig ⟨4, wCell.code⟩ (2 * wCell.code.size) = .ok ⟨3, idab⟩ :=
  wCell.sliceOnce_top
example : sliceD EH4.sig ⟨4, EH4.w⟩ [0] 3 = some hk := by decide
example : sliceD EH4.sig ⟨4, EH4.w⟩ [2] 3 = some idab := by decide
example : eventsOf ⟨4, EH4.w⟩ = [1] := by decide
/-- The frames of the bottom 3-diagram `h ; k`: `a ; b`, then `b ; a` after `h`, then `a ; b`. -/
example : sliceD EH4.sig ⟨4, EH4.w⟩ [0, 0] 2 = some ab4 := by decide
example : sliceD EH4.sig ⟨4, EH4.w⟩ [0, 2] 2 = some (diagram% EH4 (b ; a)) := by decide
example : sliceD EH4.sig ⟨4, EH4.w⟩ [0, 4] 2 = some ab4 := by decide
/-- Every frame of the top `id (a ; b)` is `a ; b`. -/
example : sliceD EH4.sig ⟨4, EH4.w⟩ [2, 0] 2 = some ab4 := by decide
/-- The singular frame of `w` is a 3-diagram with one event, `w` itself. -/
example : (sliceAt EH4.sig ⟨4, EH4.w⟩ [1]).toOption.map heightsOf = some 3 := by decide

/-! ## Events: the frames around an event are its checked boundaries -/

example : eventChecks EH.sig ⟨3, halfBraid⟩ 0 = true := by decide
example : eventChecks EH.sig ⟨3, halfBraid⟩ 1 = true := by decide
example : eventChecks EH4.sig ⟨4, EH4.w⟩ 0 = true := by decide
example : eventChecks EH4.sig ⟨3, hk⟩ 0 = true := by decide
example : eventChecks EH4.sig ⟨3, hk⟩ 1 = true := by decide
example : eventChecks Mon.sig ⟨3, Mon.assoc⟩ 0 = true := by decide
/-- The event `S0` of the half braid is the contraction `a ; b ⇛ a | b`. -/
example : (eventAt EH.sig ⟨3, halfBraid⟩ 0).toOption.bind (asDim 3) = some K1EckmannHiltonTest.interchange := by
  decide
/-- No event past the last cospan. -/
example : eventChecks EH4.sig ⟨4, EH4.w⟩ 1 = false := by decide

/-! ## The scene documents -/

def sceneW (path : List Nat) : NScene := nsceneAt EH4.sig "w" (gensOf EH4) ⟨4, EH4.w⟩ path

-- A 4-diagram sends no geometry; the navigator has one free axis.
#guard (sceneW []).slice?.isNone && (sceneW []).axes.size == 1 && (sceneW []).error?.isNone
-- Lock the time axis at the bottom: a 3-dimensional frame with geometry.
#guard ((sceneW [0]).slice?.map (·.dim)) == some 3
#guard ((sceneW [0]).axes.map (·.locked?)) == #[some 0, none]
#guard ((sceneW [0]).axes.map (·.eventLabels)) == #[#["w"], #["h", "k"]]
#guard ((sceneW [0]).axes.map (·.eventsChecked)) == #[#[true], #[true, true]]
-- Every occurrence is the full coordinate in `w`: the locked path, then the slice coordinate.
#guard (sceneW [0, 1]).slice?.all fun s =>
  s.points.all fun p => p.occ == #[0, 1] ++ p.coord && p.coord.size == 2
-- Edges are between points of the slice.
#guard (sceneW [0, 1]).slice?.all fun s => s.edges.all fun e => e.src < s.points.size && e.tgt < s.points.size
-- The 2-dimensional frame `a ; b` has the two scalar vertices, each a point of dimension 2.
#guard ((sceneW [0, 0]).slice?.map fun s => (s.points.filter (·.dim == 2)).map (·.gen)) == some #[1, 2]
-- Errors: out of range, too long.
#guard (sceneW [7]).error?.isSome
#guard (sceneW [0, 0, 0, 0, 0]).error?.isSome

/-! ## `#diagram_view` -/

/--
info: halfBraidCell : a ; b ⇒ b ; a, a 3-diagram over EH; outermost axis: 5 heights, 2 event(s): S0 (a, b), S1 (a, b)
-/
#guard_msgs in #diagram_view halfBraidCell

/--
info: wCell : h ; k ⇒ id (a ; b), a 4-diagram over EH4; outermost axis: 3 heights, 1 event(s): S0 (w)
-/
#guard_msgs in #diagram_view wCell

/--
info: hk : a ; b ⇒ a ; b, a 3-diagram over EH4; outermost axis: 5 heights, 2 event(s): S0 (h), S1 (k)
-/
#guard_msgs in #diagram_view hk using EH4

/-- error: #diagram_view: a `Diag 3` needs a presentation: `#diagram_view t using P` -/
#guard_msgs in #diagram_view hk

end Diagram.Tests.NScene
