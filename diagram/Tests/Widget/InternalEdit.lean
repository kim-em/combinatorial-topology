import Diagram.Widget
import Tests.Widget.NSceneFixtures

/-!
# The internal editor: headless tests of the moves at an occurrence

`candidatesAt` is what `rpcInternalSuggest` and `rpcInternalEdit` compute. The end-to-end
loop (pick → checked move → versioned edit → re-elaboration) is in `widget/test/protocol.mjs`
(`ONLY=iedit`) and `browser.mjs`, and its result is `Tests/Widget/ReplayInternalEdit.lean`.
-/

open Lean Diagram.Core Diagram.Internal Diagram.Widget Diagram.Tests.NScene

namespace Diagram.Tests.InternalEditUnit

/-- The identity on `f f f`, with goal target `f`. -/
def v : ViewData := { title := "t", sig := Mon.sig, gens := gensOf Mon, diag := ⟨2, Diag.identity fff⟩,
                      cones := Mon.cones }
def ctx : InternalEditCtx := { marker := default, insertAt := default, indent := 4, n := 1,
                               goalTgt := f1, closeText? := some "f1", closed := false }

-- The first wire is covered by the first embedding of `m`'s source `f f` only; the middle wire by both.
#guard ((candidatesAt v ctx [0, 1]).filter (·.boundary? == some "target")).map (·.line) == #["attach m at target #1"]
#guard ((candidatesAt v ctx [0, 3]).filter (·.boundary? == some "target")).map (·.line) ==
  #["attach m at target #1", "attach m at target #2"]
#guard (candidatesAt v ctx [0, 3]).all (·.ok)
-- The move's result: one fewer wire.
#guard ((candidatesAt v ctx [0, 5]).find? (·.line == "attach m at target #2")).bind (·.after?) ==
  some "f ; f ; f ⇒ f ; f"
-- A point that is not on a boundary slice offers nothing.
#guard (candidatesAt { v with diag := ⟨2, diagram% Mon (m f)⟩ } ctx [1, 1]).isEmpty
-- `finish` is offered once the target is the goal's.
#guard ((candidatesAt { v with diag := ⟨2, diagram% Mon ((m f) ; m)⟩ } ctx [4, 1]).map (·.line)) ==
  #["finish f1"]

/-- The marker form elaborates the same steps; with `finish` it closes the goal. -/
def closed : Cell Mon 2 fff f1 := by
  diagram? internal using Mon
    start fff
    attach m at target #1
    attach m at target
    finish f1

example : closed.code = (diagram% Mon ((m f) ; m)) := by decide

end Diagram.Tests.InternalEditUnit
