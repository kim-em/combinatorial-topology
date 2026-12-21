import Diagram.Core.Examples
import Diagram.Core.Address
import Diagram.Core.Codec

/-! Address and code round trips, kernel-checked. -/

namespace Diagram.Core.Tests.Address

open Diagram.Core Diagram.Core.Examples

/-- The `m` vertex: singular height 0 in dimension 2, singular height 0 in the slice. -/
def mVertex : Location := { point := [.singular 0, .singular 0] }
/-- The second input wire of `m`, at the bottom regular slice. -/
def input1 : Location := { point := [.regular 0, .singular 1] }
/-- The same point addressed in the source boundary. -/
def input1Src : Location := { boundary := some ⟨.source, 0⟩, point := [.singular 1] }
/-- The left region in the iterated boundary. -/
def leftPt : Location := { boundary := some ⟨.source, 1⟩, point := [] }

example : isOk (checkLocation monoidSig 2 mult mVertex) = true := by decide
example : isOk (checkLocation monoidSig 2 mult input1) = true := by decide
example : isOk (checkLocation monoidSig 2 mult input1Src) = true := by decide
example : isOk (checkLocation monoidSig 2 mult leftPt) = true := by decide

/-- Rejections: the output slice has only one wire; there is no singular height 1;
too few components; boundary too deep. -/
example : errKind? (checkLocation monoidSig 2 mult { point := [.regular 1, .singular 1] }) =
    some (.address 3 3) := by decide
example : errKind? (checkLocation monoidSig 2 mult { point := [.singular 1, .regular 0] }) =
    some (.address 3 3) := by decide
example : errKind? (checkLocation monoidSig 2 mult { point := [.singular 0] }) =
    some (.addressLength 1 0) := by decide
example : errKind? (checkLocation monoidSig 2 mult { boundary := some ⟨.target, 2⟩, point := [] }) =
    some (.boundaryDepth 2 2) := by decide

/-- Flat wire form and both round trips on a concrete address. -/
def aVertex : Diagram.Core.Address monoidSig mult := ⟨mVertex, by decide⟩

example : aVertex.toNats = [0, 1, 1] := rfl
example : Diagram.Core.Address.ofNats? monoidSig mult [0, 1, 1] = some aVertex :=
  Diagram.Core.Address.ofNats?_toNats aVertex
example : (Diagram.Core.Address.ofNats? monoidSig mult [1, 3]).map (·.loc) = some input1Src := by
  decide
example : (Diagram.Core.Address.ofNats? monoidSig mult [0, 3, 0]).isNone = true := by decide

/-- Wire-tree round trips of the examples (the general theorem is
`Diag.ofTree?_toTree`; these also run the decoder in the kernel). -/
example : Diag.ofTree? 2 mult.toTree = some mult := by decide
example : Diag.ofTree? 1 twoCospan.toTree = some twoCospan := by decide
/-- A dimension mismatch is rejected by decoding. -/
example : (Diag.ofTree? 2 twoCospan.toTree).isNone = true := by decide

end Diagram.Core.Tests.Address
