import Diagram.Widget -- editor only
import Tests.Widget.NSceneFixtures

/-! Fixture of the internal editor (M3): cells over `Mon` built by picking occurrences in the
viewer of the internal editor marker. -/

open Diagram.Core Diagram.Internal Diagram.Tests.NScene

namespace Diagram.Tests.InternalEdit

/-- Two multiplications `f f f ⇛ f`, picked in the 2D slice. -/
def twoMul : Cell Mon 2 fff f1 := by
  diagram? internal using Mon
    start fff

/-- Associativity, picked in the 3D view. -/
def assocMove : Cell Mon 3 monL monR := by
  diagram? internal using Mon
    start monL

end Diagram.Tests.InternalEdit
