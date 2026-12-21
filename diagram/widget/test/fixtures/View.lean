import Diagram.Widget.View
import Tests.Widget.NSceneFixtures

/-! Fixture of the n-dimensional viewer (M3): the Eckmann–Hilton half braid (dimension 3), the
4-cell `w` (dimension 4), and their checked boundaries, each shown by `#diagram_view`. -/

open Diagram.Core Diagram.Internal Diagram.Tests.NScene
open K1EckmannHiltonTest (EH ab ba)

#diagram_view halfBraidCell
#diagram_view ab using EH
#diagram_view ba using EH
#diagram_view wCell
#diagram_view hk using EH4
#diagram_view idab using EH4
#diagram_view assocCell
