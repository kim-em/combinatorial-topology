import Diagram.Internal.Explode
import Diagram.Internal.Presentation
import Diagram.Internal.Build
import Diagram.Internal.Spec
import Diagram.Internal.Walk
import Diagram.Internal.Cell

/-!
# Diagram.Internal — the internal language (PLAN §7.1 K1)

Finite presentations stratified by dimension over the K0 codes: checked declarations with
computed frame labels and atomic double cones (`Presentation`), formation operations
(`Build`), boundary terms (`Spec`), checked presentations, diagrams and cells (`Cell`).
The elaborator (`diagram_signature`, `diagram internal using`) is `Diagram.Tactic.Internal`.
-/
