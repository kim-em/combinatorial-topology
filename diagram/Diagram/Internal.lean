module

public import Diagram.Internal.Explode
public import Diagram.Internal.Presentation
public import Diagram.Internal.Build
public import Diagram.Internal.Spec
public import Diagram.Internal.Walk
public import Diagram.Internal.Cell
public import Diagram.Internal.Lens
public import Diagram.Internal.Dense
public import Diagram.Internal.Cod
public import Diagram.Internal.ConeMap
public import Diagram.Internal.CompCheck
public import Diagram.Internal.Contract
public import Diagram.Internal.Expand
public import Diagram.Internal.Eval
public import Diagram.Internal.Normalize
public import Diagram.Internal.NormalizeEncode
public import Diagram.Internal.NormalizeCheck

/-!
# Diagram.Internal — the internal language (PLAN §7.1 K1)

Finite presentations stratified by dimension over the K0 codes: checked declarations with
computed frame labels and atomic double cones (`Presentation`), formation operations
(`Build`), boundary terms (`Spec`), checked presentations, diagrams and cells (`Cell`),
the block lens laws (`Lens`) and the one-level agreement of the sparse checker and
composite with the dense model (`Dense`, `Cod`), and the cone checker against `ZMap.OK`
(`ConeMap`), closure of checked rewrites under sparse composition (`CompCheck`), and the
contraction proposer and checker (`Contract`, K4), and the expansion proposer and checker (`Expand`, K5), and evaluation of checked cells in
stated models (`Eval`, K1-eval), and the judgments `Equiv internal` and `Normal internal` on codes
with their kernel certificates (`Normalize`, N4), the round trip of their encoder (`NormalizeEncode`), and the check of encoded diagrams
(`NormalizeCheck`).
The elaborator (`diagram_signature`, `diagram internal using`) is `Diagram.Tactic.Internal`.
-/
