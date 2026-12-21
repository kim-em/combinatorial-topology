module

public import Diagram.Internal.Eval.Model
public import Diagram.Internal.Eval.Eval
public import Diagram.Internal.Eval.Interchange
public import Diagram.Internal.Eval.Height

/-!
# Diagram.Internal.Eval — evaluation of internal diagrams in stated models (PLAN §7.1 K1)

The second semantics of K1, in dimensions `n ≤ 2`: stated models (`Eval.Model`), and the
evaluation and resolution of checked cells (`Eval.Eval`), and the binary interchanger
(`Eval.Interchange`).  See `docs-notes/K1-eval.md`.
-/
