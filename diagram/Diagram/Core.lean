module

public import Diagram.Core.Basic
public import Diagram.Core.Code
public import Diagram.Core.Error
public import Diagram.Core.Check
public import Diagram.Core.Rules
public import Diagram.Core.Address
public import Diagram.Core.Codec
public import Diagram.Core.Examples

/-!
# Diagram.Core

Lean/Std-only finite codes for iterated zigzags (PLAN §5.1, §7.1 K0): heights and
addresses with codecs, the sparse (homotopy-rs style) code `Diag n`/`Rew n`, total
checks with typed errors, composition, wire trees, and the K0 examples.  The
mathematical specification and the proofs relating it to these codes live in
`Diagram.Theory.Shape`.
-/
