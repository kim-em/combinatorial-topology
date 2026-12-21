module

public import FCT.Truss.Interval
public import FCT.Truss.IntervalClassification
public import FCT.Truss.Bordism
public import FCT.Truss.OpenBordism
public import FCT.Truss.Tower

/-!
# Fresh truss theory (W1 native interfaces)

1-trusses (`FCT.Truss.Interval`, `FCT.Truss.IntervalClassification`), bordisms and labelled
bordisms (`FCT.Truss.Bordism`, `FCT.Truss.OpenBordism`), and
1-truss bundles and towers (`FCT.Truss.Tower`).  Design decisions (universes, variance, label
strictness, boundary data) are recorded in the module docstrings and in
`docs/ReferenceResults.md` §"W1 interface decisions".  This is an independent development: it
imports only Mathlib and cites Wei's Lean development and Dorn–Douglas as references.
-/
