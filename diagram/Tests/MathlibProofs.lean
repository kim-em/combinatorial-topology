/-
R0 benchmark baselines (PLAN.md §8.4, §11.1): Mathlib proofs of the R1–R8 targets and the
derived tests, restated with statement-identity checks and dependency audits.
See `Tests/MathlibProofs/MANIFEST.md`.
-/
module

import Tests.MathlibProofs.Check
import Tests.MathlibProofs.Audit
import Tests.MathlibProofs.R1BraidingLeftUnitor
import Tests.MathlibProofs.R2BimonCompatibility
import Tests.MathlibProofs.R3HomAntipode
import Tests.MathlibProofs.R4ScalarRestriction
import Tests.MathlibProofs.R5TensorAssociativity
import Tests.MathlibProofs.R6MulAntipode
import Tests.MathlibProofs.R7AntipodeComul
import Tests.MathlibProofs.R8AntipodeAntipode
import Tests.MathlibProofs.DerivedBraidedModule
import Tests.MathlibProofs.DerivedAntipodeUnique
import Tests.MathlibProofs.AuxInputs
