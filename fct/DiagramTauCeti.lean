import DiagramTauCeti.Lift
import DiagramTauCeti.Presentation
import DiagramTauCeti.Pivotal
import DiagramTauCeti.Examples.Frobenius
import DiagramTauCeti.Examples.BraidedRigid
import DiagramTauCeti.Reproofs.PivotalTrace
import DiagramTauCeti.Reflect
import DiagramTauCeti.Examples.Reflect
import DiagramTauCeti.Refute
import DiagramTauCeti.Examples.Refute

/-!
# `Diagram.TauCeti`: Tau Ceti presentations and pivotal structures as diagram templates

PLAN §5.1 calls this layer `Diagram.TauCeti`; its modules are named `DiagramTauCeti.*` because
Lake would resolve `Diagram.TauCeti.*` to the `Diagram` library of the `diagram` package.  The
Lean namespace is `Diagram.TauCeti` (and `Diagram.Templates` for the templates).

* `DiagramTauCeti.Lift` (a `module`): strictness lemmas for `TensorSignature.Presented.lift`
  missing at our Tau Ceti pin (proposed upstream, `fct/docs-notes/TC-adapters.md`).
* `DiagramTauCeti.Presentation`: `diagram_presentation T for S R` — a Tau Ceti monoidal,
  braided or rigid presentation as a template (coupons → generators, relations → laws), and
  `presentation_transport` to evaluate diagram proofs in any interpretation.
* `DiagramTauCeti.Pivotal`: templates `RigidDuals` and `Pivotal` (Tau Ceti's
  `PivotalCategory`) with rotation moves.
* `DiagramTauCeti.Reflect`: `diagram_reflect`, which moves a goal of a braided category `C` to Tau
  Ceti's free braided category on the tautological signature of `C` (PLAN §8.2 C2).
* `DiagramTauCeti.Refute`: `diagram_refute`, a kernel-checked report that a braided goal does not
  follow from the braided axioms, by Tau Ceti's `FreeBraided.exponentSum`.
* `DiagramTauCeti.Examples.*`, `DiagramTauCeti.Reproofs.*`: the Frobenius presentation end to
  end, braided and rigid presentations, and re-proofs of two pivotal trace lemmas.

This file is not a `module` because the `diagram` tactic files it imports are not yet
(`scripts/module-system-pending.txt`, tag `[TC]`).
-/
