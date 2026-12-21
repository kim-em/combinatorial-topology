import DiagramTauCeti.Lift
import DiagramTauCeti.Presentation
import DiagramTauCeti.Pivotal
import DiagramTauCeti.Examples.Frobenius
import DiagramTauCeti.Examples.BraidedRigid
import DiagramTauCeti.Reproofs.PivotalTrace
import DiagramTauCeti.Ribbon
import DiagramTauCeti.Examples.Ribbon
import DiagramTauCeti.Reflect
import DiagramTauCeti.Examples.Reflect
import DiagramTauCeti.Refute
import DiagramTauCeti.Examples.Refute
import DiagramTauCeti.TensorBridge
import DiagramTauCeti.Examples.TensorBridge
import DiagramTauCeti.FunctorPresentation
import DiagramTauCeti.Examples.FunctorPresentation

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
* `DiagramTauCeti.Ribbon` (a `module`): templates `Balanced` (the twist, `twistHom`), `Ribbon`
  (the ribbon law, a separate template) and `PivotalTrace` (left and right traces, their
  orientation reversal and cyclicity); twists and traces with orientation reversed in
  `DiagramTauCeti.Examples.Ribbon`.
* `DiagramTauCeti.Reflect`: `diagram_reflect`, which moves a goal of a braided category `C` to Tau
  Ceti's free braided category on the tautological signature of `C` (PLAN §8.2 C2).
* `DiagramTauCeti.Refute`: `diagram_refute`, a kernel-checked report that a braided goal does not
  follow from the braided axioms, by Tau Ceti's `FreeBraided.exponentSum`.
* `DiagramTauCeti.TensorBridge` (a `module`): T0's internal signatures, free terms and models as
  Tau Ceti tensor signatures, morphisms of the free monoidal category and interpretations, with
  evaluation compatibility and descent to the presented category (PLAN §8.2 C2).
* `DiagramTauCeti.FunctorPresentation` (a `module`): the lax / strong monoidal-functor families
  as a finite Tau Ceti presentation, with descent to every `[F.LaxMonoidal]` / `[F.Monoidal]`
  (PLAN §8.1 `LaxTensor` / `StrongTensor`).
* `DiagramTauCeti.Examples.*`, `DiagramTauCeti.Reproofs.*`: the Frobenius presentation end to
  end, braided and rigid presentations, and re-proofs of two pivotal trace lemmas.

This file is not a `module` because the `diagram` tactic files it imports are not yet
(`scripts/module-system-pending.txt`, tag `[TC]`).
-/
