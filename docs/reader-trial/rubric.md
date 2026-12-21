# Reader trial: rubric

Each question is scored 0, 1 or 2:

| Score | Meaning |
|---|---|
| 2 | Correct and complete, justified from the panel (a diagram, a layer, or the before/after of a step), with no hint |
| 1 | Correct, but only after the allowed hint, *or* only from the Lean source text, *or* partly correct (for example the right step but the wrong strands) |
| 0 | Wrong, or no answer within 7 minutes |

Per question, also record the time and whether the reader's evidence came from the **panel** or
from the **source**. An answer read off the tactic name alone (for example "the step called
`contract_antipode`" with no strands) scores at most 1 on 1.2.

## Per-question notes

- **1.1.**
  - Score 2: both counts right (two crossings, both `β`, not `β⁻¹`), plus the strands of at
    least the first crossing.
  - Score 1: the count only.
- **1.2.**
  - Score 2: both antipode steps found, both pairs right, and the side of `𝒮` right.
  - Score 1: both steps found with one detail wrong, or only one step found.
- **1.3.**
  - Score 2: for each step, a counit followed by a unit on the contracted pair.
  - Score 1: "it simplifies" with the right location.
- **1.4.**
  - Score 2: names the hexagon step and says that `x₂` now crosses `y₁ ⊗ y₂` at once.
  - Score 1: names the step without the reason.
- **2.1.**
  - Score 2: `f` is merged into the unit scalar (`η ≫ f`), then removed by `f` preserving the
    unit.
  - Score 1: only one of the two steps.
- **2.2.**
  - Score 2: the left side's `μ ≫ f` is rewritten to `f ⊗ f` followed by `μ` (`f` preserves
    multiplication), inside the scalar.
  - Score 1: right step, with no explanation.
- **2.3.**
  - Score 2: the first step on the right-hand side (an exchange of independent layers).
  - Score 1: any exchange step of the proof.

## Aggregation

- **Per reader:** a total out of 14.
- **Per PLAN checklist item:** the share of readers who score 2.
  - crossing direction: 1.1;
  - antipode applications: 1.2 and 1.3;
  - role of `f`: 2.1 and 2.2.

The pass criterion is in `README.md`. Report the evidence column too: an item answered mostly
from the source text is a UI finding even when it is answered correctly.
