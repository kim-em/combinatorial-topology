# M4: ordinary theorem export (`#diagram_export`)

PLAN §8.2 ("an optional ordinary Lean proof expansion for review"), §8.4 ("each shortcut can be
expanded to its ordinary Lean rewrites"), §11.1 item 5, §10.2 M4.

`#diagram_export thm` (or `#diagram_export thm as name`) is in `Diagram/Tactic/Export.lean`. It
prints a theorem proved with the diagram tactics as ordinary Lean text.

**The statement.** It is printed with explicit, named binders. Inaccessible instance names
become `inst_k`, and a name that is a token is escaped as `«η»`. The universe list is explicit.
Universe levels are printed in a binder's type only when the binder would otherwise hide them,
as in `[Bicategory.{w₁, v₁, u₁} B]`.

**The proof.** It is a `calc` through the intermediate morphisms. Each step is closed by a
Mathlib-only tactic, tried in this order:

1. `monoidal` or `bicategory`. A variant runs `simp only [tensorHom_def]` first, because
   Mathlib's `monoidal` treats `⊗ₘ` as an atom.
2. `rw [r]` or `rw [← r]`, where `r` is the instantiated rule of the diagram step. Rules that
   are declared under `Diagram`, such as template laws, are unfolded to their bodies:
   `LaxTensor.slide F f g` becomes `Functor.LaxMonoidal.μ_natural F f g`.
3. `exact` of the step's own proof, printed explicitly, provided it mentions no project
   constant.

**How the steps are found.** The proof term of a diagram proof is a chain of `Eq.trans`. The
chain is flattened, pushing `Eq.symm`, `congrArg` and the project's congruence lemmas
(`chain_congr_*`, `split_*`) inside it. Steps whose ends do not meet syntactically are bridged
by structural steps. Consecutive structural steps are then merged, so the `calc` shows one line
per rule application, plus one coherence line between rule applications where one is needed.

**The check.** Before printing, the command elaborates the generated text under a scratch name
and then discards it. It checks two things:

- the text proves the original statement;
- the transitive dependencies of its proof contain no constant of this project (namespace
  `Diagram`, modules `Diagram.*` and `Tests.*`, or the current file, which covers the diagram
  proof's auxiliary coherence lemmas) beyond those the statement itself mentions.

**Tests.** `Tests/Export/Basic.lean` exports three proofs, under `#guard_msgs`, and checks one
rejection:

- the C3 smoke test, proved with a template law;
- R3's left convolution branch: an exchange and three rules under whiskering;
- T1's bicategory zigzag idempotence, where the rule is a hypothesis; this one is renamed with
  `as`.

`Tests/Export/MathlibOnly.lean` imports only Mathlib and contains the three printed texts
verbatim. `scripts/replay.sh` replays it.

**Limits.**

- The goal of a diagram proof must be an equation of morphisms or 2-cells.
- If no Mathlib-only tactic is found for a step, the command fails, names the step and shows
  its equation.
- Printed terms must re-elaborate in the file's scope, so the scope's `open`s matter. The
  Mathlib-only file uses the same `open`s as the file that exported the texts.
