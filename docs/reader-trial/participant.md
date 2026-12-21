# Reader trial: instructions and questions

Thank you for taking part. We are testing whether a **diagram reader** in Lean's InfoView lets
someone understand a proof they did not write. We are testing the tool, not you. Think aloud,
and point at the screen when you answer.

## How to read

- The file is `diagram/Tests/ReaderTrial/Trial.lean`. Put the cursor inside a proof (`part1`,
  `part2a`, `part2b`).
- The **Diagram reader** panel lists the proof's steps. For each step it shows the diagram
  before and the diagram after.
  - Wires are objects, and boxes are morphisms.
  - A diagram is read from top to bottom.
  - `β` marks a crossing and `β⁻¹` its inverse.
- The *structure* toggle shows the associators and unitors that the main view hides.
- Please answer from the panel. You may read the Lean statement. The tactic names are part of
  the UI, but the question is what each step does to the picture.

## Part 1: `part1`

`A` is a Hopf monoid in a braided category: multiplication `μ`, unit `η`, comultiplication `Δ`,
counit `ε`, antipode `𝒮`. Call the two inputs `x` and `y`, and write `Δ x = x₁ ⊗ x₂`,
`Δ y = y₁ ⊗ y₂`.

1.1. How many crossings does the left-hand side have at the start? Is each a crossing or an
     inverse crossing? Which strands cross?
1.2. Which steps apply the antipode law? For each one, say which pair of strands it contracts
     (in terms of `x₁, x₂, y₁, y₂`) and on which strand of the pair `𝒮` sits.
1.3. What is left in the picture after each antipode step?
1.4. Explain in one or two sentences why the two crossings at the start can be treated as one.
     Point at the step that does this.

## Part 2: `part2a` and `part2b`

`f : A ⟶ B` is a morphism of monoids, and `M` is a `B`-module (action `γ[B,M]`). Both proofs
show that `f ⊵ₗ M ≫ γ[B,M]` makes `M` an `A`-module.

2.1. In `part2a`, what happens to `f`? Which step makes it disappear, and what property of `f`
     does that step use?
2.2. In `part2b`, the left side starts with one copy of `f` and the right side with two. Which
     step makes the numbers of copies agree, and how?
2.3. Which step of `part2b` changes the right-hand side by moving one box past another without
     using any law about `f`, `μ` or `γ`?
