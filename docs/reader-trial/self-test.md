# Self-test: read two proofs from the panel alone

This test checks whether the reader panel lets you follow a proof you have not seen. Try it
before reading [R6.md](R6.md) and [R4.md](R4.md), because those walkthroughs contain the
answers. Each answer below is folded. Open it when you have your own.

## Setup

- Open [Trial.lean](../../diagram/Tests/ReaderTrial/Trial.lean). It contains copies of the R6
  helper `mul_antipode₂` and the R4 laws `one_smul` and `mul_smul`, with every comment removed.
- Put the cursor inside a proof. The **Proof reader** panel lists its steps, and shows the diagram
  before and after each one.
  - Wires are objects, and boxes are morphisms.
  - Diagrams are read from top to bottom.
  - `β` marks a crossing and `β⁻¹` its inverse.
  - The *structure* toggle shows the associators and unitors.
- Step numbers below count the tactic lines of each proof from 1, which is the order the panel
  lists them in.
- Try to answer from the pictures rather than from the tactic names. An answer read off a name
  alone (for example "the step called `contract_antipode`", with no strands) is a sign that the
  picture did not carry the information. Note it as a finding about the panel.

## Part 1: `part1` (Mathlib's `HopfObj.mul_antipode₂`)

`A` is a Hopf monoid in a braided category. The inputs are `x ⊗ y`, with `Δ x = x₁ ⊗ x₂` and
`Δ y = y₁ ⊗ y₂`. The proof starts at
[Trial.lean:48](../../diagram/Tests/ReaderTrial/Trial.lean#L48) `diagram_rw lhs [MonObj.mul_assoc_flip A]`.

**1.1.** How many crossings does the left-hand side have at the start? Is each one a crossing or
an inverse crossing? Which strands cross?

<details><summary>Answer</summary>

There are two crossings, both `(β_ A A).hom` (`β`, not `β⁻¹`).
- **First crossing:** `x₂` crosses `y₁`, turning `x₁ x₂ y₁ y₂` into `x₁ y₁ x₂ y₂`.
- **Between them**, `μ` multiplies `x₁ y₁`.
- **Second crossing:** `x₂` crosses `y₂`.

You can see this in step 1's *before* diagram. Full table: [R6.md](R6.md), the first table of
`mul_antipode₂`.
</details>

**1.2.** Which steps apply the antipode law? For each one, which pair of strands does it contract
(in terms of `x₁, x₂, y₁, y₂`), and on which strand of the pair does `𝒮` sit?

<details><summary>Answer</summary>

There are two, and both are `diagram_contract_antipode`:
- **Step 5** ([Trial.lean:52](../../diagram/Tests/ReaderTrial/Trial.lean#L52) `diagram_contract_antipode`)
  contracts `y₁ · S y₂`.
- **Step 9** ([Trial.lean:56](../../diagram/Tests/ReaderTrial/Trial.lean#L56) `diagram_contract_antipode`)
  contracts `x₁ · S x₂`.

In both, `𝒮` is on the **right** strand of the pair, so the law is `HopfObj.antipode_right`
(`Δ ≫ A ◁ 𝒮 ≫ μ = ε ≫ η`). Steps 1–2 regroup the products so that `y₁` meets `S y₂`, and step 4
moves `Δ y` past the fused crossing. See [R6.md](R6.md), steps 1–5.
</details>

**1.3.** What is left in the picture after each antipode step?

<details><summary>Answer</summary>

- **After step 5:** `ε` on `y`, then a unit `η` in its place. Step 6 (`mul_one`) removes `x₁ · 1`.
  Steps 7–8 move `ε y` above the crossing, which then crosses the unit object and disappears.
- **After step 9:** `ε` on `x`, then `η`. Step 10 closes the goal, because the two counits are
  independent and commute.
</details>

**1.4.** Why can the two crossings at the start be treated as one? Point at the step that does
this.

<details><summary>Answer</summary>

Step 3 ([Trial.lean:50](../../diagram/Tests/ReaderTrial/Trial.lean#L50) `diagram_rw lhs [← BraidedCategory.hexagon_forward A A A]`)
reads the forward hexagon backwards. `x₂` crossing `y₁` and then `y₂` is one crossing of `x₂` with
`y₁ ⊗ y₂`. After it, step 4 can slide `Δ y` through that single crossing. See [R6.md](R6.md),
step 3.
</details>

## Part 2: `part2a` and `part2b` (Mathlib's `Mod.scalarRestriction`)

`f : A ⟶ B` is a monoid morphism and `M` is a `B`-module with action `γ[B,M]`. Both proofs show
that `f ⊵ₗ M ≫ γ[B,M]` makes `M` an `A`-module.

**2.1.** In `part2a`, what happens to `f`? Which step makes it disappear, and which property of
`f` does that step use?

<details><summary>Answer</summary>

1. Step 1 merges the two scalars into one, `(η ≫ f) ⊵ₗ M`.
2. Step 2 ([Trial.lean:73](../../diagram/Tests/ReaderTrial/Trial.lean#L73) `action_scalar_rw lhs [IsMonHom.one_hom f] at 1 1 2`)
   rewrites `η ≫ f` to `η` inside that scalar. `f` preserves the unit, and this is where `f`
   disappears.
3. Step 3 is the `B`-module unit law.

See [R4.md](R4.md), `one_smul`.
</details>

**2.2.** In `part2b`, the left side starts with one copy of `f` and the right side with two. Which
step makes the numbers of copies agree, and how?

<details><summary>Answer</summary>

Step 4 ([Trial.lean:84](../../diagram/Tests/ReaderTrial/Trial.lean#L84) `action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2`).
- Step 3 has first collected the left side into `(μ ≫ f) ⊵ₗ M ≫ γ`.
- Step 4 rewrites `μ ≫ f` to `f ▷ A ≫ B ◁ f ≫ μ` inside the scalar. `f` preserves
  multiplication, and the one `f` becomes two.
- Step 5 swaps the two copies.

See [R4.md](R4.md), `mul_smul` steps 3–5.
</details>

**2.3.** Which step of `part2b` changes the right-hand side by moving one box past another,
without using any law about `f`, `μ` or `γ`?

<details><summary>Answer</summary>

Step 1 ([Trial.lean:81](../../diagram/Tests/ReaderTrial/Trial.lean#L81) `action_exchange rhs at 3`).
- *Move:* `f ⊵ₗ M` moves above the inner action `A ⊴ₗ γ`.
- *Why no law is needed:* the two layers act on different strands, so this is an interchange
  of independent layers.

Step 2 then applies the module associativity `assoc_flip`. See [R4.md](R4.md), `mul_smul`
step 1.
</details>
