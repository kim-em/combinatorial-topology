# Reader trial: answer key (facilitator only)

Step numbers count the tactic lines of each proof from 1, which is the order in which the
reader panel lists them. The proofs are copies of `Tests/Reproofs/R6MulAntipode.lean`
(`mul_antipode₂`) and `Tests/Reproofs/R4ScalarRestriction.lean` (`one_smul`, `mul_smul`). Each
source line carries a comment, which is the authors' own reading.

## Part 1 (`part1`, Mathlib's `HopfObj.mul_antipode₂`: `(x y) ⋆ S(y) S(x) = ε`)

**1.1. Crossings.** There are two crossings, both positive. Both are `(β_ A A).hom`, drawn `β`,
and neither is an inverse.

- **First crossing** (`A ◁ (β_ A A).hom ▷ A`). The strands are `x₁ x₂ y₁ y₂`, and `x₂` crosses
  `y₁`, giving `x₁ y₁ x₂ y₂`.
- **Then** `μ ▷ A ▷ A` multiplies `x₁ y₁`.
- **Second crossing** (`A ◁ (β_ A A).hom`). `x₂` crosses `y₂`, giving `(x₁y₁) y₂ x₂`.
- **Then** `𝒮 ⊗ 𝒮` and the two multiplications follow.

Evidence in the panel: step 1's *before* diagram, which has two `β` nodes with their over-strand
markers.

**1.2. Antipode applications.** There are two, at step 5 and step 9 (both
`diagram_contract_antipode`).

- **Step 5** contracts `y₁ · 𝒮(y₂)`: the pattern `Δ y ≫ y₁ ⊗ 𝒮 y₂ ≫ μ`.
- **Step 9** contracts `x₁ · 𝒮(x₂)`.
- **Side of `𝒮`.** In both, `𝒮` is on the **right** strand of the pair, which is Mathlib's
  `HopfObj.antipode_right` (`Δ ≫ A ◁ 𝒮 ≫ μ = ε ≫ η`).

Before step 5:

- **Step 1** (`mul_assoc_flip`) and **step 2** (`mul_assoc`) regroup the products as
  `x₁ · (y₁ · 𝒮 y₂)`, in the reading `(x₁y₁ · S y₂) · S x₂`, then `(x₁ · y₁ S y₂) · S x₂`.
- **Step 4** (`braiding_naturality_right`) moves `Δ y` past the fused crossing, so that `y₁` and
  `𝒮 y₂` meet.

**1.3. After each antipode step.**

- **After step 5**, the contracted pair becomes `ε` (on `y`) followed by `η`. Step 6
  (`mul_one`) removes `x₁ · 1`.
- **Steps 7 and 8** move `ε y` before the crossing, and the crossing with the unit is then
  trivial (`braiding_tensorUnit_right`).
- **After step 9**, the pair `x₁ 𝒮 x₂` becomes `ε` (on `x`) followed by `η`.
- **Step 10** (`diagram_close`) is structural: the two counits are independent, so
  `ε x · ε y ≫ η` agrees with `(ε ⊗ ε) ≫ λ ≫ η` up to coherence and interchange.

**1.4. One crossing.** Step 3 (`← hexagon_forward`) reads the forward hexagon backwards. The two
consecutive crossings of `x₂`, first with `y₁` and then with `y₂`, are one crossing of `x₂` with
`y₁ ⊗ y₂`. After step 3, `x₂` crosses both `y` strands at once. This is what lets step 4 slide
`Δ y` through.

## Part 2 (`Mod.scalarRestriction`: `f ⊵ₗ M ≫ γ[B,M]` is an `A`-action)

**2.1. `part2a` (unit law).**

1. Step 1 (`action_collect`) merges the two scalars acting on `M` into one scalar,
   `(η ≫ f) ⊵ₗ M`.
2. Step 2 (`action_scalar_rw … IsMonHom.one_hom f`), inside that scalar, rewrites `η ≫ f` to
   `η`. This uses the fact that **`f` preserves the unit**, and it is the step where `f`
   disappears.
3. Step 3 is the `B`-module unit law `η ⊵ₗ M ≫ γ = λ`.
4. Step 4 is structural.

**2.2. `part2b` (associativity).** The right side has two copies of `f`, one in `A ⊴ₗ f ⊵ₗ M`
and one in `f ⊵ₗ M`. The left side has one.

- Step 3 (`action_collect lhs`) makes the left side `(μ ≫ f) ⊵ₗ M ≫ γ`.
- **Step 4** (`action_scalar_rw … IsMonHom.mul_hom f`) rewrites `μ ≫ f` to
  `f ▷ A ≫ B ◁ f ≫ μ` inside the scalar. This uses the fact that **`f` preserves
  multiplication**, and it turns one `f` into two.
- Step 5 exchanges the two `f`s inside the scalar.
- Step 6 closes by coherence of the action.

**2.3. Pure interchange on the right-hand side.** **Step 1** (`action_exchange rhs at 3`)
moves `f ⊵ₗ M` past the inner action `A ⊴ₗ γ`. These are independent layers, so no law about
`f`, `μ` or `γ` is used. Step 2 then applies the `B`-module associativity (`assoc_flip`).
