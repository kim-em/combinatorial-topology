# T1 breadth: monoidal functors, symmetry, duals, adjunctions, bicategories, a plugin

Pin: Mathlib `3b556f815b81`, Lean v4.38.0-rc2. PLAN §8.1 (second T1 table, extension contract),
§10.2 M2 authoring column.

## 1. What was added

| File | Contents |
|---|---|
| `Diagram/Tactic/MathlibCompat.lean` (appended) | Bicategory entry points: `bicategoryContext`, `isBicategoryCell`, `morWires`, `normalLayersBicat` (Mathlib's `BicategoryLike.eval` with the `Bicategory` context). |
| `Diagram/Conventional/Bicategory.lean` | The bicategory backend: `reify`, `denote`/`glue` (`≫`/`⊗≫` with `BicategoricalCoherence`), `exchangeLayers` (`Bicategory.whisker_exchange`), `rewriteBlock`, `insertAt`, `proveCoherentModExchange`, and the pattern-directed `rewriteAuto` (reusing `matchAtoms`/`planExpose`/`offsetsMatch` from `Select.lean`). Closer: Mathlib's `bicategory`. |
| `Diagram/Tactic/Bicategory.lean` | `diagram_show`, `diagram_rw … at i j`, `diagram_rw [rule] (occ n)?`, `diagram_exchange`, `diagram_insert`, `diagram_close` on 2-cells of a bicategory. Same syntax; each elaborator throws `unsupportedSyntax` on non-bicategory goals, so the monoidal elaborators run unchanged, and is `@[no_fallback]` so bicategory errors are reported as such. `diagram_show` prints the outer regions (objects) of each atom. |
| *(later, C2)* | `Diagram/Conventional/Bicategory.lean` and `Diagram/Tactic/BicategorySet.lean` are gone, and `Diagram/Tactic/Bicategory.lean` only imports the tactic modules. The engine in `Layered.lean`/`Select.lean` dispatches on the kind of morphism, so the monoidal elaborators and the widget serve 2-cells directly, and `diagram_show` prints the regions of 2-cells. See `C2-performance.md`. |
| `Diagram/Tactic/Template/Breadth.lean` | Templates `OplaxMonoidalFunctor`, `StrongMonoidalFunctor` (parents lax + oplax, from `extends`), `FunctorBox` (`map_comp`, `map_id`, box cancellation), `StrongFunctorBox` (opening a box through `◁`, `▷`, `⊗ₘ`), `SymmetricMonoidal`, `RigidPairing` (cup/cap, both snakes in both forms), `BicatAdjunction` (unit cup, counit cap, both zigzags with the composite spelled out). Extra Mathlib lemmas added downstream to `LaxMonoidalFunctor`/`OplaxMonoidalFunctor` with `attribute [diagram_law …]`. |
| `Diagram/Conventional/Select.lean` (small change) | `replayPlan`: `rewriteAuto` now performs the exchanges *planned* by `planExpose` (which moves dependent chains in the right order) and falls back to `gatherLayers`. Without it, an occurrence whose interleaved layers form a dependent chain (e.g. `g` then the cap consuming it) was found but could not be exposed. |
| `Tests/Reproofs/T1*.lean`, `Tests/Template/FrobeniusPlugin.lean`, `Tests/Breadth/BicatErrors.lean` | Re-proofs, examples, negative tests. |

## 2. Re-proofs (statement identical, `#audit_forbidden` clean, axioms standard)

Proof sizes are nonblank proof lines (Mathlib → ours).

| Mathlib lemma | Mathlib proof | ours | moves |
|---|---|---|---|
| `Bicategory.rightZigzag_idempotent_of_left_triangle` | 10 (4-step calc) | 5 | 3 exchanges, `h`, close |
| `Bicategory.Adjunction.comp_left_triangle_aux` | 12 | 5 | unfold, exchange, 2 zigzags, close |
| `Bicategory.Adjunction.comp_right_triangle_aux` | 12 | 5 | same |
| `Bicategory.conjugateEquiv_id` | 7 | 3 | unfold, zigzag, close |
| `Bicategory.conjugateEquiv_comp` | 12 (calc via `mateEquiv_vcomp`) | 3 | unfold, one pattern-directed zigzag, close |
| `comp_rightAdjointMate` (rigid) | 16 | 3 | unfold, one pattern-directed snake, close |
| `comp_leftAdjointMate` | 16 | 3 | same |
| `rightAdjointMate_comp` | 5 | 2 | unfold, close (interchange only) |
| `Functor.LaxMonoidal.left_unitality_inv` | 2 (8 rewrites) | 3 | insert box pair, unitality, close |
| `Functor.OplaxMonoidal.associativity_inv` | 2 (10 rewrites) | 3 | insert box pair, associativity, close |
| `Functor.Monoidal.map_associator_inv` | 4 (`cancel_epi` + 15 rewrites) | 5 | insert box pair, associativity, 2 cancellations, close |
| `SymmetricCategory.tensorμ_braid_swap` | 1 (`simp` with 3 lemmas) | 4 | expand, symmetry, expand, close |
| `SymmetricCategory.braiding_swap_eq_inv_braiding` | 1 (term) | 3 | insert inverse pair, symmetry, close |

The functor and symmetric targets are short `rw`/`simp` chains in Mathlib, so the gain there is
in readability (each line is a named diagram move) rather than length.

## 3. Downstream plugin

`Tests/Template/FrobeniusPlugin.lean` defines `FrobObj` (not in Mathlib) and `SpecialFrobObj`,
registers `FrobeniusMonoid`/`SpecialFrobenius` with one line each (parents from `extends`), adds a
derived law with `@[diagram_law FrobeniusMonoid]`, and proves the two Frobenius snakes
(self-duality) and spider fusion with pattern-directed `diagram_rw`s, plus palette and negative
tests.

## 4. Limitations and next steps

- The bicategory backend mirrors `Layered.lean` instead of sharing a backend-generic core; a
  generic `Backend` record (whisker/compose/coherence/closer) would remove the duplication. That
  is a refactor of a shared file, left to the owners of `Layered.lean`.
- Functor boxes are boxes (`F.map φ` is one atom), not nested sub-diagrams: the box is split,
  merged, cancelled and (for strong functors) opened by template laws, but the inside of a box is
  not editable in place. A nested-region reifier (as for actions) is the next step.
- Adjunctions of functors (`CategoryTheory.Adjunction`) are handled through `adj.toCat` in `Cat`;
  component-level goals in a plain category are not diagrams of this backend.
- The palette (`lawsAt`) checks laws through the monoidal `rewriteBlock` only; bicategory laws
  are usable by name but not yet listed by the palette.
