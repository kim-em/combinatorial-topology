# Tau Ceti's diagrammatic coherence development: notes for `Diagram.TauCeti`

Snapshot: TauCeti `origin/main` 234714a1a48 (2026-12-20), TauCetiRoadmap `origin/main`
(DiagrammaticCoherence README and STATUS of 2026-12-13), plus open PR #64129. "T" means
`TauCeti/CategoryTheory/Monoidal/`. This builds on PLAN.md §3.3 (suppliers), §5.1 (`Diagram.TauCeti`
imports Conventional + TauCeti) and §8.2 C2 ("For T integration map the same syntax to tensor
signatures and their interpretations, proving compatibility on generators, substitution and
evaluation").

## 1. What exists

All of it is **algebraic** (DC Layer 0, part of Layer 4). DC Layers 1–3 and 5–8 (geometric
diagrams, isotopy, the Joyal–Street/Shum coherence theorems, evaluation of geometric diagrams) are
untouched. Tau Ceti therefore gives us free categories and their universal properties, not
"isotopic pictures are equal".

| Row | Syntax and free category | Universal property (groupoid form) | Presentations | Substitution |
|---|---|---|---|---|
| Monoidal | `TensorSignature` (`Obj`, `Coupon`, `src tgt : Coupon → FreeMonoidalCategory Obj`); `S.FreeMonoidal`, raw `FreeMonoidal.Hom`, `HomEquiv`, `homMk`, `coupon`, `Hom.inductionOn` (`Free/TensorSignature/Basic`) | `Interpretation S D` (groupoid); `FreeMonoidal.lift`, `Interpretation.equivCoreMonoidalFunctor : Interpretation S D ≌ Core (MonoidalFunctor S.FreeMonoidal D)`; uniqueness `natTrans_ext`, `monoidalNatIso`, `wordIso`, `mapWordIso` (`…/Interpretation`) | `Presented S R` for `R : HomRel S.FreeMonoidal`, `Presented.equivModels`, descent (`Presentation/{Basic,Interpretation}`) | `Substitution S T`, `Hom.subst`, `toFunctor`, `comp`, `id`, associativity/unit laws (`…/Substitution`) |
| Braided | `FreeBraided S` (`β_hom`, `β_inv` raw constructors), no symmetry; exponent sums prove `braiding_comp_braiding_ne_id` | `equivCoreBraidedFunctor`, `FreeBraided.lift` | `PresentedBraided`, `equivModels` | `BraidedSubstitution` |
| Rigid | `DualitySignature` with `RigidObject` boundaries (tensor, unit, formal right and left duals); `FreeRigid S` | `DualitySignature.Interpretation.equivCoreMonoidalFunctor` (duals read as the target's chosen duals, morphisms extended by mates) | `PresentedRigid`, `equivModels` | `DualitySignature.Substitution`, `RigidObject.subst` |
| Rigid normal forms | `RigidObject.normalize : RigidObject α → WindingWord α` (letters `(a, n)`, n ∈ ℤ, no parity reduction), `normalizeIso`, nested pairings, mates (`Diagram/RigidObject/*`) | | | `normalize_subst` (word level only) |
| Pivotal, braided-pivotal, ribbon | **no syntax**. The §0.3 Drinfeld and twist-vs-pivotal functor comparisons exist in `Pivotal/Functor/*`. | | | |
| Small examples | `FreeSelfDualityCat`, `CircleCentralSelfDualityCat` (Temperley–Lieb style) | | | |

Conventions to respect: diagrams read **bottom to top**, `f ≫ g` is f below g. Boundary words are
`FreeMonoidalCategory` words, so parenthesization is retained and nullary ports (`𝟙_`) are
allowed. A coupon `A ⊗ B ⟶ C` keeps its two inputs; it is never one atom named `A ⊗ B`. Targets
are never assumed strict.

### New in this round

- PR #64129 (open), DC §0.3/§8.1 target functoriality:
  `FreeMonoidalCategory.projectObjMapIso F f X : F.obj (projectObj f X) ≅ projectObj (F.obj ∘ f) X`;
  `Interpretation.map F I`, `mapFunctor`, `mapId`, `mapComp`;
  `Interpretation.liftCompIso F I : lift I ⋙ F ≅ lift (I.map F)` (monoidal, identity on generators).
- Prepared locally (branch `interpretation-comap`, waits for #64129): `Substitution.toInterpretation`,
  `Interpretation.comap σ J`, `comapLiftIso σ J : σ.toFunctor ⋙ lift J ≅ lift (J.comap σ)`,
  `comapFunctor σ`.
- Not done: the forgetful comparisons (`FreeMonoidal → FreeBraided → …` commuting with `lift`, DC
  §8.1). They wait on PR #63875, which edits the same braided files.

## 2. How `Diagram.TauCeti` should use it

1. **Use T's semantics.** Do not define our own free monoidal category in `Diagram.TauCeti`.
   An internal-mode `diagram_signature` (PLAN §8.1 T0/T1, the `Walk` example in §8.2 C3) compiles
   to a `TensorSignature`, or a `DualitySignature` if any boundary uses duals. Each generator
   family's ordered ports compile to a `FreeMonoidalCategory` word, with empty port lists as
   `𝟙_`. Provide a checked translation from our `Diagram.Theory` layered syntax to
   `FreeMonoidal.Hom` (and `homMk`), and prove `denote = (lift I.obj I.coupon).map (homMk e)`
   by induction (`Hom.inductionOn`). This is C2's "compatibility on generators and evaluation".
2. **Conventional mode is an interpretation.** A conventional template binding (objects and
   arrows in scope in some `[MonoidalCategory C]`) is an `Interpretation S C`, and the editor's
   denotation is `lift`. An equation proved in the free category transfers to every conventional
   target via `lift.map`. Monoidal functors between models (`F.Monoidal`) move a diagram's
   meaning with `Interpretation.map` and `liftCompIso`. The editor's "apply functor F to the
   diagram" or "slide through F" step can then cite `liftCompIso_hom_app` and
   `projectObjMapIso` instead of hand-rolled tensorator bookkeeping. This matches the
   `LaxTensor`/`StrongTensor` templates (strong only: T's comparisons need `[F.Monoidal]`).
3. **Template expansion and box substitution are `Substitution`.** Expanding a macro box,
   inlining a sub-diagram or renaming generators is `Substitution S T`. Use `Hom.subst` on raw
   syntax and `toFunctor` on classes. Under semantics, use `comap` and `comapLiftIso` once they
   land. This gives "proving compatibility on substitution" without our own lemma.
4. **Relations and theories are presentations.** User rules and equations of a template
   (the T0 item 3 "equations") become `R : HomRel S.FreeMonoidal` (or `FreeBraided`,
   `FreeRigid`). The internal-mode model is `Presented S R`, and a conventional model satisfying
   the rules corresponds to `Presented.equivModels`. Descent of a substitution requires each
   defining equation to map to an equation (DC §0.2). The monoidal row lacks that lemma on
   main; see STATUS frontier.
5. **Rows map to templates.** `Monoidal(C)` maps to TensorSignature/FreeMonoidal. `BraidedMonoidal(C)`
   maps to FreeBraided; keep `(β_ X Y).inv` and `(β_ Y X).hom` distinct, as T does. Symmetry is
   an extra relation. `Rigid` maps to DualitySignature/FreeRigid with winding words
   (`RigidObject.normalize`) as the editor's boundary labels for iterated duals. Pivotal and
   ribbon templates have **no T free model yet**. Keep them conventional-only, binding
   `TauCeti.PivotalCategory` and the pivotal functor API, and declare internal mode unsupported.
6. **What T does not give the editor.** It has no decision procedure, normal form for morphisms
   or isotopy invariance (DC says it need not provide one; README lines 1305–1306). Equality in a
   free category is `HomEquiv`, proved by derivation. So the editor keeps proving goals in the
   actual target with `monoidal`/`bicategory` (PLAN §8.2 C2) and uses T only for semantics,
   transfer and substitution. Never treat "the drawings look isotopic" as a proof. When DC
   Layers 1–2 land, the planar comparison functor becomes the theorem behind drag-to-deform
   moves.
7. **Engineering.** Most T definitions carry `@[expose]` but proofs are opaque under the module
   system. Many equalities hold only after unfolding `lift`/`projectObj`, so T's own proofs use
   `change` or `exact` instead of `rw`/`simp`; expect the same in adapter lemmas. Reify into
   `projectObj` forms instead of matching on `FreeMonoidal` internals. Keep `Diagram.TauCeti`
   behind the integration import (PLAN §5.1) and on T's Mathlib pin.

## 3. Useful next T targets for us (all within DC)

- `comap` (prepared), then the forgetful-functor compatibility after #63875 merges (DC §8.1).
- Monoidal substitution descending to `Presented` and the presentation-level groupoid equivalence
  for monoidal and rigid rows (STATUS frontier; DC §0.2).
- The rigid-row analogues of `map` and `comap` (DualitySignature), needed for rigid templates.
