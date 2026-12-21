# T0: the template compiler and the extension contract

Pin: Mathlib `3b556f815b81`, Lean v4.38.0-rc2. PLAN §8.1 (T0), §10.1.

A *template* declares a higher-categorical structure once. The tactics, the palette and the
editor then all read the same record:

- the typed parameter telescope;
- the generators (boxes with ordered, typed ports);
- the laws (equations used as rewrite rules, each backed by a theorem);
- the binding to the conventional Lean formulation;
- the parents.

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Theory/Template/Basic.lean` | The records: `Template`, `Param`/`ParamKind`, `Generator`, `Port`/`PortSort`, `Law`, `Direction`, `Policy`, `Glyph` (versioned view hints), `Provenance`, `schemaVersion`. Pure data; every stored `Expr` is closed (a λ over the telescope). |
| `Diagram/Theory/Template/Free.lean` | Internal mode. `Signature`, the free typed terms `Free.Hom S src tgt`, relations `Free.Rel` (parallel by typing), models `Signature.Model C`, `interp` with `interp_id/comp/tensor` (by `rfl`) and the substitution lemmas, and satisfaction `Model.Holds`. |
| `Diagram/Tactic/Template/Registry.lean` | **The** registry: `templateExt`, a scoped environment extension. It has two kinds of entries, whole templates and laws added later. Lookups: `findTemplate?`, `allTemplates` (in registration order, which is topological), `templateForClass?`, `generatorHeads`, `resolveTemplate?`. |
| `Diagram/Tactic/Template/Compile.lean` | The compiler. Telescope checking and parameter classification, port computation, `mkGenerator`, `mkLaw` (restates the law over the telescope as a kernel-checked theorem), telescope instantiation (`instantiateAtSubject`, `instantiateExplicit`, `instantiateConstAtSubject`), and inheritance (`Builder.inherit`, `classParents`). |
| `Diagram/Tactic/Template/Command.lean` | The `diagram_template` command (`from Class`, or an explicit telescope with items), the `@[diagram_law T]` attribute, and `#diagram_template` / `#diagram_templates`. |
| `Diagram/Tactic/Template/Internal.lean` | `diagram_template T internal where object … generator … relation …`. |
| `Diagram/Tactic/Template/Palette.lean` | The palette query API (`lawsAt`, `generatorsAt`, `paletteAt`, the JSON records `Palette` and `PaletteEntry`) and the `diagram_palette` tactic. |
| `Diagram/Tactic/Template/Mathlib.lean` | The templates bound to Mathlib: `BraidedMonoidal`, `MonoidObject`, `ComonoidObject`, `Bimonoid`, `HopfMonoid`, `MonHom`, `ComonHom`, `BimonHom`, `ModuleObject`, `ModHom`, `LaxMonoidalFunctor`. These are the first part of T1, all in namespace `Diagram.Templates`. |
| `Tests/Template/*.lean` | `Telescope`, `Inherited`, `Module`, `Internal`, `Reject`, `DiagramRw`, `Extension`. |

There is one small additive change to shared code. `Conventional/Layered.lean` gains
`synthRemainingInstances`, which `rewriteSplit` and `Tactic/Action.lean`'s `rwA` call after
matching:

- It synthesises the instances that matching did not determine, for example the `[BimonObj N]` of
  `Δ[N]` on the side that was not matched.
- The rule is then refused if its proof still has metavariables. Before this change, a hypothesis
  such as `[IsCommMonObj A]`, which occurs in neither side, slipped through as an unassigned
  metavariable.

Matching template laws with no explicit arguments relies on main's `instantiateRuleByAtoms`, which
also handles `⊗ₘ`.

## 2. Declaring templates

```lean
-- extracted from a class: telescope = class parameters + subject `[K …]`
diagram_template MonoidObject from CategoryTheory.MonObj where
  law mul_assoc_flip := MonObj.mul_assoc_flip X          -- an extra lemma, elaborated in the telescope
diagram_template Bimonoid from CategoryTheory.BimonObj   -- parents found from `extends`
diagram_template CommMonoidObject from CategoryTheory.IsCommMonObj where
  extends MonoidObject X                                 -- explicit parent ([MonObj X] is a parameter)

-- explicit telescope; the subject is the last instance binder
diagram_template LaxTensor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] where
  generator unit := Functor.LaxMonoidal.ε F
  generator mu := Functor.LaxMonoidal.μ F                -- a family: ∀ X Y, …
  law slide := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F _
  law unit_cancel (simp) (forward) := …                  -- simp policy: must decrease layers
  glyph mu "merge_with_functor_boundary"

-- downstream: add a lemma to an existing template; it propagates to all descendants
attribute [diagram_law MonoidObject] my_lemma

-- internal (free) mode
diagram_template IMonoid internal where
  object a
  generator mu : a a → a
  generator eta : → a
  relation assoc : (mu ⊗ᶠ wires [a]) ≫ᶠ mu = (wires [a] ⊗ᶠ mu) ≫ᶠ mu
```

Every law of template `T` is declared as a theorem `T.law`. It is stated over `T`'s telescope,
and the kernel checks it against the original proof. Use it by name:
`diagram_rw lhs [HopfMonoid.antipode_left] at 2 4`. No arguments are needed, because the
objects, instances and morphisms are found by matching the selected layers.

## 3. What the compiler checks

1. **Telescope.**
   - Each binder type is `Meta.check`ed and must be a type, in the preceding telescope.
   - Unresolved metavariables are refused.
   - Each parameter is classified as `category`, `object`, `morphism`, `cell`, `inst`, `proof`,
     `type` or `other`. A functor `F : C ⥤ D` is an object of the functor category.
   - Universe parameters are recorded.
   - Records are closed λs, so binder names cannot be captured.
2. **Generators.**
   - Sources: the morphism and isomorphism fields of the class, the morphism parameters (for
     example the box `f` of `IsMonHom f`), and declared items.
   - A generator may be a family (`∀ X Y, F X ⊗ F Y ⟶ F (X ⊗ Y)`). Its arity is recorded, and
     its ports are computed with the family binders as variables.
   - Each port has a sort:
     - `strand`: a monoidal tensor factor, from Mathlib's recogniser;
     - `acting` or `base`: the two parts of `c ⊙ₗ d` (`γ : M ⊙ₗ X ⟶ X` has ports
       `[M:acting, X:base] → [X:base]`);
     - `plain`;
     - `internal`.
   - An isomorphism family (`β_`) is `invertible`. Its default glyph is a crossing.
3. **Laws.**
   - A law must be an equation of morphisms. Its type is `∀ rule-vars, l = r` with `l r : X ⟶ Y`,
     so it is parallel by construction.
   - Index keys (the generator heads of each side) and the layer counts of each side are computed
     in the generic telescope.
   - A `simp` policy requires the declared direction to strictly decrease the number of layers,
     which is a terminating orientation.
   - Bidirectional laws (the default) are interactive only.
4. **Inheritance.**
   - The compiler instantiates the parent telescope *at the projection of the subject*, for
     example `BimonObj.toMonObj self`.
   - It synthesises the remaining instances and refuses undetermined parameters (no inferred
     universal choice).
   - It restates every parent law and generator in the child.
   - Diamonds are deduplicated by original source, and the child's own names win.
   - An inherited law therefore checks, by unification, that the instance in the goal *is* the
     child's: a second `MonObj` on a bimonoid's carrier is not matched by `Bimonoid.mul_assoc`
     (`Tests/Template/Inherited.lean`).
5. **Rejection is atomic.** A refused template leaves no registry entry and no declarations. An
   internal relation whose sides are not parallel is a Lean type error, after which the whole
   template is rolled back.
6. **DAG.** A parent must exist before it is used, so cycles cannot be written. Registration
   order is a topological order, and `@[diagram_law]` propagation follows it.

## 4. The palette API (for U0)

```lean
Diagram.Tactic.Template.paletteAt (goal : MVarId) (rhs : Bool) (i j : Nat) : MetaM Palette
structure Palette where version side first last layers entries   -- ToJson/FromJson
structure PaletteEntry where kind template name decl direction shape srcPorts tgtPorts
  display script result aliases                                   -- ToJson/FromJson
```

- **Laws** (`lawsAt`).
  - Every registered law, in each allowed direction, is prefiltered: its index keys must occur in
    the selection, and its layer count must equal the selection size.
  - It is then **checked** by running the actual proof-producing `rewriteBlock` in a discarded
    state.
  - Each entry carries the instantiated rule, the resulting side and the replayable tactic line,
    for example `diagram_rw lhs [← ComonHom.hom_comul] at 1 3`.
  - Inherited copies are tried once and reported as `aliases`.
- **Generators** (`generatorsAt`).
  - Each generator is instantiated in the local context at the cut below layer `j`.
  - Its input ports are unified with a window of the boundary wires, or, for a nullary generator,
    its first output with a boundary object.
  - Instances are synthesised (`η[B]` is offered because `[HopfObj B]` gives `MonObj B`).
  - Parameter boxes are not offered.
- `diagram_palette lhs at i j` logs the palette. U0 should call `paletteAt` from its RPC handler
  and serialise it with `toJson`. There is no second registry.
- `paletteRuleTexts goal rhs i j : MetaM (Array (String × Bool))` gives the checked laws as
  `(rule text, symm)` pairs. This matches U0's existing `EditAction`/`diagram? [rules]`
  vocabulary in `Diagram/Widget/Edit.lean`, so the editor can offer template laws without the user
  listing them in the marker.

## 5. The extension contract

A downstream module registers a new conventional structure without touching the core syntax, the
tactics or the existing templates (`Tests/Template/Extension.lean` uses two such plugins together).
It provides:

1. **A telescope.** Either `from K` for a class `K`, or explicit binders ending in the subject
   instance.
2. **Generators.** Morphism or isomorphism fields are found automatically. Others are added with
   `generator n := term`, where the term may be a family `fun X Y => …`. The head constant of the
   term is the recogniser: any goal atom with that head is an occurrence.
3. **Laws.** Equational fields are found automatically. Others are added with `law n := proof` or
   `attribute [diagram_law T] lemma`. Each law is a theorem, so there are never generated axioms.
4. **Parents.** These come automatically from structure parents, or from `extends P args`.
5. **Display hints** (optional): `glyph n "shape"`.
6. **A name that does not clash with a Mathlib namespace.** Users `open` the template namespace and
   write `T.law`, so `T` must not shadow an existing namespace. This is why the templates here are
   `BraidedMonoidal`, `MonHom` and `LaxMonoidalFunctor` rather than `Braided`, `MonoidHom` and
   `LaxMonoidal`. Without them, rendering is generic by arity
   (`merge`, `split`, `unit`, `counit`, `crossing`, `box`).

The plugin then gets the following from the same machinery:

- rewriting by name (`diagram_rw`, and `action_rw` for laws in an acted-on category);
- the palette;
- `#diagram_template` printing;
- inheritance by its own descendants.

**Pivotal categories, ribbon categories and later higher categories** plug in the same way:

1. Declare the structure as a template with its cups, caps, pivotal comparison and twist as
   generators, and the snake, rotation and ribbon laws as theorems.
2. Write an adapter only if the structure introduces a *new composition shape*. The current
   shapes are `≫`, `◁`, `▷`, `⊗ₘ`, `⊗≫` and the action operations `⊵ₗ`, `⊴ₗ`, `⊙ₗ`.

For a 3-category, the adapter is:

- a new reifier (the analogue of `Diagram.Conventional.reify` / `Action.reifyA`), with its
  proof-producing `denote` theorem and a one-hole congruence;
- a `PortSort` for the new regions;
- a port function (the analogue of `portsOf`).

Templates and laws need nothing new: `Law` already records sides, keys and directions
independently of dimension, and `Generator.dim` is stored.

**Schema evolution.** `schemaVersion` versions the records, and each template has its own
`version`. Bump `schemaVersion` on incompatible record changes, and `version` when a template's
generators or laws change incompatibly (for example when saved scripts would replay differently).

## 6. Known limitations and next steps

- **Palette scope.** Law checking and generator insertion cover monoidal sides. For sides in a
  merely acted-on category `D`, templates are registered and usable by name with the action
  tactics, but `lawsAt` does not yet verify through the action reifier. That is the next step,
  together with C1's `BicategoryLike` action context.
- **Rules not yet supplied.**
  - Rules whose two sides have zero layers in the selected direction are skipped by the palette:
    inserting a unit is a separate gesture.
  - Generator entries carry the instantiated term. Building an insertion step from one (via
    main's `insertAt` / `diagram_insert`, which take a rule with an empty side) is left to U0/C2.
    (U4: `insertionsAt` now derives insertion rules from laws with an empty side and from
    invertible generator families; see `U1-editor.md` §8.)
- **Not implemented from PLAN §8.1.**
  - Overlap priority: `Template.priority` is stored, but the palette lists every checked match,
    and the user picks by name.
  - The cache by template version and environment snapshot.
  - `scoped`/`local` `diagram_template`: the extension supports scoped entries, and
    `@[diagram_law]` honours the attribute kind.
  - Migrations.
- **Class fields that are not interpreted** (for example non-equational `Prop` fields, or data
  that is not a morphism) are listed in `Template.unsupported` rather than dropped silently.
- **Internal mode** has generators and relations of a monoidal signature (dimension 2). Higher
  generators (cells between free terms) and descent to a quotient are future work. Interpretation
  satisfies relations only by user-supplied theorems (`Tests/Template/Internal.lean` proves both
  monoid relations in any `MonObj`).
