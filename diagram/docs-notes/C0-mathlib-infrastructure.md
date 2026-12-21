# C0: Mathlib infrastructure for conventional diagrams, and the spike

Pin: Mathlib `3b556f815b81` (package pin), Lean v4.38.0-rc2. The §8.4 benchmark pin is
`59eeb892af`, so line numbers below are for the package pin.

## 1. What Mathlib provides

### 1.1 `monoidal` / `bicategory` normalisation (`Mathlib/Tactic/CategoryTheory/{Coherence,Monoidal,Bicategory}/`)

These are generic over a context type `ρ`. The `BicategoryLike` datatypes live in
`Coherence/Datatypes.lean`, and the monoidal and bicategory instances in `Monoidal/*` and
`Bicategory/*`.

- **Reified syntax.** `Obj`, `Atom₁`, `Mor₁` (`id | comp | of`), `Atom`, `Mor₂`
  (`isoHom | isoInv | id | comp | whiskerLeft | whiskerRight | horizontalComp | coherenceComp | of`)
  and `Mor₂Iso`, with `StructuralAtom` (`associator | leftUnitor | rightUnitor | id |
  coherenceHom`). Every node carries its Lean `Expr` (`.e`). Atoms keep the actual
  sub-expression, but they have **no position or occurrence information**.
- **Normal form** (`Coherence/Normalize.lean`). A `NormalExpr` has the shape `α₀ ≫ η₀ ≫ α₁ ≫ … ≫ αₙ₊₁`.
  Each `ηᵢ : WhiskerLeft` is `f₁ ◁ … ◁ (ι₁ ⊗ … ⊗ ιₗ)`, and each `ιⱼ : WhiskerRight` is
  `κ ▷ g₁ ▷ … ▷ gₖ`. The `αᵢ` are *unnormalised* structural isomorphisms.
  `BicategoryLike.eval : Mor₂ → CoherenceM ρ Eval.Result` returns the normal form **and a proof
  `e = nf.e`**. The proof is assembled from about 40 `eval*` lemmas through the `MkEval*`
  typeclasses. This is a reusable, proof-producing reifier.
- **Tactics.** `monoidal_nf` rewrites both sides to normal form. `monoidal`/`bicategory` normalise
  both sides, close the non-structural components by `rfl` and close the structural components by
  `pureCoherence`. The old `coherence` tactic (`Coherence.lean`) is a compatibility fallback.
- **Recognisers** (`Monoidal/Datatypes.lean`). `Mor₂OfExpr` matches `whnfR` heads `comp`, `id`,
  `whiskerLeft`, `whiskerRight`, `tensorHom`, `monoidalComp`, `Iso.hom` and `Iso.inv`. Objects use
  `withDefault isDefEq e (?f ⊗ ?g)`. Anything else, including braidings, `tensorμ`, `μ`, `Δ`, and
  every `MonoidalLeftAction` operation, becomes an opaque `Atom` with typed endpoints.
- **`MonoidalComp.lean`.** `⊗≫` and `⊗𝟙` use the `MonoidalCoherence X Y` class. The spike uses this
  to glue layers whose boundaries differ only by parenthesisation.

### 1.2 String diagram widget (`Mathlib/Tactic/Widget/StringDiagram.lean`)

1. `mkKind` picks the bicategory or monoidal context.
2. It calls `BicategoryLike.eval`, uses only `.expr` and **discards the proof**.
3. `NormalExpr.nodes` and `strands` compute `(vPos, hPosSrc, hPosTar)` per node from wire counts.
4. Penrose substance (`Left`, `Above`, `MakeString`) is rendered through ProofWidgets
   (`#string_diagram`, the expression presenter, and the panel RPC returning HTML).

Limitations of the widget:

- The output is display only, with no stable ids for selection.
- Horizontal composites are placed in one row.
- Penrose layout is nondeterministic, and the RPC returns finished HTML only.

### 1.3 `slice_lhs`/`slice_rhs` (`Slice.lean`)

These are `conv` tactics. They reassociate `≫` with `Category.assoc` and then zoom to positional
factors `a..b`. They know nothing about whiskering, so the Mathlib proofs interleave them with
`whisker_exchange`, `tensorHom_def`, `comp_whiskerRight` and similar lemmas. The R7 source comment
asks for exactly the missing "slice through whiskerings".

### 1.4 What the target proofs need

- **R3 (`HopfObj.hom_antipode`).** After `ext; simp only [Conv.mul_hom, Conv.one_hom]` the two
  branches are `Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η` and `Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η`.
  The original proof spends 10 slices doing an interchange, a fold of `⊗ₘ`, and three rule
  applications.
- **R4 (`scalarRestriction.mul_smul`).** The goal is
  `μ ⊵ₗ M ≫ f ⊵ₗ M ≫ γ = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ) ≫ f ⊵ₗ M ≫ γ` in `D`, where `D` need
  not be monoidal. Mathlib's recognisers see this as a plain category, so every action operation
  is an atom and `monoidal` can only reassociate.

## 2. Reusable vs missing

| Need | Mathlib | Verdict |
|---|---|---|
| Proof-producing reification, monoidal/bicategory | `BicategoryLike.eval` + `Eval.Result.proof` | Reuse as is |
| Structural closer | `monoidal`, `bicategory` | Reuse as the closer for every factorisation |
| Layer and wire positions | `NormalExpr.nodes` (widget) | Reuse the idea. The spike reads layers from `NormalExpr` directly |
| Interchange (`f ⊗ₘ g` vs `f ▷ _ ≫ _ ◁ g`, layer swaps) | none: `monoidal` compares layers by `rfl` | Ours: split `⊗ₘ` + explicit exchange |
| Selection under whiskering | none (`slice` is positional on `≫`) | Ours |
| Braiding / `tensorμ` structure | atoms only; no naturality, hexagon or crossing ports | Ours: template rules over atoms |
| `MonoidalLeftAction` (`⊙ₗ ⊵ₗ ⊴ₗ αₗ λₗ`) | invisible | Ours (spike: typed DSL; target: `BicategoryLike` extension, §3) |
| Provenance (atom → source occurrence) | `Atom.e` only | Small Mathlib PR or our own wrapper (§3) |
| Rendering | Penrose via ProofWidgets | Baseline for comparison only |

## 3. Extend vs fork (decision: **EXTEND**, no fork)

Criterion 1: **provenance without forking.**

- Every `Atom` already stores its source `Expr`. What is missing is the occurrence path, which
  matters because two equal `f`s are indistinguishable.
- `whnfR` may also rewrite heads before recording. The spike shows that we do not need provenance
  from `eval` to produce proofs. We re-derive the layers, rebuild expressions, and prove
  `old = factored` by `monoidal`, so correctness never depends on the mapping.
- For display and selection, a thin wrapper can run our own traversal alongside `MkMor₂.ofExpr`
  and record `SubExpr.Pos` per atom in discovery order. This works because `eval` preserves the
  left-to-right atom order. So provenance is achievable without a fork. A cleaner and
  backward-compatible upstream hook is PR 1 below.

Criterion 2: **action fragment as an extension.**

- Everything in `BicategoryLike` is parametrised by `ρ` through open typeclasses: `Context`,
  `MonadMor₁`, `MonadMor₂Iso`, `MonadMor₂`, `MkMor₂`, `MkEval*`, `MonadCoherenceHom`,
  `MonadNormalizeNaturality` and `MkEqOfNaturality`.
- A left action of `C` on `D` is a two-object bicategory (the collage: `Hom(∗,∗)=C`,
  `Hom(•,∗)=D`). Under this reading `c ⊙ₗ d` is 1-composition, `c ⊴ₗ g` is left whiskering,
  `φ ⊵ₗ d` is right whiskering, `⊙ₗₘ` is horizontal composition, `αₗ` is the associator and `λₗ`
  is the left unitor.
- All of these map onto the *existing* constructors (`StructuralAtom.associator/leftUnitor`), and
  `Obj.e? : Option Expr` can tag the sort.
- So an `Action.Context` with its instances can live in our package. The cost is re-proving the
  roughly 40 `eval*` lemmas and the `PureCoherence` lemmas for actions, mirroring
  `Monoidal/Normalize.lean`, which is mechanical, plus a recogniser.
- One wrinkle: `MonadMor₁.comp₁M` is untyped, so sort errors (tensoring two `D` objects) must be
  rejected in our recogniser, not by the datatypes.

Criterion 3: **upstreamability.**

- An extension is a new directory, `Mathlib/Tactic/CategoryTheory/Action/`, that touches nothing
  existing. Mathlib already invites this: the widget header asks for proof generation, and the
  `Mod.lean` comment says "oh, for homotopy.io in a widget!".
- A fork of about 2.5k lines would drift on every bump. Datatypes already carry 2026 deprecation
  churn (`MonadCoherehnceHom`), and the generic `eval` is still evolving.

Minimal enabling Mathlib PRs. None of them is needed for the spike; each removes a workaround.

1. **Atom provenance.** Add `pos? : Option SubExpr.Pos := none` to `BicategoryLike.Atom`. Then
   thread `(pos : SubExpr.Pos)` through `Monoidal.Mor₂OfExpr` and `Bicategory.Mor₂OfExpr`:
   `partial def Mor₂OfExpr (e : Expr) (pos : SubExpr.Pos := .root) : MonoidalM Mor₂`.
2. **Generic state in `CoherenceM`.** `abbrev CoherenceM (ρ : Type) (σ : Type := Unit) :=
   ReaderT ρ <| StateT (State × σ) MetaM`. Alternatively add `extra : NameMap Dynamic` to
   `State`, so extensions can keep occurrence tables and caches.
3. **Morse normal form option.** `eval (nm : Name) (e : Mor₂) (cfg : EvalConfig := {})` with
   `EvalConfig.splitTensorHom : Bool`. This emits one atom per layer (`f ⊗ₘ g ↦ f ▷ _ ≫ _ ◁ g`)
   instead of `HorizontalComp`, and replaces our pre-pass.
4. **Diagnostic `main`.** `mainReport : … → MVarId → MetaM (Except (Nat × Expr × Expr) Unit)`,
   which returns the first non-structural layer mismatch instead of a bare `rfl` failure. This
   gives "explain the failed side condition" (§11.1 item 4).
5. **Context from objects.** `Monoidal.mkContextOfObj? (X : Expr) : MetaM (Option Context)`. Today
   we build `𝟙 X` just to get a context.
6. Later, upstream our `Action.Context` (the collage instance) as
   `Mathlib.Tactic.CategoryTheory.Action`, which would make `monoidal`-style coherence work for
   `MonoidalLeftAction`.

## 4. The spike

Files under `diagram/`:

- `Diagram/Tactic/MathlibCompat.lean` is the **only** file using Mathlib's meta API: context, wire
  lists, `eval` → layers, and `monoidal` as closer.
- `Diagram/Conventional/Lemmas.lean`: the `split_*` congruence lemmas and the `exchange_left`/`exchange_right`
  interchange lemmas.
- `Diagram/Conventional/Layered.lean`:
  - Layered diagrams (`LDiagram`: one atom per layer, with ordered left, src, tgt and right wires).
  - `denote`, which glues layers with `≫` or `⊗≫`.
  - `reifyWithProof : e ↦ (D, denote D, proof e = denote D)`.
  - `rewriteBlock` (a selected rewrite under whiskers) and `exchangeLayers`.
- `Diagram/Tactic/Conventional.lean`: `diagram_show`, `diagram_rw [←] rule at i j`,
  `diagram_exchange at i`, `diagram_close`.
- `Diagram/Conventional/PermBraid.lean` and `diagram_braid` (in `Diagram/Tactic/Braided.lean`):
  equality of permutation braids by braid moves (`docs-notes/C2-performance.md`, last section).
- `Diagram/Conventional/Action.lean` is the object-level typed DSL for actions:
  - `Layer` (atom | scalar `φ ⊵ₗ d` | under `c ⊴ₗ -`), `Path` and `Term`.
  - **`Term.denote_toPath`** (the reification theorem).
  - `Path.denote_congr_mid` (one-hole context), `Path.under_congr`, `Layer.exchange`,
    `scalar_merge` and `scalar_congr`.
- `Diagram/Tactic/Action.lean`: the reifier (`t.denote ≡ e` is checked, so the proof is `rfl`) plus
  `action_show`, `action_exchange`, `action_rw`, `action_collect`, `action_scalar_rw`,
  `action_scalar_exchange` and `action_close`.
- Tests:
  - `Tests/Conventional/HopfAntipode.lean`: R3 branches, the full `hom_antipode` and a whiskered
    variant.
  - `Tests/Conventional/ScalarRestriction.lean`: R4 `scalarRestriction` (`one_smul`, `mul_smul`)
    and `scalarRestriction_hom` in full generality, plus exchange under `c₀ ⊴ₗ -`.
  - `Tests/Conventional/TensoratorSlide.lean`: the smoke test.
  - Negative tests in the first two files: a dependent exchange, the wrong antipode port, and
    collecting a non-scalar.
  - The `#print axioms` checks give only `propext, Classical.choice, Quot.sound`.

How a rewrite step is proved, for a selection of layers `i..j` on one side `e`:

1. Compute the widest common whiskering `Lt ◁ - ▷ Rt` compatible with the rule's input wires.
2. Prove `e = P ⊗≫ (Lt ◁ l ▷ Rt) ⊗≫ S`, by splitting `⊗ₘ` and then `monoidal`.
3. Apply `congrArg (fun x => P ⊗≫ (Lt ◁ x ▷ Rt) ⊗≫ S) h`.
4. Canonicalise the result (by `monoidal` again).

An exchange is the same, with `whisker_exchange` as the rule. After each step the edited side is
canonical, so **layer k is the k-th `≫` factor of the displayed goal**.

Results:

- R3 needs 4 moves and a close per branch, with no slices and no `tensorHom_def`/`whisker_exchange`
  bookkeeping. The original has 10 slices in 25 lines.
- R4 `mul_smul` takes 7 moves with no slices, against 4 slices plus `simp only` in 8 lines.

The R4 moves follow the plan's script exactly:

1. exchange `f` past the inner action;
2. `assoc_flip`;
3. collect the scalars into `(A ◁ f ≫ f ▷ B ≫ μ) ⊵ₗ M`;
4. on the left, collect into `(μ ≫ f) ⊵ₗ M`, then apply `mul_hom` *under the action*;
5. a `C`-level exchange inside the scalar;
6. close.

## 5. Limitations found

- `monoidal` has no interchange. We split `⊗ₘ` as `f ▷ _ ≫ _ ◁ g`, with the left factor first. A
  rule whose left side has `⊗ₘ` matches only that orientation, so the user exchanges first. The
  matcher could try both orientations.
- Braidings and `tensorμ` are opaque 2→2 atoms. Wire identity through a crossing is not tracked.
  The `BraidedMonoidal` template has to add naturality, the hexagons and expansion of `tensorμ` as
  rules.
- Selection is still by numeric layer range, which is stable because of canonicalisation but is not
  yet a named pattern. If a rule has metavariables, the selection instantiates it by `isDefEq`
  against the stripped block.
- The `action_collect` closer is `simp` with the action lemmas. It is complete enough for R4 but
  not a coherence procedure. It requires the selection to start and end at an object `X ⊙ₗ d`, so
  you must include the associators.
- The action reifier builds terms with `mkAppM`/instance synthesis and then checks defeq against
  the goal. With competing `letI` actions it fails loudly rather than silently, but it should take
  instances from the matched expression.
- Each edit runs `monoidal` twice, so there are no performance concerns at R3/R4 size.
- A pending instance during construction (`scalarRestriction_hom`) needs a `show` to expose the
  underlying composite, as §8.1 asks.
- Every file warns that Mathlib uses the module system. I0 should decide whether `diagram/`
  adopts `module`.

## 6. Recommendations for PLAN §8

1. **C1/C2.** Make the conventional data model the generic-position layered diagram: one atom per
   layer, with ordered wires and boundary objects. Treat `⊗ₘ`, `⊗≫`, `tensorμ` and `Conv.mk` as
   presentation wrappers with proved fold/unfold. Do not mirror Mathlib's horizontal `NormalExpr`.
2. **C2 proof strategy.** For monoidal and bicategory targets, drop the per-operation deep embedding
   and context theorems. Use *factor by coherence → `congrArg` on an explicit λ-context →
   canonicalise by coherence*, with Mathlib's `monoidal`/`bicategory` as the only closer. That is
   all of §8.4 "selection under whiskering" in about 300 lines. Keep typed object-level syntax
   (with `denote_toPath`-style theorems) only where Mathlib is blind: actions now, and later the
   internal mode.
3. **Canonical-display invariant.** Make "after every step the side is canonical, so layer k is the
   k-th factor" part of the occurrence convention (I0). Then add named-pattern selectors that
   resolve to layer ranges, with explicit tie-breaking.
4. **Actions (T1 ModuleObject).** Implement them as a `BicategoryLike` extension, the collage
   bicategory (§3). The spike's typed `Path` DSL is the fallback and the test oracle. Represent the
   *scalar region* (`Φ ⊵ₗ d` with `Φ` a `C`-diagram) as a nested sub-diagram that is edited with
   the monoidal tools. That is what made R4 short.
5. **Mathlib PRs.** Schedule PRs 1–5 of §3 as an upstream track owned by C0/C1. None of them blocks
   M1.
6. **Pins.** Reconcile the §8.4 pin (`59eeb892`) with the package pin (`3b556f81`). The spike's
   statements match the package pin.
