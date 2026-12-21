# M4: tensor signatures (T0 internal mode ↔ Tau Ceti) and the monoidal-functor families

Pins: Tau Ceti `234714a1a48`, Mathlib `3b556f815b81`. Sources:

- PLAN §8.2 C2: "map the same syntax to tensor signatures and their interpretations, proving
  compatibility on generators, substitution and evaluation".
- PLAN §8.1, the `LaxTensor` / `StrongTensor` sketch: "expand the four named families and all
  quantified law schemas … record the relation and prove descent … no generated axiom".

This closes the TC-adapters.md §2 limitation "bridge from `Diagram.Theory.Template.Free` to
`TensorSignature` … not done".

## `DiagramTauCeti/TensorBridge.lean` (module)

| Declaration | Meaning |
|---|---|
| `wordF`, `tensorSig S` | A T0 `Signature` as a `TensorSignature`: the same objects and generators, with ports as formal words of the same shape as `Free.word`. |
| `appendF`, `appendF'`, `toHom`, `toFree` | Free T0 terms as formal morphisms of the free monoidal category. Juxtaposition becomes `⊗` conjugated by the structural comparison, which is the syntax of `Model.appendIso`. |
| `toFree_gen`, `toFree_id`, `toFree_comp` | Compatibility on generators and structure. Each holds by `rfl`. |
| `wordIso`, `toInterp`, `liftModel` | A model as a Tau Ceti interpretation. `wordIso` is the identity in every case, but only propositionally for a variable list, so it is kept as an isomorphism, never `eqToHom`. |
| `liftModel_appendF`, `liftModel_appendF'` | The structural comparison is interpreted as `appendIso`. |
| **`liftModel_toFree`** | **Evaluation:** `(lift I).map (toFree e) = wordIso.hom ≫ M.interp e ≫ wordIso.inv`, by induction on `e`. |
| `RelOf rels`, `Pres rels`, `pres_rel` | T0 relations recorded as an inductive `HomRel`, and the presented category. |
| **`descend`**, `descend_toFree`, `descend_gen` | **Descent:** a model satisfying the relations is a strong monoidal functor out of `Pres rels` that computes `interp`. |
| **`interp_eq_of_pres`** | **Soundness:** an equation of free terms proved in `Pres rels` holds in every satisfying model. |

"Substitution" here means compatibility with `≫` and juxtaposition (`toFree_comp`, and the
`toHom` clause for `tensor`), together with replacing equal subterms in `Pres rels`
(`Examples/TensorBridge.lean`, `assoc_unit`). A map between two T0 signatures, sending generators
to terms, and its comparison with Tau Ceti's `Substitution.toFunctor` are not done.

## `DiagramTauCeti/FunctorPresentation.lean` (module)

`d : Names` fixes the objects and arrows that a goal demands. There is no traversal of a large
category.

- **Signature.** `funSig d` has generating objects `F X` for formal source words `X`.
- **Coupons.** The families `ε`, `μ X Y` and `F.map e`. The arrows `e` are formal: atoms, `⊗`,
  and `α`/`λ`/`ρ`. When `d.strong = true` there are also `η` and `δ X Y`.
- **Relations.** `LaxRel` holds the schemas `slide`, `left_unit`, `right_unit` and `assoc` at
  every argument, with the actual parallel terms of Mathlib's fields. `StrongRel` adds the four
  inverse pairs.
- **Presented-category API.** `obP`, `εP`, `μP`, `mapP`, `ηP`, `δP` have their ports spelled
  out, so `diagram_rw` can use them. The laws `slideP`, `left_unitP`, `right_unitP`, `assocP`,
  `μ_δP`, `δ_μP`, `ε_ηP` and `η_εP` are theorems from `Presented.sound`.
- **Descent.** `laxDescend F objs arrs hs` covers `[F.LaxMonoidal]`, and `strongDescend` covers
  `[F.Monoidal]`. Each coupon is sent to the corresponding Mathlib field (the simp lemmas
  `laxDescend_μc`, …).
- **No inverse handle when merely lax.** A lax presentation has no `η`/`δ`, because their
  constructors need `d.strong = true`.

## Examples (replayed)

- `Examples/FunctorPresentation.lean`:
  - `doubleSlide`, the C3 smoke test twice, is proved by two pattern-directed
    `diagram_rw [slideP]` steps in the presented category.
  - `doubleSlide_eval` gives the same equation for every lax `F : C ⥤ D`. The proof rewrites
    only by the descent computation rules. Plain `simp` would close this goal directly through
    `μ_natural`, so it is deliberately not used.
  - `slideCancel` and `slideCancel_eval` apply a reversed slide and `μ ≫ δ = 𝟙`, which gives the
    equation for every strong `F`.
- `Examples/TensorBridge.lean`: the walking monoid as a T0 internal template, its model at any
  `[MonObj A]`, descent, and a consequence of both relations proved in `Pres rels` and then
  evaluated in every monoid object. This file is not a module, because the defs that
  `diagram_template … internal` generates do not compile in a module. It is listed in
  `scripts/module-system-pending.txt` with the tag `[M4]`.

## Limitations

- The functor families are not registered as a template, because presentation templates need
  coupons without arguments (TC-adapters §2). They are used by name with `diagram_rw`, which
  needs no registration.
- Only one functor per presentation. Two functors in one goal need two families in one
  signature.
