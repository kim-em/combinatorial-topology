# Reference results (W0)

This file is the W0 deliverable of [PLAN.md](PLAN.md) §5.2. It lists, one row per result, every
reference statement that the plan identifies in Wei's Lean development (W) and the Dorn–Douglas
book (DD) results that the plan relies on. Each row records where the statement lives, its exact
hypotheses, the native formulation we intend to prove, how the conventions differ, what it needs,
which packet owns it and the evidence we currently have.

It is a specification index, not a port. Nothing here is imported, vendored or kept compatible.
W's names appear only as citations. Borrowed ideas are logged in [Provenance.md](Provenance.md).

## 0. Sources, revisions and how to read a row

| Key | Source and revision |
|---|---|
| — | Paths under `notes/`, `papers/` and `repos/` are relative to the workspace that holds this repository, as in PLAN §2.1. |
| W | `repos/wei-yuhang_truss-transfer-thesis` at `106bcab5c7eb` (Yuhang Wei, Apache-2.0, Lean `v4.35.0-rc3`). `W:` paths are relative to `Truss/`. **TT** = `Truss/TransferThesis/`, **TN** = `Truss/Transfer/Normalisation/`, **TG** = `Truss/Transfer/Geometry/`. A `:n` suffix is the line of the declaration at that revision. |
| DD | Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, `papers/2112.14700/pq.tex`. Numbers are arXiv numbers computed from the source (note 01 (`notes/01-fct-book-part1.md`) header, reliable to about ±1 in Chs. 1–3; Chs. 4–5 and App. B checked against the PDF in note 02 (`notes/02-fct-book-part2.md`)). The `\label` key and `L`*line* are exact. W cites a different (three-level, e.g. "Lemma 2.1.63") numbering; we match W's citations by content. |
| HRV | Heidemann–Reutter–Vicary, arXiv:2205.08952, `arxiv.tex:`*line* (note 07 (`notes/07-zigzag-papers.md`)). |
| RV | Reutter–Vicary, arXiv:1902.03831. |
| N | This repository, `fct/FCT/Truss/*.lean` on branch `w0-reference`. |

Thesis numbers such as "Prop 3.28" are Wei's transfer-thesis numbers as listed in W's
`THESIS-COVERAGE.md` and note 10 (`notes/10-lean-transfer-thesis.md`). The thesis text is not
public, so its statements are reconstructed from the Lean statements.

**Evidence codes.**

- `W✓`: a matching declaration exists in W, is free of `sorry`/`axiom`/`native_decide` by
  grep (notes 09 §2, 10 §5.4), and is covered by W's CI axiom audit according to W's README. We
  have **not** rebuilt W, so no confidence is transferred to native work (PLAN §5.2 W1).
- `W~`: W has a statement of different scope or strength (stated in the row). `W–`: absent from W.
- `DD✓`: proved in the book. `DD∘`: proof sketched, omitted or "left to the reader". `DD?`:
  claimed without proof. `DD–`: not in the book.
- `N✓ decl`: proved natively here (standard axioms only; audit in §4). `N◦ decl`: the native
  interface is defined but the theorem is not yet proved. `N–`: not started.

**Relation codes** (PLAN §5.2 W0: keep an independent proof of an analogous statement apart from a
checked equivalence of definitions).

- `[≡]`: the native statement is meant to say the same thing as the reference. Claiming the
  equivalence needs a checked comparison of the two definitions, which is a `Diagram.Comparison`
  or B-packet obligation. Until then the native result is only an independent proof.
- `[≈]`: analogous. The native and reference objects or hypotheses differ in a way recorded in the
  row. No equivalence is claimed.
- `[⊂]` / `[⊃]`: the native statement is weaker / stronger than the reference.
- `[W-only]`: a W result with no DD counterpart.

## 1. Convention comparison

| Topic | DD | W Appendix-A library (`OneTruss`, `Bordism`, `Bundle`, `NTruss`, `Zigzag`) | W Chapter-2 library (TG, TN) | HRV | Native (N) |
|---|---|---|---|---|---|
| Dimension | `dim : (T,⊴) → [1]ᵒᵖ`, strictness implicit (Def 2.9) | `inductive Dim1 \| zero \| one` with `one ≤ zero`; `dim_strict_mono` explicit | `eps : Fin 2`, parity, 0 singular | — | `Fin 2`, 0 singular, 1 regular; strictness explicit as `dim_of_lt` |
| Face order | `a ◁ b`: `b` is a face of `a`; regular below singular | `PartialOrder` of the carrier (class `Fence`, `OneTruss`) | `FaceLE` on `Fin (len+1)` | — | `PartialOrder` instance of the carrier; arrow from generic to special |
| Frame order | total order, part of the data | `LinearOrder (FrameOrder T)` on a type synonym | the order of `Fin (len+1)` | heights `r₀ < s₀ < r₁ < ⋯` | bundled `frame : LinearOrder T` field, never an instance; synonym `X.Fr` only inside proofs |
| Coordinate model | 𝕋̊_k, 𝕋̄_k, half-open (Term 2.22) | `StdOneTruss (size, startDim)`; root `Zigzag d0 n := Fin (n+1)` | `OneTruss ⟨len, eps⟩`, carrier `Fin (len+1)` | length-`n` zigzag, `Fin n` singular heights | `Coord n d` (`n ≥ 1` elements, first of dimension `d`), structure wrapper on `Fin n`; `Open k = Coord (2k+1) 1` |
| Carrier universe | sets | `Type` (universe 0) | `Type` | — | `Type u` for intrinsic trusses; coordinate model in `Type` |
| Bordism variance | Boolean profunctor `(T,⊴)ᵒᵖ × (S,⊴) → Bool` | `IsFunctorial`: contravariant in source | same | zigzag map `X → Y` | `mono : a' ⊴ a → b ⊴ b' → R a b → R a' b'`; collage `inl a ≤ inr b ↔ R a b` |
| Bundle form | total poset `p : T → B` (Def 2.54) | primary: functor-shaped structure `OneTrussBundle`; total form `TotalOneTrussBundle` proved equivalent | `OpenBundle B`: functor form, open fibres only | — | total poset form `Bundle B E`, fibres as subtypes; functor form to be proved equivalent (W2.1) |
| Towers | `Tₙ → ⋯ → T₀` (Def 2.125, 2.180) | `nTowerPkg`: one recursion producing towers and totals | `towerStep`/`Tower P n`, same trick | `Zⁿ(C)` | `Tower n B` by upper truncation (DD Def 2.190): a bundle `E → B` then a tower over `E`; no package recursion |
| Labels | functor `T ⥤ 𝒞`; labelled bordism on `Tot R` | `C : Type u`, `[Category.{v} C]`; strict functor equalities | `C : Type v`, `[Category.{v} C]` (objects and morphisms in one universe); strict | `C` arbitrary category | `C : Type u₁`, `[Category.{v₁} C]`; strict equalities `inlFunctor ⋙ label = L` |
| Iterated labels | `TBord^n_{/𝒞}` | `tbordN n : Cat.{max 1 w, max 1 w}` (universe bump from `Type` carriers) | `iterLab C r` in `Type v` | `Zⁿ(C)` | planned `LBord C : Type (max u₁ v₁)` with `Category.{max u₁ v₁}` on coordinate objects; stable under iteration (W1 decision 3) |
| Coarsening direction | coarsening `T → S` is a regular surjection (Term 2.214) | legacy: coarsening as bordism `S ⇸ T` with injective singular map | `IsCoarsening`: poset coarsening + `dimsig` non-decreasing; normal form **terminal among outgoing** coarsenings | normalisation = **least incoming degeneracy** `N → T` | outgoing coarsenings; terminal `q : T ⟶ N` with `r ≫ h = q` (PLAN §4C 3.2) |
| Normality | "every label-preserving coarsening is an identity" (Def 5.3), poset labels | legacy `IsNormalForm`: no identity-labelled singular | `IsNormal A := IsNormalising (𝟙 A)` | collapse levels whose legs are **isomorphisms** | strict identity legs; iso-normality is a separate predicate (B4) |

## 2. Reference results

### 2.1 Intervals (1-trusses)

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| IV1 | **Definition of 1-truss.** DD Def 2.9 `defn:1-trusses` L2589. W `OneTruss/CandidateDef.lean:102` `CandidateOneTruss` (literal transcription), `OneTruss/Defs.lean:63` `OneTruss` (via `Fence`). TG `OneTruss.lean:56` (coordinates). | Finite nonempty set; partial order `⊴`; poset map `dim : (T,⊴) → [1]ᵒᵖ`; total order `≼` in which `a` succeeds `b` or `b` succeeds `a` iff `a ◁ b` or `b ◁ a` (the printed "b ▷ a" is a typo). Strictness of `dim` is not printed. | `OneTrussStr T` (Interval.lean): fields `frame`, `dim`, `finite`, `nonempty`, `dim_of_lt : a < b → dim a = 1 ∧ dim b = 0`, `lt_or_gt_iff : (a < b ∨ b < a) ↔ (a ⋖ b ∨ b ⋖ a)` in the frame order. Repairs the strictness gap exactly as W does. | Mathlib `CovBy`, `LinearOrder` | W2.1 | `N✓ OneTrussStr` (definition), `W✓`. `[≡]` with `CandidateOneTruss` (same clauses); no checked comparison. |
| IV2 | **The coordinate model satisfies the axioms.** DD Term 2.22 `rmk:trusses-by-boundary-type` L2661 (trivial open/closed macros swapped in the source, note 01 §4.1). W `OneTruss/StdOneTrussInstance.lean` (`Zigzag d0 n`), TG `OneTruss.lean`. | `n ≥ 1`, initial dimension `d`; dimensions alternate. | `Coord n d`, `[NeZero n]`, `Coord.str n d : OneTrussStr (Coord n d)`; `Coord.lt_iff`; open/closed `Coord.Open k`, `Coord.Closed k`, `Open.reg`, `Open.sing`, `Open.reg_lt_sing`. | IV1 | W2.1 | `N✓ Coord.str`, `W✓`. `[≡]`. |
| IV3 | **The face order is recovered from frame order and dimension, and conversely.** DD: implicit in Def 2.9. W `OneTruss/TrussIso.lean` (`face_eq_proof`), `CandidateDef.lean` round trips (`candidate_toOneTruss_*`). | Finite 1-truss. | `OneTrussStr.lt_iff : a < b ↔ FAdj a b ∧ dim a = 1`, `le_iff`; converse `OneTrussStr.ofFrame` on the synonym `OfFrame T dim` from any finite nonempty linear order with alternating `dim`. | IV1 | W2.1 | `N✓ lt_iff, le_iff, ofFrame`, `W✓`. `[≡]` for the statement; proof independent. |
| IV4 | **Classification of 1-trusses** (matched in §3.1). DD Rmk 2.20 (balanced isos unique), Term 2.22. W `OneTruss/TrussIso.lean:375` `truss_classification`; `CandidateDef.lean:242` `candidate_classification`; TT `IntrinsicInterval.lean:89` `existsUnique_coordinates`. | W: `[Finite T] [OneTruss T]`, conclusion `∃! S : StdOneTruss, Nonempty (TrussIso T S)` (uniqueness of the *model*; uniqueness of the iso is separate). | `OneTrussStr.classify : X.Iso (Coord.str X.card X.initDim)`; `Iso.ext'` (isos unique); `Coord.eq_of_iso`; `nonempty_iso_coord_iff : Nonempty (X.Iso (Coord.str n d)) ↔ n = X.card ∧ d = X.initDim`. `Iso` preserves and reflects face and frame orders and dimension. | IV1–IV3, Mathlib `Fintype.orderIsoFinOfCardEq`, `OrderIso.subsingleton_of_wellFoundedLT` | W2.1 | `N✓ classify, Iso.ext', Coord.eq_of_iso, nonempty_iso_coord_iff` (IntervalClassification.lean), `W✓`. `[⊃]`: native also states uniqueness of the isomorphism; independent proof. |
| IV5 | **Singular/regular subsets, alternation, counts and endpoint types.** DD Term 2.12, Rmk 2.13, Def 2.21, Term 2.22. W `OneTruss/Lemmas.lean`, `card_eq_one_of_forall_regular`. | 1-truss. | Alternation: `OneTrussStr.dim_ne_of_fAdj`, `dim_pos_symm`. Antichain/chain statements, `end₋`, `end₊`, endpoint types and counts are W2.1 targets. | IV4 | W2.1 | `N✓ dim_ne_of_fAdj, dim_pos_symm`; rest `N–`. `W✓`. `[≡]`. |
| IV6 | **Maps: singular, regular, balanced.** DD Def 2.15 `defn:1-truss-map` L2623, Def 2.16, Obs 2.25 (regular maps of open and singular maps of closed trusses are balanced), Rmk 2.20. W TG `TrussMap` (coordinates), `TrussIso`. | Diposet maps; no dimension condition in Def 2.15. | `OneTrussStr.Hom X Y` (face- and frame-monotone), `Hom.IsSingular`, `IsRegular`, `IsBalanced`; checks `collapseOpen` (regular, not singular), `collapseClosed` (singular, not regular). Obs 2.25 is a W2.1 target. | IV1 | W2.1 | `N◦ Hom`; checks `N✓`. `W✓` (TG). `[≡]`. |
| IV7 | **Duality.** DD Constr 2.26 `constr:1-truss-duals` L2700, Obs 2.28–2.29. W `OneTruss/Dual.lean` (`TrussDual`, and `TrussFlip` for DD Rmk 2.58's ℤ₂ action). | `(T, ⊴ᵒᵖ, dimᵒᵖ, ≼)`. | `OneTrussStr.dual : OneTrussStr Tᵒᵈ`, `dim := 1 - dim`, same frame. Involution and the exchange of open/closed and singular/regular maps are W2.1 targets. | IV1 | W2.1 | `N✓ dual` (structure); `W✓`. `[≡]`. |
| IV8 | **Fences and circular 1-trusses.** DD Def 2.1, 2.6, Conv 2.8. W `OneTruss/Fence.lean:38` `Fence` (linear only). | — | Out of scope (roadmap draft "Not treated here"). | — | — | `W~` (linear fences only). Not planned. |

### 2.2 Bordisms

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| BD1 | **Definition of bordism.** DD Def 2.40 `defn:1-truss-bord` L2772, Rmk 2.41 (the printed "sing_R(a) ∈ sing T" should be `sing S`). W `Bordism/Defs.lean:75` `OneTrussBordism`; TG `Bordism.lean:210` `Bord1`. | Nonempty Boolean profunctor of face orders; functional on `sing × sing`, cofunctional on `reg × reg`; bimonotone for frame orders. | `IsBordism X Y R` and `Bordism X Y` (Bordism.lean). The functional clauses are split into `sing_exists`/`sing_unique`, `reg_exists`/`reg_unique` so that every field is decidable on `Coord`; `IsBordism.iff` and a `Decidable` instance for coordinate trusses. | IV1 | W2.1 | `N✓` (definition, decidability). `W✓`. `[≡]`. |
| BD2 | **Dimension monotonicity**: `R a b → dim b ≤ dim a`. DD Lemma 2.49 `lem:truss-trans-dimensions` L2829 (contradiction with bimonotonicity). W `Bordism/NoSingReg.lean`, `Bordism/Covering.lean`. | Bordism. | `IsBordism.dim_le` (Determination.lean), from the singular-row lemma `IsBordism.dim_eq_zero_of_rel` and its dual `dim_eq_one_of_rel`, which composition (BD6) uses directly. | BD1 | W2.1 | `N✓ dim_le`, `W✓`, `DD✓`. `[≡]`. |
| BD3 | **Endpoint preservation.** DD Lemma 2.50 `lem:truss-trans-endpoints` L2837. W `Bordism/RelateEndpoints.lean`. | Bordism. | Target `IsBordism.rel_end`. | BD1, IV5 | W2.1 | `N–`, `W✓`, `DD✓`. `[≡]`. |
| BD4 | **Singular (and regular) determination** (matched in §3.2). DD Lemma 2.51 `lem:truss-trans-representations` L2850. W `Bordism/Classification.lean:957` `bordism_determined_by_singular`, `Bordism/BordismCount.lean:600` `singularMorphismToBordism`, `singularMorphism_equiv_bordism`; `RegularClassification.lean:529` `bordism_determined_by_regular`; TG `OpenBordism.lean:722` `openBordEquiv` (open only); TT `IntrinsicBordism.lean:143` `correspondence`, `BordismSpecification.lean:78` `reconstruction`. | DD: `f : (sing T, ≼) → (sing S, ≼)` (monotone, read from the notation) preserving singular endpoints; unique `R` with `sing_R = f`. Dually for `reg`. W uniqueness half: `[Fintype T] [Fintype S] [OneTruss T] [OneTruss S]`, `B : OneTrussBordism T S`, `f : SingularMorphism T S` (frame-monotone, `lower_pres`, `upper_pres`), `∀ x y, B.rel x y ↔ f x = y` on singulars ⟹ `B.rel a b ↔ relFromSingularExact f a b`. | **Uniqueness, all 1-trusses:** `IsBordism.eq_of_sing` (two bordisms that agree on singular rows are equal; one inclusion is `IsBordism.le_of_sing`) and `Bordism.ext_sing` (a bordism is determined by its stored singular map), Determination.lean. Formula-free, so it covers closed and half-open trusses. **Existence, open case:** `Coord.isBordism_openRel`, `Coord.openBordism f`, `openBordism_sing`, with DD's interval formula as `lo f a ≤ b ≤ hi f a` (OpenBordism.lean). **Both halves, open case:** `Coord.eq_openBordism` (a bordism `Open k ⇸ Open l` with singular map `f` is `openBordism f`). **Existence, all 1-trusses, and the equivalence:** `SingMap.isBordism_rel`, `SingMap.toBordism`, `Bordism.singEquiv : Bordism X Y ≃ SingMap X Y`, with endpoint preservation `Bordism.sing_lower`/`sing_upper` (DD Lemma 2.50) (SingMap.lean). Checks by `decide`: `isBordism_point_appears`, `isBordism_merge`, `not_isBordism_point_disappears`, `not_isBordism_swap`. | BD1–BD3 | W2.1, B0 (sizes 0–3) | `N✓ eq_of_sing` (uniqueness, general), `N✓ eq_openBordism` (open case, both halves), `N✓ singEquiv` (general, both halves). `W✓`. `[≡]`. |
| BD5 | **Full matching; Cor 2.53.** DD Cor 2.52 `lem:truss-trans-right-left-lifts`, Cor 2.53 `cor:full-matching` L2871. W `Bordism/Convexity.lean`, `TG BordismRel.lean` (totality, convexity). | Bimonotone profunctor fully matching objects and *either* functional on singulars *or* cofunctional on regulars. | Target `IsBordism.of_fullMatch`. | BD4 | W2.1 | `N–`, `W✓`, `DD✓` (via BD4). `[≡]`. |
| BD6 | **Composition, identity and the category `TBord`.** DD Obs 2.44 L2799 (no proof), Notn 2.45. W `Bordism/Comp.lean:25,47`, `Id.lean:467` `id_comp`, `Assoc.lean:21` `comp_assoc`, `Category.lean` (`OneTrussType`); W defines the identity as `singularMorphismToBordism id` and proves `id_rel_iff_face_le`. | Bordisms compose relationally; identity is `Hom_{(T,⊴)}`. | `IsBordism.id` (face order of any 1-truss), `IsBordism.comp` (DD Lemma 2.44; uses BD2 for the middle witnesses and bimonotonicity of a factor), `Bordism.id`, `Bordism.comp` with `id_comp`, `comp_id`, `assoc`, and `TBord` (bundled 1-trusses, **all** objects) with `Category.{u} TBord.{u}` (Composition.lean). `sing` composes covariantly and `reg` contravariantly, by definition. Coordinate skeleton: `TBord.isoCoord` (every object is isomorphic to `𝕋(#X, d₀)`, via IV4 and `Bordism.ofIso`). | BD2, IV4 | W2.1 | `N✓ TBord`, `W✓`, `DD∘`. `[≡]`. |
| BD7 | **Initial and terminal objects.** DD Obs 2.46 `rmk:ebun-initial-terminal` L2808. | — | Targets: `Coord 1 0` terminal, `Coord 1 1` initial. Partial checks `isBordism_point_appears`, `not_isBordism_point_disappears`. | BD4, BD6 | W2.1 | `N–` (checks `N✓`). `DD✓`. |
| BD8 | **Invertible bordisms are balanced isomorphisms, unique.** DD Rmk 2.47. | — | `Bordism.isoOfComp`, `Bordism.eq_ofIso_isoOfComp` (a bordism with a two-sided inverse is `Bordism.ofIso e`), `TBord.trussIso`, `TBord.hom_eq_ofIso`, `TBord.isIso_iff`, `TBord.isoEquiv : (X ≅ Y) ≃ X.str.Iso Y.str`; uniqueness `TBord.instSubsingletonIso` from IV4 `Iso.ext'`, and `TBord.subsingleton_functor_iso` (natural isomorphisms of functors into `TBord` are unique, the functor form of DD Rmk 2.71 for BU4) (IsoBordism.lean). Proof: inverse bordisms have inverse singular and regular maps (by definition of composition); gluing `B.sing` and `C.reg` gives a dimension-preserving bijection, strictly frame-monotone by `Bordism.sing_mono`, its dual `Bordism.reg_mono` and bimonotonicity across dimensions; `OneTrussStr.Iso.ofFrameIso` makes it a 1-truss isomorphism and `Bordism.ext_sing` identifies its bordism with `B`. | BD6 | W2.1 | `N✓ hom_eq_ofIso`, `N✓ instSubsingletonIso`, `DD∘`. |
| BD9 | **Duality `TBord ≅ TBordᵒᵖ`.** DD Constr 2.48 `constr:truss-trans-dualization` L2818. W `Bordism/Dual.lean`, `DualComp.lean`. | Transpose. | `IsBordism.dual`, `Bordism.dual : Bordism X Y → Bordism Y† X†` with `dual_comp`, `dual_id`, and `TBord.dualFunctor : TBord ⥤ TBordᵒᵖ` (Composition.lean). Involution: `OneTrussStr.dualDualIso : X.dual.dual.Iso X` (through `Tᵒᵈᵒᵈ ≃o T`), `Bordism.dual_dual_rel`, and the natural isomorphism `TBord.dualDualIso : dualFunctor ⋙ dualFunctor.op ⋙ unopUnop TBord ≅ 𝟭 TBord`, so `dualFunctor` is an equivalence `TBord ≌ TBordᵒᵖ` (not packaged as `≌`). | BD6, IV7 | W2.1, W2.3 | `N✓ dualFunctor`, `N✓ TBord.dualDualIso`. `W✓`, `DD✓`. `[≡]`. |
| BD10 | **Open bordisms ≃ augmented simplex category; closed ≃ its opposite.** DD: not stated (note 01 §4.2, immediate from Lemma 2.51). W: TG `OpenCoord.lean` (`singEquiv`, `skeletal`); `Zigzag/Defs.lean` uses `Fin n` instead of `AugmentedSimplexCategory`. | Open trusses: endpoint condition vacuous. | Target: equivalence of the full subcategory of open trusses with Mathlib `AugmentedSimplexCategory` (`WithInitial SimplexCategory`), regular dual `f^r m = #{i : f i < m}`. | BD4, BD6 | W2.1, B0 | `N–`, `W~` (no Mathlib Δ₊ equivalence), `DD–`. New statement. |
| BD11 | **Bordism count.** W `Bordism/BordismCount.lean:1769` `bordism_count_theorem` (stars and bars, endpoint corrections). | — | Not required. B0 may use it as an oracle for sizes 0–3. | BD4 | B0 | `W✓`. `[W-only]`. |
| BD12 | **No proper sub-bordism.** W `Bordism/SubBordism.lean:60` `eq_of_rel_subset`. | — | Optional lemma. | BD4 | W2.1 | `W✓`. `[W-only]`. |
| BD13 | **Preimages of a bordism are 1-trusses; restriction of commuting triangles.** W `Bordism/PreimageTruss.lean`, `PreimageRestrict.lean`. DD uses them in Constr 2.230 and 2.243 (face blocks, braces). | — | Target for blocks and braces (TW8). | BD4 | W2.3, F1 | `W✓`, `DD∘`. `[≡]`. |

### 2.3 Labelled 1-trusses and labelled bordisms

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| LB1 | **Labelled 1-truss.** DD Def 2.130 `defn:labeled-1-trusses` L3452. W `LabeledBundle/Defs.lean:41` `LabeledOneTrussType`. | Functor `(T,⊴) → 𝒞`. | A functor `T ⥤ C` on the face order (`Preorder.smallCategory`), no wrapper; checks `constLabel`. | IV1 | W2.1 | `N✓` (by definition). `[≡]`. |
| LB2 | **Labelled bordism.** DD Def 2.132 `defn:labeled-1-truss-bordism` L3471. W `LabeledBordism/Defs.lean:58` `LabeledOneTrussBordism` (strict functor equalities). | Bordism `R` with `lbl : (Tot R, ⊴) → 𝒞`; dom and cod are the restrictions. | `Collage B` (partial order on `T ⊕ S`), `LBordism B L L'` with `inl_comp`, `inr_comp` strict; `LBordism.crossLabel`. Checks: `regularStep` (regular slice `0 ⟶ 1` in the walking arrow), `isEmpty_regularStep_swapped`. | BD1 | W2.1 | `N✓` (definitions and checks). `W✓`. `[≡]`. |
| LB3 | **Composition of labelled bordisms is well defined** (independence of the middle witness). DD Lemma 2.135 `lem:comp-witnesses` L3492 (truss induction over the 2-simplex; index typos). W `LabeledBordism/Comp.lean:213` `crossLbl_well_defined_reg_sing` (witness set is a frame interval, `crossLbl` constant along face-adjacent steps). | Composable labelled bordisms; regular source, singular target is the only non-unique case. | `LBordism.crossLabel_comp_crossLabel_eq` (independence of the middle witness), `LBordism.comp` over `Bordism.comp` with `LBordism.comp_crossLabel`; frame convexity of rows and columns `IsBordism.rel_of_fLE_of_fLE`, `rel_of_fLE_of_fLE'`. Proof route: W's frame walk (Provenance P3), as a downward well-founded induction on the middle frame order. Checks: `LBordism.id` composed with `regularStep` and with `pointStep`; `regularStep.comp pointConst`. | LB2, BD6, BD5 | W2.1 | `N✓` `LBordism.crossLabel_comp_crossLabel_eq`, `LBordism.comp`, `LBordism.comp_crossLabel`. `W✓`, `DD✓`. `[≡]`. |
| LB4 | **The category `LBord C`, forgetful functor, change of labels.** DD Def 2.136, Rmk 2.138, Def 2.139/2.141 `constr:lebun-functor`; Obs 2.145 (comma bicategory, verification omitted). W `LabeledBordism/Category.lean`, `Relabel.lean:32`, `NTruss/Functor.lean:41` `tbord1 : Cat.{max 1 w, max 1 w} ⥤ Cat.{max 1 w, max 1 w}`. | `C` any category. | `LTBord C`: objects a `TBord.{u}` object with a label `carrier ⥤ C` (all 1-trusses, not only coordinate ones), morphisms `Σ B, LBordism B L L'`; `LTBord.{u} C : Type (max (u+1) u₁ v₁)` with `Category.{max u u₁ v₁}`. Laws `LBordism.id_comp`, `comp_id`, `assoc` as `HEq` over the bordism laws, via `LBordism.ext`/`heq_of_crossLabel`. Forgetful functor `LTBord.forget : LTBord C ⥤ TBord`. Relabelling (Relabel.lean): `LTBord.map G : LTBord C ⥤ LTBord D` (post-compose labels, `LBordism.mapLabel`, cross labels `G.map`), strictly functorial (`LTBord.map_id`, `LTBord.map_comp`, both `rfl`), over `forget` (`map_comp_forget`); `LTBord.mapNatTrans α : map G ⟶ map G'` with components the cylinders `LBordism.ofNatTrans` (identity bordism, cross label `L.map (a ≤ a') ≫ α`), `mapNatTrans_id`, `mapNatTrans_comp`, and `LTBord.mapIso : (G ≅ G') → (map G ≅ map G')`. General constructor `LBordism.ofCross` (a labelled bordism from cross labels natural in both ends). | LB3 | W2.1 | `N✓` `LTBord`, `LTBord.forget`, `LBordism.id`, `LBordism.id_comp`, `LBordism.comp_id`, `LBordism.assoc`, `LTBord.map`, `map_comp`, `mapIso`. `W✓` (universe bump), `DD✓`. `[≈]` (universes differ). |
| LB5 | **Labelled duality** `TBord_{/𝒞} ≅ (TBord_{/𝒞ᵒᵖ})ᵒᵖ`. DD Obs 2.165. W `LabeledBundle/Dual.lean`. | — | Target. | LB4, BD9 | W2.1 | `N–`, `W✓`. `[≡]`. |
| LB6 | **Preorder labels.** Roadmap draft §1.3. | `C` a preorder. | A labelled bordism is a bordism with `L a ≤ L' b` whenever `R a b`; example `stepLabel`. | LB2 | W2.1 | `N◦`. `DD–`, `W–`. New statement. |
| LB7 | **∞-categorical labels.** DD Rmk 2.137 `altdefn:infty-truss-bord` L3519 (inner horn claim, no proof); Heidemann 2305.06288. | Quasicategory `𝒞`. | Out of scope (PLAN §6 "Higher semantics"). | — | research | `DD?`, `W–`. |

### 2.4 Bundles and classification

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| BU1 | **Definition of 1-truss bundle.** DD Def 2.54 `defn:1-truss-bundle` L2883 (garbled order symbols). W `Bundle/TotalSpaceDefs.lean` `TotalOneTrussBundle` (finite base, partial frame order total on fibres); primary W form `Bundle/Defs.lean:37` `OneTrussBundle` (fibres and arrows, i.e. a functor). TN `Bundle.lean:118` `OpenBundle` (functor form, open fibres). | Posets `B`, `(T,⊴)`, functor `dim`, order `≼` relating only elements of one fibre; fibres 1-trusses; arrow fibres bordisms. | `Bundle B E` (Tower.lean): `proj : E →o B`; `fibre x : OneTrussStr {e // proj e = x}` with the restricted face order; `arrow : x ≤ y → IsBordism (fibre x) (fibre y) (·.1 ≤ ·.1)`. `Bundle.dim`, `Bundle.arrowBordism`. Example `Coord.collageBundle` over `Fin 2`. | IV1, BD1 | W2.1 | `N✓` (definition, `collageBundle`). `W✓`. `[≡]` with `TotalOneTrussBundle`. |
| BU2 | **Classifying functor** `χ_p : B ⥤ TBord`, i.e. `R_{y,z} ∘ R_{x,y} = R_{x,z}`. DD Constr 2.68 `constr:classification-1`. W: built into the functor form. | Bundle. | `Bundle.arrow_comp` (arrow fibres compose: transitivity for one inclusion, `IsBordism.le_of_sing` for the other) and `Bundle.toFunctor : B ⥤ TBord` (BundleFunctor.lean). | BD4, BD6 | W2.1 | `N✓ toFunctor`, `W✓` (by construction), `DD✓`. |
| BU3 | **Totalization and classification are inverse;** `TrsConc_1(B) ≃ Fun(B, TBord)`. DD Constr 2.69, Obs 2.74 `obs:classification-vs-totalization-1` L2984–2996 (no proof). W `Bundle/TotalSpaceIso.lean` (round trips up to iso), `TotalSpaceCategory.lean` `catEquivFunctor` (category on the total side **transported**), `Bundle/CatEquivalence.lean:88` `catEquivFunctor : OneTrussBundle B ≌ (B ⥤ OneTrussType)` (tautological). | Finite poset base. | `Bundle.ofFunctor F : Bundle B (Total F)` (total poset of `F : B ⥤ TBord`); round trips `Bundle.toFunctorOfFunctorIso : (ofFunctor F).toFunctor ≅ F` and `Bundle.totalIso : E ≃o Total p.toFunctor` over `B` (`totalIso_proj`, `totalIso_dim`), BundleFunctor.lean. Base and fibres share one universe. **Equivalence of categories** (TrsConc.lean): `TrsConc₁ B` has objects the bundles over `B` (`BundleOver`) and morphisms concordance classes. A concordance `Conc` is a bundle over `Cyl B` with natural isomorphisms `src`, `tgt` of its end classifying functors to those of `p` and `q` (DD's "restricts to `p`, `q`" as data). Classes are taken up to invertible concordance compatible with the ends (`Conc.Rel`), which without labels is just isomorphism over `Cyl B` (`TrsConc₁.rel_iff_nonempty_iso`). Composition is DD's: glue the classifying transformations over the prism and totalize the long edge (`Conc.comp`, BU4). Morphisms are intrinsic: `Conc.homEquiv : Quotient … ≃ (G ⟶ H)` is a theorem (injectivity via `cylIsoMk`, surjectivity via totalization). `TrsConc.classify` is full, faithful and essentially surjective, giving `TrsConc₁.equivalence : TrsConc₁ B ≌ (B ⥤ TBord)`. Generic over a classified family (`Classified`), so BU9 is the same construction. Bundle maps remain. | BU1, BU2, BU4 | W2.1, B1 | `N✓` round trips on objects, `N✓ TrsConc₁.equivalence`. `W~` (equivalence by transport), `DD∘`. `[⊃]` intended: native morphisms are intrinsic. |
| BU4 | **Concordances** are bundles over `B × [1]`; they correspond to natural transformations; invertible ones are unique. DD Def 2.70, Rmk 2.71. W `Bundle/TotalSpaceBordism.lean:139` `TotalOneTrussBundleBordism`, `bundleBordismToHom`/`homToBundleBordism` (a section, up to `Equivalent`), `CylinderFunctor.lean` `natTransCylinderEquiv`. | — | Concordance.lean. The cylinder `Cyl B` (a structure with the product order, so that its category is the preorder one, not Mathlib's product category), its ends `cylEnd i`, and `cylTrans F : cylEnd 0 ⋙ F ⟶ cylEnd 1 ⋙ F`. `glue α` has ends `G` and `H` strictly (`cylEnd_zero_comp_glue`, `cylEnd_one_comp_glue`) and transformation `α` (`cylTrans_glue_app`); `glue_cylTrans` holds. Packaged as `cylinderEquiv : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H} ≃ (G ⟶ H)`, for any category `D`. For bundles: `Bundle.concordanceTrans Q` (a bundle over `Cyl B` gives a transformation between the classifying functors of its ends), and `Bundle.ofNatTrans α := ofFunctor (glue α)` with `toFunctorOfNatTransIso`. **Composition** (ConcordanceComp.lean): the prism `Cyl₂ B` (`B × [2]`) with faces `cylFace₀`, `cylFace₁`, `cylFace₂`; `glue₂ α β` glues composable `α : G₀ ⟶ G₁`, `β : G₁ ⟶ G₂` over the prism, with faces `glue α`, `glue β` and `cylFace₁_comp_glue₂ : cylFace₁ ⋙ glue₂ α β = glue (α ≫ β)`; `cylComp F F'` glues two cylinder functors with a strict common end and restricts along `0 ≤ 2`, and `cylinderEquiv_cylComp` says `cylinderEquiv` takes it to vertical composition. For bundles, `Bundle.compWitness α β := ofFunctor (glue₂ α β)` over the prism, whose long edge is classified like `ofNatTrans (α ≫ β)` (`compWitnessFaceIso`). **Invertible concordances are unique** (TrsConc.lean, from BD8 `TBord.subsingleton_functor_iso`): `TrsConc₁.subsingleton_iso`; a concordance is invertible iff its classifying transformation is (`TrsConc₁.isIso_iff`); concordance classes are classifying transformations (`Conc.homEquiv`). | BU3 | W2.1, B1 | `N✓ cylinderEquiv`, `N✓ cylinderEquiv_cylComp`, `N✓ TrsConc₁.subsingleton_iso`, `W~`, `DD✓`. |
| BU5 | **Bundle maps are a different notion** (diposet maps over a base map). DD Def 2.63 `defn:1-truss-bundle-map` L2930, Term 2.64. W: absent from Appendix A; TN `Bundle.lean:244` `BundleMap` (base preserving). | — | Separate type from concordances and from proof steps (PLAN §2.2). Target in W2.2. | BU1, IV6 | W2.2 | `N–`, `W~`. |
| BU6 | **Pullback and restriction.** DD Def 2.76 `constr:1-truss-bundle-pullback`, Rmk 2.78. TN `Poset.lean` (stability of poset coarsenings under pullback). | Monotone `G : B' → B`. | Target `Bundle.pullback`, with fibrewise balanced isomorphism to `p`. | BU1, IV4 | W2.1 | `N–`, `W~`. |
| BU7 | **Bundle duality.** DD Def 2.80 `constr:1-truss-bundle-dualization` L3042, Obs 2.84 (note 01 flags `TrsConc_1(B)` where `Bᵒᵖ` seems intended). W `Bundle/Dual.lean:34`. | — | Target `p† : Tᵒᵈ → Bᵒᵈ`; resolve the `B` versus `Bᵒᵖ` question explicitly. | BU1, IV7 | W2.1 | `N–`, `W✓`, `DD✓` (with a suspected typo). |
| BU8 | **Fibrations and lifts.** DD Obs 2.61 (singular part a discrete opfibration, regular part a discrete fibration), Obs 2.62. | — | Target. | BU1, BD4 | W2.1 | `N–`, `DD∘`. |
| BU9 | **Labelled classification** `TrsConc_1(B, 𝒞) ≃ Fun(B, TBord_{/𝒞})`. DD Constr 2.153–2.158, Obs 2.159; Rmk 2.156 (labelled invertible concordances are not unique). W `LabeledBundle/CatEquivalence.lean` `catEquivFunctor` (morphisms defined as natural transformations: full faithfulness tautological). | — | Labelled bundles are pairs `p : Bundle B E`, `L : E ⥤ C` (strict labels). `Bundle.toLFunctor p L : B ⥤ LTBord C` (fibres labelled by restriction, `Bundle.arrowLBordism` labels the collage of each arrow fibre by restriction of `L`; cross labels are `L.map`, `arrowLBordism_crossLabel`); `Bundle.ofLFunctor F := ofFunctor (F ⋙ LTBord.forget)` with `Bundle.ofLFunctorLabel F : Total (F ⋙ LTBord.forget) ⥤ C` (fibre labels and cross labels of `F`). Round trips: `Bundle.toLFunctorOfLFunctorIso : (ofLFunctor F).toLFunctor (ofLFunctorLabel F) ≅ F` (components `LTBord.isoOfIso` of `fibreTrussIso`, via `LBordism.ofIso` for strictly label-preserving truss isomorphisms) and `Bundle.totalIso_label : p.totalIso.monotone.functor ⋙ ofLFunctorLabel (p.toLFunctor L) = L`, LabelledBundleFunctor.lean. Base and fibres share one universe. **Equivalence of categories** (TrsConc.lean): `LTrsConc₁ B C` (objects `LBundleOver B C`, labelled concordances up to compatible invertible concordance) and `LTrsConc₁.equivalence : LTrsConc₁ B C ≌ (B ⥤ LTBord C)`, the BU3 construction for the classified family `Bundle.lclassified`. Here the compatibility with the ends is needed: **DD Rmk 2.156** is `LTBord.pointZ2Aut_ne_refl`/`LTBord.not_subsingleton_iso` (the point labelled in the one-object category of `ZMod 2` has a non-identity automorphism, the cylinder `homOfNatTrans` of the generator). Labelled bundle maps remain. | BU3, LB4 | W2.1, B1 | `N✓` round trips on objects (`toLFunctorOfLFunctorIso`, `totalIso_label`), `N✓ LTrsConc₁.equivalence`, `N✓ not_subsingleton_iso`. `W~`, `DD∘`. |
| BU10 | **Truss induction: scaffold order of sections and spacers; flatness.** DD Lemma 2.115 `lem:section-induction` L3304, Lemma 2.121 `lem:spacer-induction` L3382, Obs 2.124 `prop:1-truss-bun-euclidean` (second clause left to the reader). | Bundle over a simplex `[m]`. | Target for F1 and as the DD route for LB3. | BU1 | F1 | `N–`, `W–`, `DD✓`/`DD∘`. |
| BU11 | **Suspension.** DD Constr 2.86 (assigns `dim ⊥ = 0`, `dim ⊤ = 1`, inconsistent with Rmk 2.87 and Constr 2.103; intended `dim ⊥ = 1`, `dim ⊤ = 0`). | — | Target with the corrected dimensions. | BU1 | F1 | `N–`, `DD✓` (with a typo). |

### 2.5 n-trusses and towers

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| TW1 | **n-truss, n-truss bundle, labelled versions.** DD Def 2.125 `defn:n-trusses` L3411, Def 2.168, 2.180 `defn:n-truss-bundle` L3822, 2.181, upper truncation Def 2.190. W `NTruss/Tower.lean` `nTowerPkg`, `NTower`, `LabeledNTower`; TN `Tower.lean:161` `Tower P n` (`towerStep`). | Tower of 1-truss bundles, each based on the previous total poset. | `Tower n B` (Tower.lean) by upper truncation: `Tower (n+1) B = Σ E, Bundle B E × Tower n E`; `Tower.top`; `LTower n B C` with `label : top ⥤ C`. Examples `pointAppearsTower`, `regularStepTower`. Lower truncation (DD Def 2.191): the snoc form `STower B n F` (SnocTower.lean), an inductive family indexed by height and top total poset (`base`, `snoc T p` appends `p : Bundle E F` to `T : STower B n E`), the form of Wei's Chapter 2 (lower tower plus top bundle); regrouping `STower.cons`/`uncons` (W `NTruss/Regroup.lean` `towerRegroupEquiv`); `Tower.snocEquiv : Tower n B ≃ Σ F, STower B n F` preserving the top total poset; `LTower.snocEquiv : LTower n B C ≃ LSTower B n C`; projection `STower.proj`, levels `STower.level`. | BU1 | W2.2, W2.3 | `N✓` (definitions, examples, `snocEquiv`). `W✓`. `[≡]` intended; the recursion order differs from W's (bottom-up packages). |
| TW2 | **n-truss bordisms and composition witnesses.** DD Def 2.170, Lemma 2.174 `lem:comp-witnesses-n` L3776–3784 (proof deferred to Obs 2.203). W `NTruss/Classification.lean` (category on towers **defined by transport** along `classifyEquiv`), `Stage/{Defs,Comp,Agree,Determined}.lean`. | Towers over `[1]`, `[2]`. | Target: an intrinsic composition or a documented transport, with the comparison on a base chain of two arrows (PLAN B1). | TW1, LB3 | W2.2, B1 | `N–`, `W~` (by transport), `DD∘`. |
| TW3 | **Iterated classification** `ⁿTBord_{/𝒞} ≃ TBord^n_{/𝒞}`; towers over `B` ↔ functors `B ⥤ LBordⁿ C`. DD Prop 2.179 `prop:labeled-n-truss-bordism` L3814, Constr 2.195, Obs 2.202, 2.204. W `NTruss/Equivalence.lean:84` `classifyEquiv` (equivalence of types), `Classification.lean:104` `nTowerEquivalence` (transported category); TN `IteratedClassifier.lean`, `NoAutIteration.lean:109` `iterLab`; TT `TowerClassifierEquiv`. | `B` a poset, `C : Type v` with `Category.{v}` in TN. | PLAN B2 target `OpenLabelledTowers(B,n,C) ≌ (B ⥤ ZIter n C)` with specified bordism morphisms; open subcategory recursively at every fibre; explicit universes. | TW1, BU9, ZZ2 | B2 | `N–`, `W✓`/`W~` (transport), `DD∘`. |
| TW4 | **Maps of n-truss bundles** (commuting ladders, base and label preservation, levelwise types). DD Def 2.184 `defn:n-truss-bun-map` L3846, Terms 2.185–2.186. TN `Tower.lean:212` `TowerMapPkg` (base preserving; lower total map stored redundantly). | — | Three separate types: bordism morphisms, coarsening maps, proof steps (PLAN §2.2). Coarsening maps native (TowerCoarsening.lean): `Bundle.HomOver p p' a` (a bundle map over a base map `a`, fibrewise `p.fibre x → p'.fibre (a x)`), equivalently a fixed-base map into the pullback (`HomOver.toPullback`/`ofPullback`); `STower.IsCoarsening` levelwise by recursion on snoc towers; labelled `LSTower.Coarsening` with strict labels. Bordism morphisms and proof steps `N–`. | TW1, BU5 | W2.2, W2.3 | `N✓` (coarsening maps), `N–` (others), `W~`. |
| TW5 | **Rigidity**: natural transformations between maps are identities. DD Lemma 2.223 `lem:nat-trafo-open-1truss` L4148, Lemma 2.224 `lem:nat-trafo-open-ntruss` L4160. TN `TowerMap.totHom_injective` (faithfulness of `Tot`). | Open with regular maps, closed with singular maps, coarsenings, degeneracies. | Target; used for uniqueness of normal-form arrows (B5). | TW4 | W2.2 | `N–`, `W~`, `DD✓`. |
| TW6 | **Epi–mono factorisation.** DD Lemma 2.221 `lem:epi-mono-factorization` L4130 (bundle-map verification omitted), Eg 2.220 (fails for general maps). | Singular maps of closed, regular maps of open trusses. | Target. | TW4 | W2.2 | `N–`, `DD∘`. |
| TW7 | **Faces, embeddings, degeneracies, coarsenings.** DD Term 2.212, 2.214 `term:1-truss-surj` L4082, 2.217 `term:embeddings-subtrusses` L4106, Notn 2.218, Rmk 2.219. | Injective / surjective maps with endpoint type and dimension conditions. | Coarsening of a 1-truss = surjective regular map (open: CN2). Native type for coarsenings of bundles and towers per roadmap §3.1: bundles over a fixed base `Bundle.Hom.IsCoarsening` (CN5), over a base map `Bundle.HomOver.IsCoarsening`, towers `STower.IsCoarsening` (TowerCoarsening.lean), defined levelwise and not via the factorisation. **Top-then-lower factorisation, a theorem**: `STower.IsCoarsening.factor` (`f = π ∘ c₁` with `c₁ : p → a^* p'` a fixed-base coarsening and `(a, π)` a coarsening; converse `of_factor`, equivalence `isCoarsening_snoc_iff_pullback`); total maps open (`IsCoarsening.exists_le_of_le_map`), lower map determined (`lower_unique`). Faces, embeddings, degeneracies `N–`. | IV6, TW4 | W2.2, W2.3 | `N✓ STower.IsCoarsening.factor` (coarsenings), `N–` (others), `DD✓` (terminology). |
| TW8 | **Blocks, braces, face blocks.** DD Def 2.225, Constr 2.230 `constr:blocks-in-trusses` L4207, Def 2.242, Constr 2.243. TT braces (`BraceApexCone`, `TransversalBraceProduct`, `MaximalBraces`). | — | Targets for F1 and W2.3. | BD13, TW1 | F1, W2.3 | `N–`, `DD∘`. |

### 2.6 Zigzags (HRV) and their comparison

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| ZZ1 | **Zigzags and zigzag maps with arbitrary regular slices; the category `Z(C)`; `Z(1) ≅ Δ₊`.** HRV Def zigzag `:485–494`, Def zigzag-map `:509–559` (typos: singular index range, one TikZ arrow), composition `:570–577`, `:582–589`. W `Zigzag/Defs.lean:259` `Zigzag`, `:315` `Hom` (four square axioms), `Category.lean`. | `C` any category; singular map `fˢ` in Δ₊, regular map `fʳ = (R fˢ)ᵒᵖ`. | Native (Zigzag.lean): `Zig C` has objects a length `k` and a labelling `Open k ⥤ C` of the face order `r_j ◁ s_j ▷ r_(j+1)`, and morphisms the labelled bordisms of `LTBord C`; composition is composition of labelled bordisms (LB3), not HRV's formula. HRV's formula is a theorem: `Zig.Hom.fs` (singular map, monotone), `fr` (regular map), `sslice`, `rslice` (cross labels), `fs_comp`, `fr_comp`, `sslice_comp`, `rslice_comp`, `fs_id`, `fr_id`; the four square axioms `sq_left`, `sq_right`, `sq_inner`, `sq_empty`. Check: `regularStepZ` (nonidentity regular slice). Not done: every HRV zigzag map comes from a labelled bordism (fullness of the HRV data), `fr = regDual fs`. | BD10 | W2.2, B1 | `N✓ Zig.Hom.sslice_comp`, `N✓ Zig.Hom.rslice_comp`, `N✓ Zig.Hom.sq_left` (HRV data of a labelled bordism); `N–` (converse). `W✓` (`Fin n` model). `[≡]` once the converse is proved. |
| ZZ2 | **Open labelled 1-trusses with labelled bordisms ≌ zigzags.** W `Zigzag/Equivalence.lean:1423` `zigzagEquivalence : Zigzag C ≌ OpenLabeled C` (`OpenLabeled` at `:64`). DD–, HRV–. | `C` any category. | Native (Zigzag.lean): `OneTrussStr.IsOpen` (every singular element has a frame predecessor and successor), `IsOpen.of_iso`, `IsOpen.iso : X.Iso (Open (card X / 2))`, `isOpen_iff_nonempty_iso`; `OpenLTBord C` (full subcategory of `LTBord.{0} C` on open 1-trusses); `Zig.equivalence : Zig C ≌ OpenLTBord C` (`Zig.incl` fully faithful by definition, essentially surjective by classification and `LTBord.isoOfIso`). Change of labels `Zig.map G` (`map_id`, `map_comp` are `rfl`), `Zig.mapNatTrans`, `Zig.mapIso`, `Zig.mapEquiv : (C ≌ D) → (Zig C ≌ Zig D)` with unit `mapIso e.unitIso` and counit `mapIso e.counitIso`. Coordinate trusses are in `Type`; `Zig C : Type (max u₁ v₁)`. | ZZ1, LB4 | B1 | `N✓ Zig.equivalence`, `N✓ Zig.mapEquiv`, `W✓`. `[≡]` as categories of open labelled 1-trusses; the comparison with HRV's hom sets is ZZ1. |
| ZZ3 | **Wraith equivalence** `Δ₊ ≃ Δ₌ᵒᵖ`. HRV `:499–503`. W `Zigzag/Defs.lean:77,84` `wraithFun`, `wraith`, `wraith_le_iff`, `wraith_id`, `wraith_comp` ("is an equivalence" deferred). | `i ↦ min({j | f j ≥ i} ∪ {n})`, equal to `#{j | f j < i}` for monotone `f`. | Native `regDual`; B0 checks all monotones of sizes 0–3. | BD10 | B0, W2.1 | `N–`, `W~`. `[≡]`. |
| ZZ4 | **Globular (RV) zigzag maps**: regular slices identities. RV 1902.03831; HRV `:565`. | — | Subcategory of `Zig C`; corresponds to labelled bordisms with identity regular cross labels. | ZZ1 | W2.2 | `N–`, `W–`. |
| ZZ5 | **Simple degeneracies are π-cocartesian.** HRV Lemma `degeneracy-cocartesian` `:669–687`. W `Zigzag/CoCartesian.lean`. | Face map `d_i`, identity cospan. | Roadmap §2.3 "simple degeneracies". | ZZ1 | W2.2 | `N–`, `W✓`. `[≡]`. |
| ZZ6 | **Degeneracies: decomposition, monic, closure, pullback, finiteness.** HRV `:715` (isos), `:727` (decomposition), `:750` (mono), `:784` (closure), `:825` (cartesian), Prop `degeneracy-pullback` `:884`, `:965` (finite). W `Zigzag/Degeneracy.lean`, `DegPoset.lean`, `DegInjective.lean` (W parametrises by `D : MorphismProperty C`; avoids the pullback proposition). | — | B3/B4 inputs; one level first. | ZZ5 | B3, B4 | `N–`, `W~` (one level). |
| ZZ7 | **`Deg(T)` has a bottom** (HRV absolute normalisation, one level). HRV Prop `degeneracy-initial` `:992`. W `Zigzag/DegInitial.lean:591` `instOrderBotDeg` via `degOrderIso : Deg(T) ≃o {S ⊇ nonIso T}` (combinatorial). | `Z¹(C)`, degeneracies over isomorphisms. | B3 comparison object (incoming least degeneracy, not outgoing terminal coarsening). Native (B3, `Relative/Direction.lean`, dimension 1, identity-based degeneracies): degeneracies into `T` are exactly the re-insertion maps `degR R` of their images (`deg_eq_degR`), images are the admissible sets `R ⊇ nonTriv T` (`deg_adm`, `degR_deg`), and factorisation is image inclusion (`deg_factors_iff`, also for iso bases: `zz_factors_iff_img`). The same `R` parameterise outgoing coarsenings (`coarseningR`, `coarsening_hom_iff`), and `direction` proves that `R ↦ (coarseningR R, degR R)` reverses arrows. Transport: the coarsening is the Wraith dual of the degeneracy (`transport_rPos`, `transport_sPos`). Outputs: with a sink, HRV is N2 with the hit heights as retention constraints (`isTerminalRel_iff`, `normZ_eq_terminalRel`, `relNorm_one_eq`). | ZZ6 | B3 | `N✓ direction`, `deg_eq_degR`, `normZ_eq_terminalRel` (dimension 1); every dimension, level by level: `iter_norm_eq_normalizeRel`, `relNorm_succ_eq`, `direction_iter` (the top stage of HRV over `Zⁿ(L)` is N2's retention-constrained terminal coarsening of the zigzag of normalised slices; the `W2` kernel tests are instances). `W~` (one level only). `[≡]` to CN6 at each stage after reversing arrows. Above dimension 1, degeneracies deleting cospans whose two legs are one non-unit degeneracy have no coarsening counterpart, and HRV's normal form never uses them. |
| ZZ8 | **Relative (sink) normalisation, Construction 13, correctness, globularity.** HRV Prop `initialdegeneratesink` `:1051`, Construction `:1296–1351`, Prop `normalisation-correctness` `:1472`, Lemma `:1627`, Prop `normalisation-globular` `:1667`. Errata found while formalising: Construction `:1297` "factorisations $A_i \to N \to X$" should end in $T$, and `:1298` "$d_P: P \to N$" should be $P \to T$ (`:1278`, `:1301`, `:1329` have $P \to T$). Fig. `normalisation-sink` `:1016–1034` cannot be realised with poset labels unless $F = G = X$ (B0 `RelativeSink` remark), so the native test uses B0's $\mathbb{N}$ instance. | Finite sink `{Aᵢ → T}` in `Zⁿ(C)`. | `Diagram.Theory.Normalize.Relative` (N3, N3b): one construction over any lawful level, parameterised by the dimension-0 units. `relNorm` takes identities (identity-normal form); `isoOps` takes HRV's isomorphisms, with computable inverses, the unit test `isUnitZ`/`invZ` one dimension up, and a re-insertion map whose regular components are `fwd ≫ bwd⁻¹` across deleted cospans. The two agree exactly when isomorphisms are identities (ZZ9). Degeneracies are taken in HRV's decomposed form (`:727`), and leastness is proved by block induction, not by the pullback `:884`. | ZZ6, ZZ7 | N3, B3 | `N✓ NormOps.Correct.iter`, `relNorm_least`, `relNorm_unique`, `relNorm_idem`, `relNorm_globular`, `absNorm_globular`, `absNorm_eq_nf` (agreement with CN/N2 for the empty sink, dimension 1); iso-normal `isoNorm_least` (exact), `isoNorm_unique`, `isoNorm_idem` (up to isomorphism), `isoOps_isUnit_iff`; iso-normal globularity `isoNorm_globular`, `isoAbsNorm_globular` (any correct normaliser: `GlobInvU.iter`), with regularly normalising maps read up to an isomorphism (`NormUpTo`, `isoGlob_rn_iff`), using that an absolute normal form moves along an isomorphism (`normUpTo_comp_unit`). `W–`. `[≈]` (degeneracies in decomposed form; leastness by block induction rather than pullback). |
| ZZ9 | **HRV-normal vs identity-normal.** W `Zigzag/HRVNormal.lean:285` `isNormalForm_of_isHRVNormal` (unconditional), `:306` `isHRVNormal_iff_isNormalForm (h : IsoIsEqToHom C)`, `:135` `isoIsEqToHom_iff_skeletal_noAuto`, `IsoIsEqToHom` at `:95`. | One level; converse needs every iso to be an `eqToHom`, equivalently skeletal and no nontrivial automorphisms. | PLAN B4. Check the walking isomorphism and a one-object group with a nontrivial automorphism. Native (N3b, `Relative/IsoNormal.lean`) compares the *algorithms*, not only the predicates: over any lawful level, `rigid_eq_iso` says the identity-normal and iso-normal relative normal forms (and factors, `rigid_fac_eq_iso`) are equal in every dimension and for every sink when every isomorphism is an identity. `rigid_ne_iso`: a non-identity isomorphism `u` makes `a →u b ←id b` identity-normal (length 1) but not iso-normal (length 0). `rigid_eq_iso_iff` combines the two. Kernel tests: ℤ/2 and the walking isomorphism (`Tests/Normalize/Relative.lean`). Against N2 in dimension 2 (`Relative/DenseCmp.lean`, `Relative/DenseAgree.lean`; identity-based degeneracies over a lawful level): HRV's parallel stage (slices normalised, singular slices relative to the leg composites) retains exactly what N2's lawful (unpinned) stage 1 `normalizeDL` retains (`hrv_reg_eq_stage1`, `hrv_sing_eq_stage1`). The closure stops after one step on dense diagrams (`closureFam_eq_stepFam`). **Agreement** `hrvP_eq_nfOf`: for every valid dense 2-diagram `D`, HRV's parallel stage equals `nfOf (normalizeDL D _)`, the coarsening of `D` by lawful stage 1, with slices, maps and components all equal. Hence `normZ_rigid_two_eq_nfFullL`: the absolute HRV normal form is N2's lawful dense normal form `nfFullL`, because both top stages are the terminal coarsening of the same base. For thin labels, e.g. `Z²(ℕ)`, this is `absNorm_two_eq_nfFullL`. The pinned encoding `normalizeD` retains at least as much (`hrv_reg_le_normalizeD`, `hrv_sing_le_normalizeD`), and the same when no pin fires (`hrv_reg_eq_normalizeD`). `hrv_ne_normalizeD` separates HRV from the pinned encoding only, kernel-checked on `sepD = (0→0←0) → (0→1←0) ← (0→0←0)`. There HRV deletes the trivially labelled regular singular, and the pinned stage 1 keeps it as a `srcPin`, because the leg component `0 ≤ 1` is not an identity. Lawful stage 1 deletes it (`normalizeDL_sepD`). Base stages: ZZ7 (`Relative/Direction.lean`). | ZZ7, CN4 | B4 | `N✓ rigid_eq_iso_iff` (all dimensions, relative sinks), `normZ_rigid_two_eq_nfFullL`/`absNorm_two_eq_nfFullL` (HRV = N2's lawful dense normal form, dimension 2), `W✓` (one level, predicates). `[≡]`. |
| ZZ10 | **Automorphism-freeness propagates up the iterated label tower.** W `Zigzag/AutoPropagation.lean` `tbordN_noNontrivialAuto` (thesis Prop A.14); TN `NoAutIteration.lean:68` `noAut_labOneTruss`, `noAut_iterLab`. | `NoNontrivialAuto C`. | B4 input. | LB4, TW3 | B4 | `N–`, `W✓`. |

### 2.7 Coarsening and strict normalisation

| ID | Result and citations | Exact source hypotheses | Native formulation and conventions | Needs | Owner | Evidence, relation |
|---|---|---|---|---|---|---|
| CN1 | **Poset coarsenings and label descent.** TN `Poset.lean:325` `IsPosetCoarsening` (surjective, open, every arrow fibre zigzag-connected), Lemma 2.5 properties, `Descent.lean:227` `label_descent_unique` (Prop 2.6), W `Transfer/Audit/NonVacuity.lean` (arrow-fibre clause necessary, labels in `WalkingParallelPair`). DD analogue: connected-quotient maps `defn:cquot-map-of-posets` (App. B), `rmk:coarsenings_as_cquotients`. | Finite posets. | Native coarsenings are defined truss-theoretically (roadmap §3.1); poset-level descent is a lemma, not the definition. | TW7 | W2.2, B5 | `N–`, `W✓`. `[≈]` to DD's connected quotients (clauses not compared; note 09 §4.3 confidence medium). |
| CN2 | **Open 1-truss coarsening = surjective regular map.** DD Term 2.214. TN `OneTruss.lean:399` `isCoarsening_iff_surjective_regular` (Prop 2.17). | Open trusses. | Native definition of coarsening at one level. Native: `OneTrussStr.Hom.IsCoarsening` (regular ∧ surjective, all 1-trusses), `Hom.ret`; fibres `Hom.map_eq_iff` (for `a ≺ b`, `F a = F b` iff no retained singular in `[a, b]`, regular maps), dimension from `ret`: `Hom.dim_map_eq_zero_iff`, `Hom.dim_map_eq_of_ret_eq` (`FCT.Truss.Coarsening`). | IV6 | W2.2 | `N✓ Hom.map_eq_iff` (definition; no openness), `W✓`, `DD✓` (terminology). `[≡]`. |
| CN3 | **Retained-set classification, one 1-truss.** TN `Retained.lean:658` `retOrderIso : OutCoarsePoset T ≃o (Finset (Fin T.numSing))ᵒᵈ` (Prop 2.20), labelled Prop 2.23. | Open truss. | Roadmap §3.1 for a single fibre. Native, all 1-trusses (`FCT.Truss.Coarsening`): (a) `Hom.exists_factor_iff`, `Hom.existsUnique_factor`; (b) `Hom.isoOfRetEq`, `Hom.existsUnique_iso_iff`; (c) `OneTrussStr.retQuotMap` onto the representative 1-truss `retQuotStr`, `ret_retQuotMap_of_subset`, `exists_coarsening_coord`. Packaged: `OutCoarsening.retOrderIso : Antisymmetrization X.OutCoarsening (· ≤ ·) ≃o (Set {s // X.dim s = 0})ᵒᵈ` (coarsenings out of `X` with targets in `Type u`, preordered by factorisation). | CN2 | W2.2 | `N✓ Hom.exists_factor_iff`, `N✓ Hom.existsUnique_iso_iff`, `N✓ OneTrussStr.exists_coarsening_coord`, `N✓ OneTrussStr.OutCoarsening.retOrderIso`, `W✓`. `[≡]`; native drops openness (`[⊃]`) and uses `Set` for `Finset (Fin numSing)`. |
| CN4 | **One-level normal form: retain exactly the non-trivially labelled singulars.** TN `OneTrussNorm.lean:108` `isNormalising_iff_ret_eq_nonTriv` (Cor 2.24), Constr 2.25 `normalise`. W legacy `Normalization/NormalForm.lean:51` `IsNormalForm`. | Open labelled truss, strict labels. | PLAN N2 step 1. Native, all 1-trusses (`FCT.Truss.LabelledCoarsening`): `IsIdLabelled`, `NonTriv`, `Hom.IsLabelled` (`F.faceFunctor ⋙ L' = L`), `Hom.nonTriv_subset_ret`, descent `Hom.descend`/`Hom.descend_unique`/`Hom.exists_isLabelled_iff`, `Hom.IsNormalising` (terminal; test targets in `Type u`), `normalMap_isNormalising`, `Hom.isNormalising_iff`, `isNormal_iff`. | CN3 | W2.2, N2 | `N✓ Hom.isNormalising_iff`, `N✓ OneTrussStr.normalMap_isNormalising`, `N✓ Hom.exists_isLabelled_iff`, `W✓`. `[≡]`; native drops openness (`[⊃]`). |
| CN5 | **Bundle coarsenings: fibrewise characterization, forward-stable families, retained-family classification, closure, terminal normaliser, reindexing.** TN `Fibrewise.lean:523` `isCoarsening_iff_fibrewise` (2.26), stable families (2.28–2.29), quotient (2.30), `BundleOrder.lean:170` `labelledRetOrderIso` (2.35), `Section54.lean:60` `isNormalising_iff_retFam_eq_closure'` (2.36), `:75` `bundleNormaliseMap_isNormalising'` (2.37), `BundleNorm.lean:372` `isNormalising_reindex` (2.38). DD–. | Open bundle over a finite poset; strict labels. | Native, all 1-trusses, any base poset (`FCT.Truss.BundleCoarsening`, `FCT.Truss.LabelledBundleCoarsening`): `Bundle.Hom` (total map over `B`, frame-monotone fibrewise), `Hom.fib`, `Hom.IsCoarsening` (fibrewise coarsening), `Hom.isCoarsening_iff` (surjective and regular total map), total-map lifting `Hom.le_iff_imageRel`/`exists_lift_le`/`exists_le_of_le_map` from `IsBordism.isBordism_imageRel` (image of a bordism under end coarsenings); `Hom.retFam`, `IsForwardStable` (via `Bundle.sing`), `Hom.isForwardStable_retFam` (2.28–2.29); `quot`/`quotMap` via `ofFunctor`, `retFam_quotMap`, `exists_retFam_eq` (2.30); `Hom.exists_factor_iff`, `existsUnique_factor`, `isoOfRetFamEq`, `existsUnique_iso_iff` (2.35); `nonTriv` (fibrewise `NonTriv`, cross arrows excluded, consistency via `Hom.labelEqv_of_lifts`), `closure` (σ-reachability `mem_closure_iff_sing`, `closure_subset_iff`), `Hom.exists_isLabelled_iff_closure`, `Hom.descend`, `Hom.IsNormalising`, `Hom.isNormalising_iff_retFam_eq_closure` (2.36), `normalMap_isNormalising` (2.37), `isNormal_iff`; `pullback`, `pullLabel`, `Hom.pullback`, `mem_closure_pullback`, `Hom.IsNormalising.pullback` for open `G` (`exists_le_of_isLowerSet`) (2.38). Forced-level check on the collage of `idBordism 3 1` (`tgtSing_mem_closure`, `tgtSing_notMem_nonTriv`). | CN4, BU6 | W2.2 | `N✓ Hom.exists_factor_iff`, `N✓ Bundle.exists_retFam_eq`, `N✓ Hom.isNormalising_iff_retFam_eq_closure`, `N✓ Bundle.normalMap_isNormalising`, `N✓ Hom.IsNormalising.pullback`, `N✓ Hom.IsNormalising.pullback_iff`, `W✓`. `[⊃]`: native drops openness and finiteness of the base. Base change along arbitrary monotone `G` (BaseChange.lean): `mem_closure_of_mem_closure_pullback` (pulled-back closure ⊆ pullback of closure, any `G`), `Hom.IsNormalising.existsUnique_comparison` (the normal form of `G^* p` is a unique labelled coarsening of `G^*` of the normal form), `Hom.IsNormalising.pullback_iff` (`G^* q` normalising iff closures commute along `G`), and `not_isNormalising_pullback_normalMap` (openness cannot be dropped: the forced-level example pulled back to the top point of `Fin 2`). |
| CN6 | **Terminal labelled coarsening of towers** (matched in §3.3). TN `RecursiveNorm.lean:171` `towerNormalise`, `:268` `towerNormalise_isNormalising`, `:308` `towerNormalise_universal`; ingredients `TopReflection.lean:562` `reflection`, `:576` `lam_isNormalising_iff` (2.44), `SuccNormalising.lean:139` (2.45), `Section55.lean:39` `successor_tfae'` (2.39), `BlockNormality.lean:75` `isNormal_iff_blocks` (2.47); definitions `Terminality.lean:58` `IsNormalising`, `Context.lean:129` `IsCoarsening`, `:225` `LabObj`. DD–. | `P : FPoset.{u}`, `C : Type v`, `[Category.{v} C]`; fibrewise-open towers; coarsening = poset coarsening with non-decreasing dimension signature; strict labels `A.label = Tot(q) ⋙ B.label`. No automorphism-freeness (the thesis assumes it, the Lean does not). | PLAN §4C 3.2 and B3: for every labelled coarsening `r : T ⟶ D` a unique labelled coarsening `h : D ⟶ N` with `r ≫ h = q`; normality; idempotence up to compatible isomorphism; open and later closed. **Relative form, proved** (`diagram/Diagram/Theory/Reflection.lean`, Mathlib-only): with outgoing coarsenings as preorders and Prop 2.44 as `GaloisInsertion Φ Λ`, `Reflection.isTop_iff` (Thm 2.45: `R` terminal iff `Φ R` terminal and `Λ (Φ R) ≤ R`), `isTop_u_iff` (`lam_isNormalising_iff`) and `exists_isTop_iff` (the recursion step of Construction 2.48). **Native ingredients** (TopNormalisation.lean, on snoc towers): Constr 2.41 `LSTower.topNormalise : Coarsening A A.topNF` (fixed-base normal form of the top bundle, CN5), `topNF_topNormal`, `exists_comp_topNormalise` (coarsenings into top-normal targets factor through it); Lemma 2.42 `Bundle.isNormalising_comp_pullback` and tower form `exists_comp_topNormalise_comp`; Lemma 2.43 `LSTower.liftCoarsening` and, with labels in `B(C) = LTBord C` (BU9), `exists_lift_of_classifier`; fixed-base `Hom.isNormalising_of_isNormal`, `IsNormal.pullback` (2.38 for normality). **Prop 2.44 and Thm 2.45 instantiated** (TopReflection.lean): `LSTower.LowerOut A` (coarsenings of `A.topNF` with top-normal target, the intrinsic form of Wei's `Q`), `lam`, `phi`, `topReflection : GaloisInsertion A.phi A.lam` (`Reflection` generalised to a preorder `Q`), `isTop_iff` (2.45), `isTop_lam_iff`, `exists_isTop_iff`. **Construction 2.48** (TowerNormalForm.lean): `LSTower.exists_isTop'`, every `C`-labelled snoc tower over any `B : PartOrd.{u}` has a terminal outgoing labelled coarsening, by induction on the height with the lower tower labelled by the strict classifier `Bundle.skClassifier` in the strict skeleton `LTBord.Sk C` (labelled 1-trusses up to `isoOfIso`); comparison map `LSTower.psi` (Lemma 2.43), `exists_le_psi`; uniqueness into top-normal targets `Coarsening.eq_of_proj_eq`. **Follow-ups** (NormalTower.lean): `LSTower.IsNormal A := IsTop (Out.refl A)`. The normal form is normal (`isNormal_tgt_of_isTop`). A tower is normal iff every outgoing coarsening is an isomorphism (`isNormal_iff_forall_isIso`, `IsNormal.isIso`), so normalising a normal tower, or a normal form (idempotence, `isIso_of_isTop_of_isTop_tgt`), gives the identity up to compatible isomorphism. Normal forms are unique up to unique compatible isomorphism (`existsUnique_iso_of_isTop`). **Closed towers**: no hypothesis of the construction or its ingredients mentions openness of fibres; the only openness hypotheses are on base maps (`IsNormal.pullback`, `IsNormal.of_pullback`), so `exists_isTop'` covers open, closed and half-open towers. **Comparison with TN** (statements only, Provenance P15; details in the NormalTower.lean docstring). On fibrewise-open towers over a finite poset the statements match: (i) objects correspond through classification, up to isomorphism; (ii) TN's coarsenings (poset coarsening of the total map with a non-decreasing dimension signature) equal the native levelwise ones by TN's own `isCoarsening_iff_two` and `isCoarsening_iff_fibrewise`; (iii) labels are strict in both; (iv) TN `IsNormalising` is native `IsTop` through `isTop_iff_existsUnique`. Two things remain different: TN constructs the normal form as data while native proves existence, and the recursive step uses TN's `LabOneTruss C` representatives where native uses `LTBord.Sk C`. Dense 2-diagrams over a lawful level (`Diagram.Theory.Normalize.DenseLawful`): the laws make every coarsening of the top bundle admissible (`Dense.nfOf_ok`), Lemma 2.42 holds without pins (`Dense.triv_stage1_of_triv_lawful`), and the two-stage normal form `Dense.nfFullL` is terminal among all dense tower coarsenings (`Dense.nfFullLC_isTop`). Over any presented base, every top coarsening of a valid dense bundle over a lawful level is valid (`ZBundle.nfOf_ok`, `Diagram.Theory.Normalize.ZBundle`). Over the total poset of a valid dense bundle (fibre legs, singular-cross and regular-cross arrows), the reclassification of every top coarsening is valid one level down (`ZBundle.reclass_ok`, `Diagram.Theory.Normalize.ZTotal`), because descending commutes with composition (`descMap_comp`). The pinned law-free encoding has no terminal object in general (`Dense.Example.no_isTop`; its pin is spurious over a lawful level, `Tests.Normalize.DenseLawful`). | CN5, TW3 | W2.2, W2.3, B3, N2 | `N✓` relative form (given the Galois insertion); `N✓ LSTower.topNormalise` (2.41), `N✓ Bundle.isNormalising_comp_pullback` (2.42), `N✓ LSTower.liftCoarsening` (2.43), `N✓ LSTower.topReflection` (2.44), `N✓ LSTower.isTop_iff` (2.45), `N✓ LSTower.exists_isTop'` (2.48, existence), `N✓ isNormal_tgt_of_isTop`, `N✓ existsUnique_iso_of_isTop`. `W✓`. `[⊃]`: native covers all bases and fibres; on fibrewise-open towers over a finite poset the correspondence with TN is documented, not formal. |
| CN7 | **Legacy Procedure I.** W `Normalization/TowerProcedureI.lean:333` `procedureI`, `:2227` `procedureI_isNormalForm` (output uncollapsible; no universality); Boolean cover labels. | Levelwise-open towers. | Comparison only (PLAN B4 last paragraph); not an alias of CN6. | CN6 | B4 | `W~` (no agreement theorem with CN6 in W). |
| CN8 | **DD normalized stratified trusses and confluence.** DD Def 5.3 `defn:norm-classes` L5865 ("any label preserving truss coarsening is an identity"), Prop 5.69 L6368 (geometric proof via mesh join), Rmk 5.71 (combinatorial pushout proof claimed only). | Stratified trusses: labels are characteristic maps of stratifications (posets). | PLAN B5: restrict to connected-quotient labels; prove descent, the open case from CN6, mixed and closed cases separately. DD's "no nontrivial coarsening" is not the terminal-object property; they agree only after confluence. | CN6, TW5, CN1 | B5 | `N–`, `W–` (W proves terminality instead), `DD✓` (geometric) / `DD?` (5.71). `[≈]`. |
| CN9 | **Strict labels are harmless without automorphisms.** TN `NoAut.lean:83` `labelComparison_unique`. | `NoAut C`. | Remark for B4; native keeps strict labels and treats iso-normality separately. | — | B4 | `W✓`. `[W-only]`. |
| CN10 | **Dorn's collapse normal form.** Dorn 1812.10586 `defn:collapse_normal_form` (cited by W legacy as "Dorn18 §S.3.4"). | — | PLAN B4: a further comparison requiring the same universal property. | CN6 | B4 | `W~`. |

### 2.8 Geometric results of Wei's thesis (TT)

These rows are statement references for W2.3–W2.4, W3 and F1–F8. The native formulations are
those of PLAN §§3, 5.2 and 6; we record the exact W hypotheses here so that those packets can check
whether a native statement is stronger, weaker or differently scoped (PLAN §5.2 W4).

| ID | Result and citations | Exact source hypotheses (W) | Native target | Owner | Evidence, relation |
|---|---|---|---|---|---|
| GE1 | **Lemma 3.10**, realisation invariant under coarsening. TT `BooleanPLRealisation.lean:14` `boolean_pairs`; `StratifiedCoarsening.lean:13` `Realises`, `RealisedCompactification.lean:11` `Compares`. | Strict label-preserving coarsening of Boolean-marked towers, given completions; bi-PL homeomorphism of compactified realisations carrying strata and marks. | W2.3 completion independence and coarsening invariance. | W2.3 | `W✓`. |
| GE2 | **Constr 3.4, Prop 3.7**, cubical compactification and marked stages. TT `CubicalTower.lean:12` `Completion`, `:31` `exists_completion`, `:43` `fromOpen`; `CompactifiedCellularity.lean:45` `distinguished`; `CubicalTower.marked_stage:68`, `marked_realisation:80`. F3 statement references: `IntervalMesh.lean` (`originalHeights`, `realise`), `OpenMeshImage.lean` (`original_mesh_image`), `TowerPLRealisation.lean` (`closed_tower`, `tower`, `chapterTwo`), `TowerFrame.lean:15,96`, `OpenTowerFrame.lean:14,64`. | Open tower, completion `(D, i, r)` with `r ∘ i = id`, `i ∘ r ≤ id`. | W2.3 cubical completion; F3 `CMsh`, `ETrs (CMsh T) ≅ T`. | W2.3, F3 | `W✓`. `[≈]` (W realises in `C → ℝ` by a linear frame embedding, not via DD meshes). |
| GE3 | **Prop 3.12**, local flatness for Chapter-2 towers. TT `LocalFlatnessCriterion.lean:556` `chapterTwo_local_flatness_iff`. | Raw (not normalised) cells; link pair `(Iio x, Q ∩ Iio x)` standard `(n−d, m−d)`. | G §2.1/2.1a pair-link work. | W2.3, P0 | `W✓`. |
| GE4 | **Def 3.17 CMD, `IsCMDmn`.** TT `CMD.lean:11–25` (`IsCMDmn` at `:23`), `LocalNormalisation.lean:15–27`, `PointedRestriction.lean:46`. | Transversal signature `(1,…,1,0,…,0)` of the normalised local brace apex; `m < n`; marked cells of total dimension `≤ m`. | F8 comparison with MD neighbourhoods via component splitting (`ComponentStratification.lean:19` `factor`, Remark 3.20 `CMDComponentComparison.lean:257`). | W2.3, F8 | `W✓`. `[≈]` to DD/MD manifold diagrams (author's own definition). |
| GE5 | **Def 3.26 tangles.** TT `TangleCriterion.lean:27–52` `IsTangle`, `IsSingularity`, `IsIsotopy` (relative to a completion `W`). Also W `NTruss/Tangle.lean:66` `IsTangle23` (decidable sphere surrogate). | CMD plus PL local flatness of the framed realised marked set. | F8: treat MD transversality and W's `IsTangle` separately. | F8 | `W✓`. `[≈]`: W builds in standard PL sphere pairs, DD tame tangles allow any tame link (note 10 §4). |
| GE6 | **Prop 3.28, tangle criterion.** TT `TangleCriterion.lean:358` `tangle_iff_reduced_links`, `:373` `tangle_iff_reduced_cones`. | `(m,n)`-CMD; `IsTangle W m ↔ ∀ x ∈ marked T, StandardSpherePair (reducedAmbientLink) (reducedMarkedLink) (n − k_x) (m − k_x)`. | W2.3, comparing explicit relative PL charts and link pairs with these exact assumptions (PLAN §5.2 W2.3). | W2.3 | `W✓`. Topological, not decidable. |
| GE7 | **Prop 3.29**, tangle-hood invariant under coarsening and completions. TT `TangleCriterion.lean:317` `tangle_coarsening_iff`. | Any completions `W`, `W'`. | W2.3. | W2.3 | `W✓`. |
| GE8 | **Ex 3.31**, normal 1-singularities are cap or cup. TT `LowDimSingularities.lean:1130` `normal_singularity_classification`; A.20 `TwoBrace.classification`. | Boolean 2-towers at universe 0. | F8 check (cap, cup). | F8 | `W✓`. |
| GE9 | **Prop 3.33**, local normal forms. TT `LocalNormalForms.lean:270` `local_normal_forms`. | At a marked cell the normalised local brace is `Shift.labelled k U` with `U` a normal `(m−k)`-singularity; empty at unmarked cells. | W2.3. | W2.3 | `W✓`. |
| GE10 | **Prop 3.34 ("provisional")**, compactified tangles are proper PL submanifolds. TT `CompactProperTangle.lean:56` `compact_proper_tangle`, `CompactChartExtension.lean:105` `compact_singularity`, `MarkedManifoldAtlas.lean:116` `marked_manifold`. | `ProperFlatCharts` in the closed cube; Mathlib `IsManifold (𝓡∂ m) 0`. | W2.3, before gluing (PLAN §5.2). | W2.3 | `W✓`. |
| GE11 | **Remark 3.27**, a knotted cone. TT `KnottedCone.lean` `knotted_cone`. | Nonstandard pair `S² ⊂ S⁴`. | Check in G §2.1a ("cone on a knotted link"). | W2.3, P0 | `W✓`. |
| GE12 | **Thm 4.12**, assembly from normal singularities and empty pieces. TT `SingularityAssembly.lean:36` `assembly`; Prop 4.9 `OrderedBracePasting.lean:422` `reassembly`. | Tangle `T : Actual n` (universe 0). | W2.4. | W2.4 | `W✓`. |
| GE13 | **Thm 4.16**, globular identities. TT `ArrowGlobularityIdentities.lean:453` `boundary_identities_normalise`, `boundary_identities_raw`. | Boundary-globular towers. | W2.4 regression boundary (PLAN §5.2). | W2.4 | `W✓`. |
| GE14 | **Thm 4.17, Cor 4.18**, automatic globularity in low dimension. TT `GlobularityRange.lean:24,33`. | CMDs; `n ≤ 3` or `m ≤ 1`. | W2.4 ("automatic low-height results"). | W2.4 | `W✓`. |
| GE15 | **Prop 4.22**, the double cone is terminal. TT `DoubleConeTerminality.lean:170` `doubleCone_terminal_of_raw`, `DoubleConeCells.lean:308`, `GlobularClassifierComparison.lean:234,242`; Def 4.20 `FixedBoundaryRecognition.lean:141,171`, `RecursiveDoubleCone.lean:13,19`. | Boundary-raw-globular towers with given sides. | W2.4. | W2.4 | `W✓`. |
| GE16 | **Prop 4.23**, normal globular singularities are double cones on their boundary. TT `SingularityDoubleCone.lean:33` `reconstruction` (an *equality* of `LabObj`s). | Normal, boundary-globular singularity. | W2.4 (terminal double cone 4.23 in the regression boundary). | W2.4 | `W✓`. Strict equality is stronger than iso. |
| GE17 | **Thm 4.31**, generation. TT `GlobularGeneration.lean:34` `tangle : P.Tangle → Globular P.tower → BinaryGenerated P.tower`; `OrderedSlabProgram.lean:15` `BinaryGenerated` (empty point, shift, refine, glue, cone), `:94`; Remark 4.34 `GlobularGeneration.lean:27` `cmd`; Cor 4.32 `binary_generated_of_height_le_three:108`; 4.35 `ConstructionProgram` (`program_iff_binaryGenerated`), `CountablePresentations.listing` (noncomputable). | Globularity is a hypothesis; existence of a derivation only; no non-generation example in W. | W2.4: five constructors, boundary identities 4.16, terminal double cone 4.23; distinguish automatic low-height results from the conditional general version. A program witness does not validate editor moves. | W2.4 | `W✓`. |
| GE18 | **Ex 4.33**, torus. TT `TorusTangle.lean:137` `torus_movie_example` (kernel `decide`). | — | W2.4 native torus. | W2.4 | `W✓`. |
| GE19 | **Conj 5.36**, framing existence. TT `FramingExistence.lean:21` `Conjecture` (a `Prop`; `m = 0` proved, `iff_of_pair_equiv`). | Compact `ProperFlatCharts` submanifold of the cube, `m < n`. | Open-problem register beyond dimension zero (PLAN §5.2). | research | `W~` (stated only). |
| GE20 | **Conj 6.4**, Morse replacement. TT `MorseReplacement.lean:38` `MorseDecompositionAt` (a `Prop`; curves `curve_morseDecompositionAt`). | — | Open-problem register beyond curves. | research | `W~`. |
| GE21 | **Lemma 6.17**, greedy band moves; saddle distance. TT `BandMoves.lean:54` `greedy_band_moves`; W `Saddle/Distance.lean:589` `saddle_distance : d f g = n − c f g`. | Non-crossing matchings of `2r` points. | W2.4 surface replacement input. | W2.4 | `W✓`. `[W-only]`. |
| GE22 | **Thm 6.21**, relative surface replacement. TT `SurfaceReplacementTheorem.lean:31` `surface_replacement`; chain `PolyhedralEuler*`, `SurfaceDualCollapse.lean`, `SurfaceCollapseDisk.lean` (`collapsible_surface_ball`), `SurfaceSchoenflies.lean` (`PLSchoenflies3`), `SurfaceAlexanderInput.lean:16` `BallFilling`, `SurfaceAlexanderLibrary.lean:62` `ballFilling` (from Q `IsPLSphere.exists_isPLBall_frontier_eq`, `PLSchoenflies.lean:785`), `SurfacePLFormatBridge.lean`, `SurfaceBoundedSchoenfliesBridge.lean`, `SurfaceSphereSchoenflies.lean`. | `H : RelativeFraming.Data …` of a Boolean 3-tower that is a 2-singularity, cut-point set of size `2k`; conclusion keeps `M`, side framings and collar fixed; events cusp/birth/merge-saddle/death up to reflection, `k − 1` saddles. | W2.4 with the embedded surface, collar, side and boundary hypotheses retained; W3 supplies the native ball filling (PLAN §5.2 W3). Conditional version first. | W2.4, W3 | `W✓` (depends on Q). |
| GE23 | **Thm 6.26**, index lower bound (partial). TT `MovieIndexCounts.lean:36` `index_two_bound_of_reverse`, `criticalPointsOfIndex_reverse`. | The index-1 bound is a hypothesis (`lower`). | Open-problem register (PLAN §5.2 regression boundary). | research | `W~`. |
| GE24 | **Supplier files of PLAN §3.1–3.2.** TT `RegularCellComparison.lean:385` `regular_complex_barycentric`, `CellularCW.lean:75` `cw_realisation`, `CellBall.lean` (`ici_cone`, `extend_cell_chart`); `CommonSubdivision.lean`, `HyperplaneSubdivision.lean` (`subdivide_by_hyperplanes`), `AffineSubdivision.lean`; `SimplexBall.lean` (`simplex_ball`), `VertexPairChart.lean`, `FlatChartTransport.lean` (`pullback_flat_chart`), `SurfacePLFormatBridge.lean`; `OrderLinkSpherePair.lean` (`cell_order_link_pair`), `FlatVertexLink.lean`, `GeometricOrderLink.lean`; `CollarModel.lean:18` `Model`, `CollaredBoundaryExtension.lean`, `RefinedGluingCollar.lean`, `MarkedManifoldAtlas.lean`; `ComponentStratification.lean`, `StratifiedCoarsening.lean`. | Concrete realisations in `Fin n → ℝ`; PL = finitely many affine pieces on a finite complex; disks are sup-norm cubes. | Statement references for P0 and the G/A amendments (PLAN §3); native work uses T's types. | P0, W2.3 | `W✓`. `[≈]` (W's PL notions are local, not T's). |

### 2.9 Dorn–Douglas results relied on by the geometric packets

Rows give the DD number and the consuming packet. Locations, typos and proof status are in note
02 (`notes/02-fct-book-part2.md`) §§3, 6 and note 01 (`notes/01-fct-book-part1.md`) §5.
None of these has a W counterpart except where noted.

| ID | DD result | Content | Owner | Evidence |
|---|---|---|---|---|
| DD1 | Def 1.219, Thm 3.1–3.3, Lemma 3.27, 3.28, Cor 3.36, App. B | PL cellular posets; framed cells ↔ blocks, flat complexes ↔ closed singular trusses, complexes ↔ regular block sets; shellings and thinness | F1, RegularCellComplexes | `DD✓`; W `TT RegularCellComparison` is a different (non-framed) comparison. |
| DD2 | B.5–B.55 | Finite connected partitions, characteristic maps, connected quotients, classifying stratifications | FiniteStratifications §1, B5 | `DD✓`. |
| DD3 | B.61–B.81, 4.19–4.45, 4.99, Lem B.80 | Mapping spaces, stratumwise bundles, conical charts, entrance/exit paths; regular cells are entrance-path 0-truncated | FiniteStratifications §§2–3, F2, F4 | `DD✓`/`DD∘`. |
| DD4 | 4.43, 4.45 | Disk between continuous graphs; quotient-cylindrical cells | F2 | `DD✓`. |
| DD5 | Rmk 4.53 | General mixed meshes are regular cell stratifications (**proof omitted**, used at `pq.tex:6018`) | F5 | `DD?`. |
| DD6 | Thm 4.69, Cor 4.70 | Meshes ≃ trusses (closed/singular and open/regular), with `ETrs`, `CMsh` | F3, F4 | `DD✓` for the two uniform cases. |
| DD7 | 4.83, 4.86, 4.92, 4.99, 4.102; Rmks 4.84, 4.101 | Conservativity, section transport, family lifting, weak contractibility of hom fibres; general degeneracies/coarsenings "need a little more care" | F4, F5 | `DD✓`; general case `DD∘`. |
| DD8 | Constr 4.103, Def 4.115, Constrs 4.123–4.125 | Classifying meshes of closed and general trusses; `CrsMsh` | F3, F7 | `DD✓`. |
| DD9 | 5.4, 5.5, 5.6, 5.7, 5.9, 5.10 | Classification by normalized stratified trusses, PL-ness, framed Hauptvermutung, PL stratifications are flat framed, computability, decidability | F7 | `DD✓`; 5.9–5.10 need a presented refining mesh. |
| DD10 | Key Lemma 5.20, 5.21, 5.23–5.25, Thm 5.27, Lem 5.29 | Join stability, coarsest refining mesh, transport | F6 | `DD✓` (uses DD5 in the mixed case). |
| DD11 | 5.59–5.64, 4.103, 4.115 | Triangulations, linear meshes, subdivision-relative PL maps | G §§1.6, 11.1, 11.3, F7 | `DD✓`. |
| DD12 | Prop 5.69, Rmk 5.71 | Confluence of truss coarsenings | B5 | see CN8. |
| DD13 | App. A, Chs. 1, 3 | Flags, affine projections, order of sections | F1 | `DD✓`. |

## 3. Matched specifications

PLAN §10.1 asks W0 to match one interval statement and one terminality statement to native
specifications. The interval statement is now proved natively (§3.1). The bordism determination
statement (§3.2) is proved in the open case for existence; uniqueness is the next W2.1 target. The terminality statement (§3.3) is specified, not
proved.

### 3.1 Interval: intrinsic axioms ⇔ coordinate model (IV1–IV4)

**Reference.** W `Truss/OneTruss/TrussIso.lean:375`:

```lean
theorem truss_classification (T : Type) [Finite T] [OneTruss T] :
    ∃! (S : StdOneTruss), Nonempty (TrussIso T S)
```

with `OneTruss` (`Defs.lean:63`) extending `Fence` (height one, connected, acyclic, degree at most
two) by `frameOrder`, `dim`, `dim_strict_mono` and `bimonotone` (comparable ⇒ frame-adjacent); the
literal book form is `CandidateOneTruss` (`CandidateDef.lean:102`, `frame_comp_iff`). TT
`IntrinsicInterval.lean:89` re-proves this against the Chapter-2 coordinates (`∃! T, Nonempty
(Chart X T)`).

**Native, proved** (`fct/FCT/Truss/IntervalClassification.lean`):

```lean
noncomputable def OneTrussStr.classify (X : OneTrussStr T) :
    X.Iso (Coord.str X.card X.initDim)
theorem OneTrussStr.Iso.ext' (f g : X.Iso Y) : f = g
theorem Coord.eq_of_iso (f : (str n d).Iso (str m e)) : n = m ∧ d = e
theorem OneTrussStr.nonempty_iso_coord_iff (n : ℕ) [NeZero n] (d : Fin 2) :
    Nonempty (X.Iso (Coord.str n d)) ↔ n = X.card ∧ d = X.initDim
```

together with `Coord.str` (coordinate ⇒ intrinsic), `OneTrussStr.le_iff` and `ofFrame` (face order
⇔ frame order plus alternating dimension).

**Comparison of hypotheses.** W's class needs `Fence`'s graph axioms as hypotheses and derives the
converse direction of `bimonotone` in `CandidateDef`. The native structure states DD's clause
directly as an `iff` (as `CandidateOneTruss` does), with finiteness and nonemptiness as fields.
W's carriers are in `Type`, ours in `Type u`. W's conclusion is uniqueness of the model with mere
existence of an isomorphism. The native statement also proves the isomorphism unique, and its
isomorphisms preserve and reflect both orders and dimension. Neither development uses the other's
definitions, so the relation is `[⊃]` by an independent proof, not a checked equivalence of
`OneTruss` and `OneTrussStr`.

### 3.2 Bordism: singular determination (BD4)

**Reference.** DD Lemma 2.51 (`pq.tex:2850`): given `f : (sing T, ≼) → (sing S, ≼)` preserving
singular endpoints there is a unique bordism `R` with `sing_R = f`; the proof's formula relates a
regular `a` to `b` iff `sing_R(a−1) ≤ b ≤ sing_R(a+1)` (bounds omitted at the ends). W splits it
into `bordism_determined_by_singular` (`Bordism/Classification.lean:957`, uniqueness, 500 lines
of case analysis) and `singularMorphismToBordism`/`singularMorphism_equiv_bordism`
(`BordismCount.lean`).

**Native, proved.** Uniqueness for all 1-trusses (`fct/FCT/Truss/Determination.lean`):

```lean
theorem IsBordism.eq_of_sing (h : IsBordism X Y R) (h' : IsBordism X Y R')
    (hs : ∀ a b, X.dim a = 0 → (R a b ↔ R' a b)) : R = R'
theorem Bordism.ext_sing {B B' : Bordism X Y} (h : B.sing = B'.sing) : B = B'
```

The proof is formula-free. It uses the singular-row lemma (`dim_eq_zero_of_rel`: a singular
element relates only to singular elements), totality (`exists_rel_right`) and frame covers. Each
case ends in a bimonotonicity contradiction for `R` or `R'`, so closed and half-open trusses need
no separate treatment. B0's `Diagram.Theory.Comparison.eq_bordOfSing` proves the open case for its
Boolean encoding by comparing with the explicit formula. Only its statement was consulted (P9).

Existence in the open case (`fct/FCT/Truss/OpenBordism.lean`):

```lean
theorem Coord.isBordism_openRel (f : Fin k →o Fin l) :
    IsBordism (str (2 * k + 1) 1) (str (2 * l + 1) 1) (openRel f)
theorem Coord.openBordism_sing (j : Fin k) :
    (openBordism f).rel (Open.sing j) (Open.sing (f j))
theorem Coord.eq_openBordism (f : Fin k →o Fin l) (B : Bordism ...)
    (hf : ∀ j, B.rel (Open.sing j) (Open.sing (f j))) : B = openBordism f
```

`openRel f a b ↔ lo f a ≤ b ≤ hi f a` on positions is DD's formula. The existence proof rests on
`hi_le_lo` (frame-earlier source elements have frame-earlier target intervals), which is also the
whole content of bimonotonicity.

**Native, proved: existence for all 1-trusses and the equivalence**
(`fct/FCT/Truss/SingMap.lean`):

```lean
@[ext] structure SingMap (X : OneTrussStr T) (Y : OneTrussStr S) where
  toFun : {a // X.dim a = 0} → {b // Y.dim b = 0}
  mono : ∀ s t, X.FLE s.1 t.1 → Y.FLE (toFun s).1 (toFun t).1
  lower : ∀ s, (∀ t, X.FLE s.1 t) → ∀ t, Y.FLE (toFun s).1 t
  upper : ∀ s, (∀ t, X.FLE t s.1) → ∀ t, Y.FLE t (toFun s).1
def Bordism.toSingMap (B : Bordism X Y) : SingMap X Y
theorem SingMap.isBordism_rel (f : SingMap X Y) : IsBordism X Y f.rel
noncomputable def Bordism.singEquiv : Bordism X Y ≃ SingMap X Y
```

`Bordism.sing_lower`/`sing_upper` (DD Lemma 2.50: a bordism preserves singular endpoints) come
from totality (`exists_rel_left`) and bimonotonicity. `SingMap.rel` is DD's relation in
"separation" form: a singular `a` relates to `f a` only, a regular `a` to every `b` with
`f s ≼ b` for singular `s ≺ a` and `b ≼ f s` for singular `a ≺ s`. With no case split on
endpoints, it covers closed and half-open trusses: `reg_exists` takes the frame-largest singular
`s₀` with `f s₀ ≺ b` and its frame successor, or else the frame-least element, which is regular
by the lower endpoint condition. The planned route through `Coord` and `classify` was not needed.

### 3.3 Terminality: the universal coarsening of a labelled tower (CN6)

**Reference.** TN `RecursiveNorm.lean:308`:

```lean
theorem towerNormalise_universal :
    ∀ (D : LabObj m (Tower P m) C) (R : (⟨T, L⟩ : LabObj m (Tower P m) C) ⟶ D),
      IsCoarsening R.1 → ∃! H : D ⟶ (towerNormalise P m T L).1,
        IsCoarsening H.1 ∧ R ≫ H = (towerNormalise P m T L).2
```

in the context `P : FPoset.{u}`, `m : ℕ`, `C : Type v`, `[Category.{v} C]`, `T : Tower P m`
(fibrewise-open towers over a finite poset), `L : Tot T ⥤ C`. Here `IsCoarsening` (`Context.lean:129`)
is: the total map is an `IsPosetCoarsening` (surjective, open, zigzag-connected arrow fibres) and
the dimension signature does not decrease; morphisms of `LabObj` satisfy the strict equation
`A.label = posetFunctor (totMap q) ⋙ B.label`. The proof goes through the top-stage reflection
`lam_isNormalising_iff` (TN `TopReflection.lean:576`), not the inductive characterization.

**Native specification** (PLAN §4C 3.2, B3).

```lean
/-- A labelled coarsening of labelled towers over the same base: levelwise surjective regular
bundle maps over the previous level, identity on the base, with `L = q ⋙ L'` strictly. -/
structure LCoarsening (A D : LTower n B C) where ...
def LCoarsening.comp ...
/-- The normal form and its universal property. -/
noncomputable def normalize (A : LTower n B C) : Σ N : LTower n B C, LCoarsening A N
theorem normalize_terminal (A : LTower n B C) (D : LTower n B C) (r : LCoarsening A D) :
    ∃! h : LCoarsening D (normalize A).1, r.comp h = (normalize A).2
```

with `C : Type u₁`, `[Category.{v₁} C]` (independent universes; W fixes `v₁ = u₁` so that the
label category of the recursion stays in one universe; ours must lift through `LBord` explicitly,
W1 decision 3) and `B` a finite poset.

**Comparison.** (1) *Direction*: both are terminal among **outgoing** coarsenings (`r ≫ h = q`).
HRV normalisation is the least **incoming** degeneracy; comparing the two orders is B3's first
task, not a corollary. In dimension 1 this is done natively (`Diagram.Theory.Normalize.Relative.Direction`): both
families are parameterised by the admissible retained sets, and the correspondence reverses
arrows, so the terminal coarsening and the least degeneracy retain the same least set (ZZ7). (2) *Coarsening notion*: W defines coarsenings abstractly through
`TrussLike` (poset coarsening plus dimension signature); the native definition is truss-theoretic
(DD Term 2.214, roadmap §3.1). Their agreement on towers is a lemma to prove (W's Prop 2.17,
`isCoarsening_iff_surjective_regular`, is its one-level case). (3) *Scope*: W is fibrewise open
only; the native target starts there and later adds closed and mixed trusses (B5). (4) *Normality*:
W's `IsNormal` is terminality of the identity; DD's Def 5.3 is "every label-preserving coarsening is
an identity". For strict labels these coincide once confluence (DD Prop 5.69, or terminality) is
known, which is why CN8 is `[≈]`. (5) *Labels*: both strict. Iso-invariant normality (HRV) is
a separate predicate (ZZ9).

## 4. W1 interface decisions and audit

These decisions fix the native interfaces of `fct/FCT/Truss/` (PLAN §5.2 W1). Each one is also
recorded in the relevant module docstring.

1. **Face order as the instance, frame order as data.** The carrier's `PartialOrder` is the face
   order, so labels are plain functors `T ⥤ C` and total posets are ordinary posets. The frame
   order is a `LinearOrder` field, never an instance. Proofs that need it as an instance use the
   synonym `OneTrussStr.Fr`. This avoids W's `FrameOrder` synonym on the carrier itself.
2. **Strict dimension condition.** `dim_of_lt` makes explicit what DD Def 2.9 leaves implicit
   (IV1). `Fin 2` with `0` singular matches W's Chapter-2 library and avoids a custom inductive.
3. **Universes and objects.** Intrinsic 1-trusses and bundles are universe polymorphic
   (`Type u`). *W2.1 ruling:* the objects of `TBord.{u}` are **all** 1-trusses with carrier in
   `Type u`, with `Category.{u}`. The coordinate skeleton is a theorem (`TBord.isoCoord`, via the
   classification), not the definition. Labels are `C : Type u₁` with `[Category.{v₁} C]`.
   `Tower n B : Type (u+1)` for `B : PartOrd.{u}`. `Bundle.toFunctor`/`ofFunctor` put the base,
   the total poset and the fibres in one universe.
4. **Variance.** Bordisms are contravariant in the source and covariant in the target face order
   (`IsBordism.mono`). In the collage `inl a ≤ inr b ↔ R a b`, so arrows run from the source
   fibre to the target fibre and from generic to special. Dualities use `OrderDual`
   (`OneTrussStr.dual`) and must be written out where used (PLAN §2.2).
5. **Label strictness.** Labelled bordisms and towers carry strict equalities of functors
   (`LBordism.inl_comp`, `inr_comp`). Labelled coarsenings will require `L = q ⋙ L'`. Iso-level
   comparisons are separate predicates (B4).
6. **Explicit boundary data.** A bordism's boundary is its source and target 1-truss structures
   `X`, `Y`, which are explicit arguments. A labelled bordism's boundary labels `L`, `L'` are type
   indices, not fields, so composition can only glue equal boundaries. Endpoint data of 1-trusses
   (`end₋`, `end₊`, endpoint types) will be derived from the frame order, not stored.
7. **Bundles in total-poset form; towers by upper truncation.** `Bundle B E` follows DD Def 2.54
   with fibres as subtypes. *W2.1 ruling, done:* the functor form is a theorem (BU2, BU3,
   `FCT.Truss.BundleFunctor`), not the definition, so that
   concordances and bundle maps stay distinct types. `Tower (n+1) B` is a bundle over `B` followed
   by a tower over its total poset, which needs neither mutual recursion nor W's package trick.
8. **Decidability and stored maps.** All `IsBordism` fields are first-order over finite carriers,
   so `decide` checks small examples on `Coord`. The predicate uses `∃`/`∀` pairs instead of
   `∃!`. *W2.1 ruling:* the structure `Bordism` stores the singular map `sing` and the regular map
   `reg` as data, with `rel_sing`, `rel_reg`. `Bordism.ext` (from `rel`) and `Bordism.ext_sing`
   (from `sing`, DD 2.51) are separate lemmas. `Bordism.ofIsBordism` chooses the maps when only
   the predicate is known.
9. **Module system.** All files are Lean modules with `@[expose] public section`, so downstream
   `decide` and `rfl` can unfold the definitions (docs/Conventions.md §2).

**Examples supplied for consumers** (all checked): the trivial open and closed 1-trusses and their
duality; `𝕋(3,1)`'s two strict face relations; a regular non-singular and a singular non-regular
map; the bordism of a point appearing `𝕋(1,1) ⇸ 𝕋(3,1)`, with its four-element total poset; no
bordism `𝕋(3,1) ⇸ 𝕋(1,1)`; two points merging `𝕋(5,1) ⇸ 𝕋(3,1)`; a functional but non-bimonotone
swap; the labelled identity bordism of `𝕋(1,1)` in the walking arrow with nonidentity regular
slice `0 ⟶ 1`, and the absence of its reverse; the collage of a coordinate bordism as a bundle over
the two-element chain; `openBordism` of the empty map `Fin 0 → Fin 1` and of `Fin 2 → Fin 1`; towers `pointAppearsTower` and the labelled `regularStepTower` over `Fin 2`.

**Import audit.** `fct/FCT/Truss/*.lean` import only `FCT.Truss.*` and Mathlib
(`Order.Cover`, `Order.SuccPred.Nat`, `Order.Atoms.Finite`, `Data.Fintype.{EquivFin,Card,Sum}`,
`Data.Finset.Sort`, `Order.Hom.Set`, `Order.Category.PartOrd`,
`CategoryTheory.{Category.Preorder,EqToHom,Opposites,Category.ULift}`), except that
`TopReflection.lean` imports this repository's Mathlib-only `Diagram.Theory.Reflection`. No W, H or Q module, toolchain or module
graph is used. `scripts/check-imports.py` and `scripts/Audit.lean` (import closure) pass.

**Axiom audit.** `lake env lean --run ../scripts/Audit.lean --roots FCT --modules FCT --pending
../scripts/module-system-pending.txt --ns FCT` reports 23 modules and 1789 declarations within
`propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or `axiom`.
