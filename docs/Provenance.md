# Provenance log

PLAN §5.2 W0 asks for a provenance log of algorithms, borrowed ideas and any small borrowed
snippets, with file, revision, author, license, notices and modifications. This file covers the
`fct/FCT/Truss/` development. Other packets append their own sections.

**Summary.** No code has been copied from any reference. The entries below are ideas, definitions
or proof strategies that the native development uses, each with its origin. Mathematical
statements taken from papers are cited in the module docstrings and in
[ReferenceResults.md](ReferenceResults.md). They are not listed again here unless a specific
encoding was adopted.

## Sources

| Key | Source | Revision | Author | License and notices |
|---|---|---|---|---|
| W | `repos/wei-yuhang_truss-transfer-thesis` | `106bcab5c7eba63d68841b544ff98fa750b6edeb` | Yuhang Wei | Apache-2.0 (`LICENSE` in the repository; no `NOTICE` file at this revision). The repository depends on qinz1yang/differential-geometry (Q) at `788efe97894474c032de6dfb1289d515f613d15a`, whose license has not been checked. Nothing from Q is used here. |
| H | `repos/homotopy-io_homotopy-rs` | `c51f0cd7` | homotopy.io contributors | BSD-3-Clause. Not used by this development. |
| DD | Dorn–Douglas, arXiv:2112.14700 | arXiv source in `papers/2112.14700/` | C. Dorn, C. L. Douglas | Paper. Cited, not copied. |
| HRV | Heidemann–Reutter–Vicary, arXiv:2205.08952 | arXiv source | C. Heidemann, D. Reutter, J. Vicary | Paper. Cited, not copied. |

## Entries

| ID | Native location | Origin | What was used | Modifications |
|---|---|---|---|---|
| P1 | `FCT.Truss.OneTrussStr.dim_of_lt` (Interval.lean) | W `Truss/OneTruss/Defs.lean:63` (`dim_strict_mono`), `CandidateDef.lean:102`; DD Def 2.9 | The observation that DD's dimension map must be *strictly* monotone (discrete preimages) and that this should be an explicit axiom. | Stated as `a < b → dim a = 1 ∧ dim b = 0` on `Fin 2`, not as strict monotonicity into an inductive `Dim1`. |
| P2 | `FCT.Truss.Coord` (Interval.lean) | DD Term 2.22; W `OneTruss/StdOneTrussInstance.lean` (`Zigzag d0 n := Fin (n+1)`), W `Transfer/Geometry/OneTruss.lean:56` (`⟨len, eps⟩`) | A coordinate model parametrized by size and initial dimension, with dimension by parity. | Own encoding: a structure wrapping `Fin n` (not a semireducible synonym), `n` elements rather than `len + 1`, face order `a = b ∨ (a regular ∧ adjacent)`, `[NeZero n]`. The roadmap draft `docs/roadmap-drafts/Trusses` fixed the same parametrization independently of W. |
| P3 | `FCT.Truss.LBordism.crossLabel_comp_crossLabel_eq`, `LBordism.comp` (LabelledComposition.lean; ReferenceResults LB3; the W2.1 ruling permits W's walk-based route with this entry) | W `Truss/LabeledBordism/Comp.lean:213` (`crossLbl_well_defined_reg_sing`, `crossLbl_step`, `crossLbl_walk`) | Proof strategy, adopted: the set of middle witnesses is a frame interval and the composite cross label is constant along face-adjacent steps. DD's own route is truss induction (Lemma 2.135); it was not used. | No code copied. Adapted: convexity is proved separately for rows and columns of a single bordism (`IsBordism.rel_of_fLE_of_fLE`, `rel_of_fLE_of_fLE'`, one bimonotonicity step against an element related to the middle one, using totality) instead of for the witness set; the walk is a downward `WellFoundedGT` induction on the frame synonym `Fr` toward a fixed witness, not an explicit walk; no case split on dimensions (W's main lemma is stated for a regular source and a singular target). The composite label is defined by cases on the collage with a `Classical.choose` witness, and equality of labelled bordisms is reduced to cross labels (`LBordism.ext`). |
| P4 | `FCT.Truss.Collage`, `LBordism.crossLabel` (Bordism.lean) | DD Def 2.132 (`Tot R` over `[1]`); W `Truss/Bordism/Covering.lean` (`TotalPoset B` on `Sum T S`), `LabeledBordism/Comp.lean` (`crossLbl`) | Total poset of a bordism on the sum type; the cross label of a related pair. | Own definitions: order defined by pattern matching, `inl`/`inr` inclusions as `OrderHom`s, strict equalities stated with `Monotone.functor`. The name *collage* is the standard profunctor term. |
| P5 | `FCT.Truss.Tower` (Tower.lean) | DD Def 2.190 (upper truncation) | Defining towers top-down, bundle first, avoiding W's single-recursion package `nTowerPkg` (W `Truss/NTruss/Tower.lean`). | Not borrowed from W. W's package trick is recorded here only because it is the alternative we chose against (ReferenceResults TW1). |
| P6 | `FCT.Truss.OneTrussStr.classify` (IntervalClassification.lean) | W `Truss/OneTruss/TrussIso.lean` (`trussEquiv` by sorting the frame order, `dim_eq_zigzag_proof` by parity) | Overall strategy: sort the frame order, then prove dimensions alternate. This is the evident route; we record it because W uses the same one. | Independent proof from Mathlib `Fintype.orderIsoFinOfCardEq`, `apply_covBy_apply_iff` and `OrderIso.subsingleton_of_wellFoundedLT`; adds uniqueness of the isomorphism. |
| P8 | `FCT.Truss.Coord.openRel`, `lo`, `hi` (OpenBordism.lean) | DD Lemma 2.51, proof (`pq.tex:2850–2860`); compare W `Bordism/Classification.lean` `relFromSingularExact` and TG `OpenBordism.lean` (`loNat ≤ idx y ≤ hiNat`) | The explicit relation of a singular map: a regular element relates to the frame interval between the images of its singular neighbours. | Own encoding on positions with `f` extended by `0` (`extMap`); the bimonotonicity argument via `hi_le_lo` is ours. W's TG uses a similar uniform ℕ-interval formula, which we note but did not consult for the proof. |
| P7 | `IsBordism` field split (Bordism.lean) | DD Def 2.40, Rmk 2.41 | Bifunctionality as existence and uniqueness clauses. | Own choice, to keep every field decidable on finite carriers. |
| P9 | `FCT.Truss.IsBordism.eq_of_sing`, `le_of_sing`, `dim_eq_zero_of_rel` (Determination.lean) | DD Lemma 2.51 (uniqueness); B0's `Diagram.Theory.Comparison.eq_bordOfSing` (this repository, `diagram/`); W `Bordism/Classification.lean:957` (`bordism_determined_by_singular`) | B0's theorem fixed the target statement for the open case. Its proof shows a bordism equals the explicit formula. | Own formula-free proof that two bordisms agreeing on singular rows coincide, for all 1-trusses. It uses frame covers from `Fr` and ends each case in bimonotonicity. W's 500-line proof was not consulted. |
| P10 | `FCT.Truss.Bundle.arrow_comp`, `toFunctor`, `ofFunctor` (BundleFunctor.lean) | DD Constr 2.68–2.69, Obs 2.74 (asserted without proof); W `Bundle/TotalSpaceIso.lean` | Totalization as `Σ x, F x` with `(x, a) ≤ (y, b)` iff `x ≤ y` and `F(x ≤ y)` relates `a` to `b`. This is DD's construction. | Functoriality of the classifying functor via singular determination (`le_of_sing`) is ours. W's file was not consulted. |
| P11 | `FCT.Truss.IsIdLabelled`, `OneTrussStr.NonTriv`, `OneTrussStr.Hom.IsNormalising` (LabelledCoarsening.lean) | W `Transfer/Normalisation/NonTriv.lean` (`IsIdLabelled`, `NonTriv`), `Normalisation/Terminality.lean:58` (`IsNormalising`) | Statements only: an arrow is identity-labelled when `∃ e : L.obj a = L.obj b, L.map _ = eqToHom e`; terminality quantifies over targets in the source's universe. | Own encoding: `NonTriv` is a `Set` of singular elements (all incoming face arrows, not the two of an open truss), `IsNormalising` asks for `∃!` factorisations through regular surjective maps with strict labels. Proofs (fibre lemma by frame induction, descent via unique strict lifts, the representative 1-truss `RetQuot`) were not taken from W. |

No algorithm from H is used. No snippet from W, H or Q appears in this repository's `fct/FCT/Truss/`
sources.
