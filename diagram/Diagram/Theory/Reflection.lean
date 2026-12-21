module

public import Mathlib.Order.GaloisConnection.Basic

/-!
# The order-theoretic core of top reflection and the successor theorem

Wei's Transfer chapter normalises a labelled `(m+1)`-tower `A = (T, L)` through two outgoing
categories of one fixed source: `P = OutCoarse(T, L)`, the coarsenings out of `A`, and
`Q = OutCoarse(T_(≤m), χ*L)`, the coarsenings of the lower tower labelled by the classifier of
the fixed-base normal form of the top bundle.  Prop. 2.44 (`TopReflection.reflection`,
`lam_comp_phi`) constructs `Φ : P → Q` and `Λ : Q → P` with `Φ ⊣ Λ` and `Φ ∘ Λ = id`.  Thm. 2.45
(`SuccNormalising.succ_isNormalising_iff`) characterises the normalising (terminal) coarsenings.
`docs/ReferenceResults.md` row `CN6`.  This file depends only on Mathlib, so the `diagram`
normaliser (N2) can instantiate it.

Outgoing coarsenings are epimorphisms out of a fixed source, so both categories are thin and
it suffices to work with preorders.  Neither side needs to be antisymmetric: outgoing
coarsenings with isomorphic targets are equivalent, not equal.  `R ≤ R'` means that `R'` factors
through `R` (`R'` is coarser), and *normalising* means `IsTop`.  In this language Prop. 2.44 is a
`GaloisInsertion Φ Λ`, and this file proves everything that follows from it.

* `Reflection.isTop_iff`: **the successor theorem, relative form.**  `R` is terminal iff
  `Φ R` is terminal and `Λ (Φ R) ≤ R`.  In the concrete theory, `Φ R` is the lower component of
  `R` relabelled by the target's classifier, and `Λ (Φ R) ≤ R` says that the top component of
  `R` is the fixed-base normal form (one-bundle uniqueness, Construction 2.41).  These are the
  two clauses of Thm. 2.45.
* `Reflection.isTop_u_iff`: `Λ` preserves and reflects terminal objects
  (`lam_isNormalising_iff`).
* `Reflection.isTop_u_l_of_isTop`, `Reflection.exists_isTop_iff`: a terminal
  coarsening of `A` exists iff one of the lower tower does, and then `Λ` of the lower one is
  terminal.  This is the recursion step of `towerNormalise` (Construction 2.48).

The construction of `Φ` and `Λ` for native towers (Lemmas 2.41–2.43: fixed-base normalisation,
its compatibility with lower coarsenings, and lifting) is the concrete part of W2.2 and is not in
this file.  Any implementation, native or N2's, that supplies the Galois insertion gets the
theorems below.
-/

@[expose] public section

namespace Diagram.Theory

universe u v

variable {P : Type u} [Preorder P] {Q : Type v} [Preorder Q] {Φ : P → Q} {Λ : Q → P}

namespace Reflection

/-- **`Λ` preserves and reflects terminal objects.** -/
theorem isTop_u_iff (gi : GaloisInsertion Φ Λ) {J : Q} : IsTop (Λ J) ↔ IsTop J := by
  constructor
  · intro h J'
    calc J' ≤ Φ (Λ J') := gi.le_l_u J'
      _ ≤ Φ (Λ J) := gi.gc.monotone_l (h _)
      _ ≤ J := gi.gc.l_u_le J
  · intro h R
    exact gi.gc.le_u (gi.gc.monotone_l le_rfl |>.trans (h _))

/-- **The successor theorem, relative form (Thm. 2.45).**  An outgoing coarsening is terminal iff
its lower component is terminal and its top component is the fixed-base normal form, that is,
`Λ (Φ R) ≤ R`. -/
theorem isTop_iff (gi : GaloisInsertion Φ Λ) {R : P} :
    IsTop R ↔ IsTop (Φ R) ∧ Λ (Φ R) ≤ R := by
  constructor
  · intro h
    refine ⟨fun J => ?_, h _⟩
    calc J ≤ Φ (Λ J) := gi.le_l_u J
      _ ≤ Φ R := gi.gc.monotone_l (h _)
  · rintro ⟨h, hR⟩ R'
    exact (gi.gc.le_u (h _)).trans hR

/-- The unit: every outgoing coarsening factors into `Λ (Φ R)`. -/
theorem le_u_l (gi : GaloisInsertion Φ Λ) (R : P) : R ≤ Λ (Φ R) := gi.gc.le_u_l R

/-- Terminal coarsenings are fixed by the reflection up to equivalence. -/
theorem isTop_u_l_of_isTop (gi : GaloisInsertion Φ Λ) {R : P} (h : IsTop R) :
    IsTop (Λ (Φ R)) :=
  (isTop_u_iff gi).2 ((isTop_iff gi).1 h).1

/-- **Recursion step (Construction 2.48).**  The source has a terminal outgoing coarsening iff
the lower tower does; `Λ` turns a terminal lower coarsening into a terminal one. -/
theorem exists_isTop_iff (gi : GaloisInsertion Φ Λ) :
    (∃ R : P, IsTop R) ↔ ∃ J : Q, IsTop J :=
  ⟨fun ⟨R, h⟩ => ⟨Φ R, ((isTop_iff gi).1 h).1⟩, fun ⟨J, h⟩ => ⟨Λ J, (isTop_u_iff gi).2 h⟩⟩

end Reflection

/-! ### Check: collapsing a two-element chain -/

section Checks

/-- The insertion `Bool → Unit` with `Λ () = true`: the only terminal element of `Bool` is
`Λ ()`. -/
example : IsTop true ∧ ¬ IsTop false := by
  let gi : GaloisInsertion (fun _ : Bool => ()) (fun _ : Unit => true) :=
    GaloisConnection.toGaloisInsertion (fun _ _ => ⟨fun _ => le_top, fun _ => le_rfl⟩)
      (fun _ => le_rfl)
  refine ⟨(Reflection.isTop_u_iff gi (J := ())).2 (fun _ => le_rfl), fun h => ?_⟩
  have h' : true ≤ false := ((Reflection.isTop_iff gi).1 h).2
  exact absurd h' (by decide)

end Checks

end Diagram.Theory
