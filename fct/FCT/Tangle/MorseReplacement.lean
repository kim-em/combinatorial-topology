module

public import FCT.Tangle.Replacement
public import FCT.Tangle.MorseTangle

/-!
# The Morse replacement conjecture (Wei's thesis Conj 6.4)

Wei's open problem (TT `MorseReplacement.lean`: `HasMorseReplacement`, `MorseDecompositionAt`,
`hasMorseReplacement_self`, `curve_morseDecompositionAt`; statements only): every relatively framed
singularity has a replacement, with the same boundary data on the collar and the sides, by a Morse
tangle, which may live on another tower with its own boundary identifications.  It is the
singularity step of the Morse decomposition of a framed manifold diagram, the combinatorial form of
the existence of Morse functions relative to the boundary.

* `RelativeFraming.HasMorseReplacement H` (W `HasMorseReplacement`): some tower `T'` of height
  `1 + n` with boundary data `P'` carries a replacement of `H` and is an `(m + 1)`-Morse tangle.
* `RelativeFraming.MorseDecompositionAt H` (W `MorseDecompositionAt`): if the framed tower is an
  `(m + 1)`-singularity, it has a Morse replacement.
* **`LSTower.MorseReplacement : Prop`**: the conjecture, `MorseDecompositionAt H` for every
  relatively framed tower over the point, with source and target pieces in a real normed space
  `E` and the collar in a real normed space `F`.
* `RelativeFraming.hasMorseReplacement_self` (W `hasMorseReplacement_self`): a Morse tangle is its
  own replacement.

W's curve case (`curve_morseDecompositionAt`, through `ReframingSlabs.one_two_morse`: every
`(1, 2)`-tangle is a Morse tangle) is not mirrored.

Row GE20 of `docs/ReferenceResults.md`.
-/

@[expose] public section

namespace FCT.Truss.LSTower

open Set CategoryTheory FCT.Geometry

variable {n m : ℕ} {D : Cat.{0, 0}} {K : Zig.Boundary n D} {a b : D}
  {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {T : LSTower pointPoset.{0} (1 + n) Bool}
  {N bN A B Dw : Set E} {Nc bNc A₀ W B₁ : Set F} {Mark₀ Mark₁ : Set E}
  {collar : CollarModel N bN A B Dw Nc bNc A₀ W B₁}
  {sides : ∀ e, (sideTower K a b e).NormalizedFramingOn m (select A B e) (select Mark₀ Mark₁ e)}
  {P : BoundaryData K a b T Dw} {M : Set F}

/-- A relative framing **has a Morse replacement** (W `HasMorseReplacement`): a replacement, on a
tower with its own boundary identifications, by an `(m + 1)`-Morse tangle.  The marking, the side
framings and the collar are fixed. -/
def RelativeFraming.HasMorseReplacement (H : RelativeFraming P collar sides M) : Prop :=
  ∃ (T' : LSTower pointPoset.{0} (1 + n) Bool) (P' : BoundaryData K a b T' Dw),
    Nonempty (Replacement H P') ∧ T'.MorseTangle (m + 1)

/-- **The Morse decomposition obligation at a relatively framed singularity** (W
`MorseDecompositionAt`). -/
def RelativeFraming.MorseDecompositionAt (H : RelativeFraming P collar sides M) : Prop :=
  T.IsSingularity (m + 1) → H.HasMorseReplacement

/-- **A Morse tangle is its own Morse replacement** (W `hasMorseReplacement_self`). -/
theorem RelativeFraming.hasMorseReplacement_self (H : RelativeFraming P collar sides M)
    (hm : T.MorseTangle (m + 1)) : H.HasMorseReplacement :=
  ⟨T, P, ⟨H⟩, hm⟩

theorem RelativeFraming.morseDecompositionAt_of_morseTangle (H : RelativeFraming P collar sides M)
    (hm : T.MorseTangle (m + 1)) : H.MorseDecompositionAt :=
  fun _ => H.hasMorseReplacement_self hm

/-- **Wei's thesis Conjecture 6.4, Morse replacement** (W `MorseDecompositionAt`, for every
relatively framed singularity): every relatively framed `(m + 1)`-singularity of height `1 + n`
over the point, with prescribed side towers from an iterated fixed-boundary category, has a
replacement by a Morse tangle with the same collar and side framings.  Open; the GE20 register
entry. -/
def MorseReplacement : Prop :=
  ∀ (n m : ℕ) (D : Cat.{0, 0}) (K : Zig.Boundary n D) (a b : D)
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : LSTower pointPoset.{0} (1 + n) Bool)
    (N bN A B Dw : Set E) (Nc bNc A₀ W B₁ : Set F) (Mark₀ Mark₁ : Set E)
    (collar : CollarModel N bN A B Dw Nc bNc A₀ W B₁)
    (sides : ∀ e, (sideTower K a b e).NormalizedFramingOn m (select A B e) (select Mark₀ Mark₁ e))
    (P : BoundaryData K a b T Dw) (M : Set F) (H : RelativeFraming P collar sides M),
    H.MorseDecompositionAt

end FCT.Truss.LSTower
