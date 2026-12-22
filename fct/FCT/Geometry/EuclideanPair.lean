module

public import FCT.Geometry.MarkedPair

/-!
# Marked pairs in real vector spaces

The vocabulary of `FCT.Geometry.MarkedPair` (Wei's Definition 3.11) for subsets of a real vector
space rather than of an order-complex realisation, as in W's `StandardPairs` (statements only).
PL maps are Tau Ceti `IsPLOn`.

* `IsPLMap φ`: a map of subsets that agrees with an ambient map PL on the domain.
* `IsPLEquiv φ`: a homeomorphism of subsets that is PL both ways (W: `PiecewiseAffineOn` both
  ways); closed under `refl`, `symm` and `trans`.
* `PLPairEquiv X A Y B` (W `PLPairEquiv`): a bi-PL homeomorphism `X ≃ₜ Y` carrying `A` onto `B`;
  `PLPairEquiv.symm`.
* `EChartAt`, `ELocallyFlatAt`, `EProperFlatCharts` (W `ChartAt`, `LocallyFlatAt`,
  `ProperFlatCharts`).
* `IsPLChart.trans_isPLEquiv`: a PL chart of a subset of a realisation followed by a bi-PL
  homeomorphism is a PL chart.
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-! ### PL maps and homeomorphisms of subsets -/

/-- A map of subsets is **PL**: it agrees with an ambient map that is PL on the domain. -/
def IsPLMap {S : Set E} {Z : Set F} (φ : S → Z) : Prop :=
  ∃ f : E → F, TauCeti.IsPLOn f S ∧ ∀ x : S, f x = φ x

/-- A **bi-PL homeomorphism** of subsets: PL in both directions. -/
structure IsPLEquiv {S : Set E} {Z : Set F} (φ : S ≃ₜ Z) : Prop where
  pl : IsPLMap φ
  pl_symm : IsPLMap φ.symm

lemma IsPLMap.comp {S : Set E} {Z : Set F} {Y : Set G} {φ : S → Z} {ψ : Z → Y}
    (hψ : IsPLMap ψ) (hφ : IsPLMap φ) : IsPLMap (ψ ∘ φ) := by
  obtain ⟨f, hf, hfφ⟩ := hφ
  obtain ⟨g, hg, hgψ⟩ := hψ
  refine ⟨g ∘ f, hg.comp hf fun x hx => ?_, fun x => ?_⟩
  · rw [mem_preimage, hfφ ⟨x, hx⟩]; exact (φ ⟨x, hx⟩).2
  · simp only [Function.comp_apply, hfφ x, hgψ (φ x)]

lemma IsPLEquiv.refl (S : Set E) : IsPLEquiv (Homeomorph.refl S) :=
  ⟨⟨id, TauCeti.isPLOn_id _, fun _ => rfl⟩, ⟨id, TauCeti.isPLOn_id _, fun _ => rfl⟩⟩

lemma IsPLEquiv.symm {S : Set E} {Z : Set F} {φ : S ≃ₜ Z} (h : IsPLEquiv φ) :
    IsPLEquiv φ.symm :=
  ⟨h.2, h.1⟩

lemma IsPLEquiv.trans {S : Set E} {Z : Set F} {Y : Set G} {φ : S ≃ₜ Z} {ψ : Z ≃ₜ Y}
    (hφ : IsPLEquiv φ) (hψ : IsPLEquiv ψ) : IsPLEquiv (φ.trans ψ) :=
  ⟨hψ.1.comp hφ.1, hφ.2.comp hψ.2⟩

/-- **PL pair equivalence** (W `PLPairEquiv`): a bi-PL homeomorphism `X ≃ₜ Y` carrying `A` onto
`B`. -/
def PLPairEquiv (X A : Set E) (Y B : Set F) : Prop :=
  ∃ h : X ≃ₜ Y, IsPLEquiv h ∧ ∀ x : X, (x : E) ∈ A ↔ (h x : F) ∈ B

lemma PLPairEquiv.symm {X A : Set E} {Y B : Set F} (h : PLPairEquiv X A Y B) :
    PLPairEquiv Y B X A := by
  obtain ⟨e, he, hm⟩ := h
  exact ⟨e.symm, he.symm, fun y => by simpa only [Homeomorph.apply_symm_apply] using (hm (e.symm y)).symm⟩

/-! ### Charts of marked pairs -/

/-- A **chart of the pair `(X, A)` at `p` onto the model `Z ⊆ ℝʳ`** with marked plane `ℝˢ`
(W `ChartAt`): an open `U ∋ p` and a bi-PL homeomorphism `X ∩ U ≃ₜ Z` sending `p` to `0` and `A`
exactly onto `coordinatePlane r s`. -/
def EChartAt (X A : Set E) (p : E) {r : ℕ} (Z : Set (Fin r → ℝ)) (s : ℕ) : Prop :=
  ∃ U : Set E, IsOpen U ∧ ∃ hp : p ∈ X ∩ U, ∃ φ : ↥(X ∩ U) ≃ₜ Z,
    IsPLEquiv φ ∧ (φ ⟨p, hp⟩ : Fin r → ℝ) = 0 ∧
      ∀ x : ↥(X ∩ U), (x : E) ∈ A ↔ (φ x : Fin r → ℝ) ∈ coordinatePlane r s

/-- **Local flatness** of `A` in `X` at `p` in dimensions `(r, s)` (W `LocallyFlatAt`). -/
def ELocallyFlatAt (X A : Set E) (p : E) (r s : ℕ) : Prop := EChartAt X A p (openDisk r) s

/-- **Proper flat charts** (Definition 3.11, W `ProperFlatCharts`): `A ⊆ X` with boundary
`∂A = A ∩ ∂X`, flat charts at the interior points of `A` and half-cube charts at `∂A`, in
dimensions `s < r`. -/
def EProperFlatCharts (X A bX bA : Set E) (r s : ℕ) : Prop :=
  s < r ∧ A ⊆ X ∧ A ∩ bX = bA ∧ (bA.Nonempty → 0 < s) ∧
    (∀ p ∈ A \ bA, ELocallyFlatAt X A p r s) ∧ (∀ p ∈ bA, EChartAt X A p (halfDisk r) s)

/-! ### Charts of realisations followed by bi-PL homeomorphisms -/

variable {P : Type*} [PartialOrder P]

/-- A PL chart of a subset of a realisation, followed by a bi-PL homeomorphism of its image, is a
PL chart. -/
theorem IsPLChart.trans_isPLEquiv {S : Set (OrdReal P)} {Z : Set E} {Z' : Set F}
    {φ : S ≃ₜ Z} (hφ : IsPLChart S Z φ) {h : Z ≃ₜ Z'} (hh : IsPLEquiv h) :
    IsPLChart S Z' (φ.trans h) := by
  obtain ⟨⟨f, hf, hfφ⟩, ⟨k, hk, hkφ⟩⟩ := hφ
  obtain ⟨⟨g, hg, hgh⟩, ⟨l, hl, hlh⟩⟩ := hh
  refine ⟨⟨g ∘ f, hg.comp hf ?_, fun x => ?_⟩, ⟨k ∘ l, hk.comp hl fun y hy => ?_, fun y => ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hfφ ⟨x, hx⟩]; exact (φ ⟨x, hx⟩).2
  · simp only [Function.comp_apply, hfφ x, Homeomorph.trans_apply]
    exact hgh (φ x)
  · rw [mem_preimage, hlh ⟨y, hy⟩]; exact (h.symm ⟨y, hy⟩).2
  · simp only [Function.comp_apply, hlh y, Homeomorph.symm_trans_apply]
    exact hkφ (h.symm y)

end FCT.Geometry
