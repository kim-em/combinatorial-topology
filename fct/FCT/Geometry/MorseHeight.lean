module

public import FCT.Geometry.EuclideanPair
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# PL height functions, Morse indices and height reversal (Wei's thesis Thm 6.26, partial)

The local models of PL height functions on a subset `M` of a real vector space (W
`CollarHeight`, B.3; statements only), and the reversal step of Wei's index lower bound.

* `HasHeightModel B f p model`: near `p`, off `B`, a bi-PL chart onto an open subset of `ℝᵐ`
  takes `p` to `0` and `f` to `f p + model` (W `HasHeightModel`).
* `StronglyRegular` (the model is the last coordinate), `morseHeight index`
  (`∑ ∓ |xᵢ|`, `index` negative terms), `Nondegenerate`, `Critical`, `IsMorse`,
  `criticalPointsOfIndex` (W `StronglyRegular`, `morseHeight`, `Nondegenerate`, `Critical`,
  `IsMorse`, `Movie.criticalPointsOfIndex`).
* `reverseHeight f = 1 - f` (W `reverseHeight`): `critical_reverse_iff`, and
  **`criticalPointsOfIndex_reverse`**: the critical points of index `m - i` of `1 - f` are those
  of index `i` of `f` (W `Movie.criticalPointsOfIndex_reverse`).
* **`index_bound_of_reverse`**, the reversal step of Thm 6.26 (W `Movie.index_two_bound_of_reverse`,
  `m = 3`, `i = 2`): a lower bound on the index-`(m - i)` critical points of the reversed height is
  one on the index-`i` critical points of the height.

W states the bound for PL movies (Def 5.14, `PLMovie.Movie`) with the index-one bound assumed for
every reverse movie; here it is stated for a single height function and its reverse.  The
index-one bound itself is the open part of Thm 6.26.

Row GE23 of `docs/ReferenceResults.md`.
-/

@[expose] public section

open Set Topology

namespace FCT.Geometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A **local height model** (W `HasHeightModel`): an open `U ∋ p` whose points of `M` avoid `B`,
and a bi-PL chart of `M ∩ U` onto an open subset of `ℝᵐ` taking `p` to `0`, in which
`f = f p + model`. -/
def HasHeightModel (B : Set V) {M : Set V} (f : M → ℝ) (p : M) {m : ℕ}
    (model : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ U : Set V, IsOpen U ∧ Disjoint (M ∩ U) B ∧ ∃ hp : (p : V) ∈ M ∩ U,
    ∃ Y : Set (Fin m → ℝ), IsOpen Y ∧ ∃ e : ↥(M ∩ U) ≃ₜ Y, IsPLEquiv e ∧
      (e ⟨p, hp⟩ : Fin m → ℝ) = 0 ∧ ∀ x : ↥(M ∩ U), f ⟨x, x.2.1⟩ = f p + model (e x)

/-- **Strongly regular** (W `StronglyRegular`): the height is the last coordinate of a chart. -/
def StronglyRegular (B : Set V) {M : Set V} (m : ℕ) (f : M → ℝ) (p : M) : Prop :=
  ∃ hm : 0 < m, HasHeightModel B f p fun x : Fin m → ℝ => x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩

/-- The **Morse model** of index `index` (W `morseHeight`): `∑ᵢ ∓ |xᵢ|`, the first `index` signs
negative. -/
noncomputable def morseHeight {m : ℕ} (index : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, if i.val < index then -|x i| else |x i|

/-- A **nondegenerate** critical point of index `index` (W `Nondegenerate`). -/
def Nondegenerate (B : Set V) {M : Set V} (m index : ℕ) (f : M → ℝ) (p : M) : Prop :=
  0 < m ∧ index ≤ m ∧ HasHeightModel B f p (morseHeight (m := m) index)

/-- A **critical point** (W `Critical`): off `B` and not strongly regular. -/
def Critical (B : Set V) {M : Set V} (m : ℕ) (f : M → ℝ) (p : M) : Prop :=
  (p : V) ∉ B ∧ ¬ StronglyRegular B m f p

/-- A **PL Morse function** (W `IsMorse`): every critical point is nondegenerate. -/
def IsMorse (B : Set V) {M : Set V} (m : ℕ) (f : M → ℝ) : Prop :=
  ∀ p, Critical B m f p → ∃ index, Nondegenerate B m index f p

/-- The **critical points of index `i`** (W `Movie.criticalPointsOfIndex`). -/
def criticalPointsOfIndex (B : Set V) {M : Set V} (m : ℕ) (f : M → ℝ) (i : ℕ) : Set M :=
  {p | Critical B m f p ∧ Nondegenerate B m i f p}

/-- The **reversed height** `1 - f` (W `reverseHeight`). -/
def reverseHeight {M : Set V} (f : M → ℝ) (x : M) : ℝ := 1 - f x

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] in
@[simp] lemma reverseHeight_reverseHeight {M : Set V} (f : M → ℝ) :
    reverseHeight (reverseHeight f) = f :=
  funext fun _ => sub_sub_cancel 1 _

/-! ### Changing the model -/

lemma isPLOn_continuousLinearEquiv {m : ℕ} (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (s : Set (Fin m → ℝ)) : TauCeti.IsPLOn (⇑L) s :=
  TauCeti.isPLOn_continuousAffineMap ((L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).toContinuousAffineMap) s

variable {B M : Set V} {f : M → ℝ} {p : M} {m : ℕ}

lemma HasHeightModel.congr {model model' : (Fin m → ℝ) → ℝ} (h : HasHeightModel B f p model)
    (heq : ∀ y, model y = model' y) : HasHeightModel B f p model' := by
  obtain ⟨U, hU, hUB, hp, Y, hY, e, he, he0, hf⟩ := h
  exact ⟨U, hU, hUB, hp, Y, hY, e, he, he0, fun x => (hf x).trans (by rw [heq])⟩

/-- A linear change of chart coordinates changes the model by the inverse. -/
lemma HasHeightModel.comp_linear {model : (Fin m → ℝ) → ℝ} (h : HasHeightModel B f p model)
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) : HasHeightModel B f p (model ∘ L.symm) := by
  obtain ⟨U, hU, hUB, hp, Y, hY, e, he, he0, hf⟩ := h
  let Lh := L.toHomeomorph
  have hL : IsPLEquiv (Lh.image Y) :=
    ⟨⟨L, isPLOn_continuousLinearEquiv L _, fun _ => rfl⟩,
      ⟨L.symm, isPLOn_continuousLinearEquiv L.symm _,
      fun y => by
        obtain ⟨_, ⟨x, hx, rfl⟩⟩ := y
        change L.symm (L x) = ((Lh.image Y).symm ⟨Lh x, _⟩ : Fin m → ℝ)
        rw [show (⟨Lh x, _⟩ : ↥(Lh '' Y)) = Lh.image Y ⟨x, hx⟩ from rfl,
          Homeomorph.symm_apply_apply]
        exact L.symm_apply_apply x⟩⟩
  refine ⟨U, hU, hUB, hp, Lh '' Y, Lh.isOpenMap _ hY, e.trans (Lh.image Y), he.trans hL, ?_,
    fun x => ?_⟩
  · change L (e ⟨p, hp⟩ : Fin m → ℝ) = 0
    rw [he0, map_zero]
  · rw [hf x]
    change _ = f p + model (L.symm (L (e x : Fin m → ℝ)))
    rw [L.symm_apply_apply]

lemma HasHeightModel.reverse {model : (Fin m → ℝ) → ℝ} (h : HasHeightModel B f p model) :
    HasHeightModel B (reverseHeight f) p fun y => -model y := by
  obtain ⟨U, hU, hUB, hp, Y, hY, e, he, he0, hf⟩ := h
  refine ⟨U, hU, hUB, hp, Y, hY, e, he, he0, fun x => ?_⟩
  simp only [reverseHeight, hf x]
  ring

/-! ### Height reversal -/

lemma StronglyRegular.reverse (h : StronglyRegular B m f p) :
    StronglyRegular B m (reverseHeight f) p := by
  obtain ⟨hm, h⟩ := h
  refine ⟨hm, (h.reverse.comp_linear (ContinuousLinearEquiv.neg ℝ)).congr fun y => ?_⟩
  simp

lemma stronglyRegular_reverse_iff :
    StronglyRegular B m (reverseHeight f) p ↔ StronglyRegular B m f p :=
  ⟨fun h => by simpa using h.reverse, StronglyRegular.reverse⟩

/-- A critical point of `1 - f` is a critical point of `f` (W `critical_reverse_iff`). -/
lemma critical_reverse_iff : Critical B m (reverseHeight f) p ↔ Critical B m f p := by
  unfold Critical; rw [stronglyRegular_reverse_iff]

/-- Reversing the coordinates turns `-morseHeight i` into `morseHeight (m - i)`. -/
lemma neg_morseHeight_rev {i : ℕ} (hi : i ≤ m) (y : Fin m → ℝ) :
    -morseHeight i (fun k => y (Fin.rev k)) = morseHeight (m - i) y := by
  unfold morseHeight
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> first | omega | simp

/-- A nondegenerate point of index `i` of `f` is one of index `m - i` of `1 - f`
(W `nondegenerate_reverse`). -/
lemma Nondegenerate.reverse {i : ℕ} (h : Nondegenerate B m i f p) :
    Nondegenerate B m (m - i) (reverseHeight f) p := by
  obtain ⟨hm, hi, h⟩ := h
  let L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ Fin.revPerm).toContinuousLinearEquiv
  refine ⟨hm, Nat.sub_le m i, (h.reverse.comp_linear L).congr fun y => ?_⟩
  rw [Function.comp_apply, ← neg_morseHeight_rev hi y]
  rfl

/-- **Height reversal exchanges the indices `i` and `m - i`** (W
`Movie.criticalPointsOfIndex_reverse`). -/
theorem criticalPointsOfIndex_reverse {i : ℕ} (hi : i ≤ m) :
    criticalPointsOfIndex B m (reverseHeight f) (m - i) = criticalPointsOfIndex B m f i := by
  ext q
  simp only [criticalPointsOfIndex, mem_ofPred_eq, critical_reverse_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, Nondegenerate.reverse⟩
  have := h.reverse
  rwa [reverseHeight_reverseHeight, Nat.sub_sub_self hi] at this

/-- **The reversal step of Wei's Thm 6.26** (W `Movie.index_two_bound_of_reverse`, there for
`m = 3`, `i = 2`, with the bound assumed for every reverse movie): a lower bound on the critical
points of index `m - i` of `1 - f` bounds those of index `i` of `f`. -/
theorem index_bound_of_reverse {i k : ℕ} (hi : i ≤ m)
    (lower : k ≤ (criticalPointsOfIndex B m (reverseHeight f) (m - i)).ncard) :
    k ≤ (criticalPointsOfIndex B m f i).ncard := by
  rwa [criticalPointsOfIndex_reverse hi] at lower

/-- The case of Thm 6.26: an index-one bound for the reversed height of a `3`-manifold is an
index-two bound for the height. -/
theorem index_two_bound_of_reverse {k : ℕ}
    (lower : k ≤ (criticalPointsOfIndex B 3 (reverseHeight f) 1).ncard) :
    k ≤ (criticalPointsOfIndex B 3 f 2).ncard :=
  index_bound_of_reverse (i := 2) (by decide) lower

end FCT.Geometry
