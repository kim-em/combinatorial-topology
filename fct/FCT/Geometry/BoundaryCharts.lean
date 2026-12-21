module

public import FCT.Geometry.BoundaryInterval
public import FCT.Geometry.CornerChart
public import FCT.Geometry.ProperTangle
public import FCT.Geometry.LocalFlatness

/-!
# Half-cube charts at the boundary of a compactified tangle

Wei's transfer thesis, Prop 3.34 (`compact_boundary_point`, `compact_proper_tangle`, statements
only); `docs/ReferenceResults.md` row GE10.  Let `A` be an `m`-tangle whose tower is fibrewise
open over a one-point base.  At a point `p` of the boundary `∂M` of the realised marked set, the
cell `z = leastVertex p` is new with marked retraction `x = retr z`.  Its closed lower interval is
`Iic x × (Fin k → Bool)` with `k ≥ 1` (`STower.exists_iicCube`).  The lower link of `incl x` with
its marks is a standard `(n − a, m − a)` pair by the link test (`isFlatMarked_iff_links`), and the
upper link of `z` is a PL sphere of dimension `d = a − k` (`completion_standardSpherePair`).  So
the corner charts of `chartAt_dualCell_of_corner` are half-cube charts in dimensions `(n, m)`
(`LSTower.hasBoundaryCharts`), and the realised marked set has proper flat charts in the closed
cube (`LSTower.properFlatCharts`).
-/

@[expose] public section

open Set FCT.Geometry FCT.Geometry.OrdReal

namespace FCT.Truss.LSTower

open STower STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ}

/-- **Half-cube charts at the boundary** of the realised marked set of an `m`-tangle whose tower is
fibrewise open over a one-point base (Wei `compact_boundary_point`). -/
theorem hasBoundaryCharts [Finite B] [Subsingleton B] {A : LSTower B n Bool} {m : ℕ}
    (ht : A.IsTangle m) (hT : A.tower.IsFibOpen) :
    A.tower.completion.HasBoundaryCharts (marked A.label) n m := by
  classical
  set c := A.tower.completion with hc
  set Q := marked A.label with hQ
  have := c.tower.finite_top
  let _ : Fintype c.top := Fintype.ofFinite _
  have := A.tower.finite_top
  let _ : Fintype A.top := Fintype.ofFinite _
  rintro p ⟨hpM, hpN⟩
  set z := leastVertex p with hzdef
  have hzQ : c.retr z ∈ Q := hpM
  have hzN : z ∉ range c.incl := hpN
  set x := c.retr z with hx
  obtain ⟨k, e, he, htop, hdim⟩ := A.tower.exists_iicCube hT z
  -- `z` is new, so `k ≥ 1`
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · refine (hzN ⟨x, ?_⟩).elim
      have h1 : e ⟨c.incl x, c.incl_retr_le z⟩ = e ⊤ := Prod.ext (Subtype.ext ((he _).trans
        (by rw [c.retr_incl]; exact ((he ⊤).symm)))) (Subsingleton.elim _ _)
      exact congrArg Subtype.val (e.injective h1)
    · exact ⟨j, rfl⟩
  -- the links
  have hlow := A.tower.isLowerSet_range_completion_incl hT
  obtain ⟨ham, hlink⟩ := (STower.isFlatMarked_iff_links A.tower hT (isUpperSet_marked A.label)).1
    ht.2 x hzQ
  set a := totalDim (c.tower.dimSig (c.incl x)) with ha
  have hup := completion_standardSpherePair A.tower z
  set d := totalDim (c.tower.dimSig z) with hd
  -- the lower link of `incl x`, read in `Iic x`
  let KA : Set (Iic x) := {w | (w : A.top) ∈ Q}
  let ι : Iio x ↪o c.top := OrderEmbedding.ofMapLEIff (fun w => c.incl w) fun w w' =>
    c.incl_le_iff.trans Iff.rfl
  let ι' : Iio x ↪o Iic x := OrderEmbedding.ofMapLEIff (fun w => ⟨w, w.2.le⟩) fun _ _ => Iff.rfl
  have hrι : range ι = Iio (c.incl x) := by
    ext w
    constructor
    · rintro ⟨w', rfl⟩
      exact lt_of_le_of_ne (c.incl.monotone w'.2.le) fun h => w'.2.ne (c.incl_injective h)
    · intro hw
      obtain ⟨w', rfl⟩ := hlow hw.le ⟨x, rfl⟩
      exact ⟨⟨w', lt_of_le_of_ne (c.incl_le_iff.1 hw.le) fun h => hw.ne (by rw [h])⟩, rfl⟩
  have hrι' : range ι' = Iio (⊤ : Iic x) := by
    ext w
    constructor
    · rintro ⟨w', rfl⟩
      exact w'.2
    · intro hw
      exact ⟨⟨w, hw⟩, rfl⟩
  have hKK : ι ⁻¹' (c.incl '' Q) = ι' ⁻¹' KA := by
    ext w
    refine ⟨fun ⟨w', hw', h⟩ => ?_, fun hw => ⟨w, hw, rfl⟩⟩
    have h' : w' = (w : A.top) := c.incl_injective h
    change (w : A.top) ∈ Q
    rw [← h']
    exact hw'
  have hlo := (standardSpherePair_spanned_range_iff ι ι' hKK).1 (by rw [hrι]; exact hlink)
  rw [hrι'] at hlo
  -- the corner charts
  have hch := chartAt_dualCell_of_corner j e htop (K := c.retr ⁻¹' Q) (KA := KA)
    (fun q hq => by
      change c.retr q ∈ Q ↔ ((e ⟨q, hq⟩).1 : A.top) ∈ Q
      rw [he])
    (show x ∈ Q from hzQ) (fun w w' h _ hw => isUpperSet_marked A.label h hw) hlo hup
    (show p ∈ dualCell z from rfl)
  have hm : m < n := ht.1.1
  have hdim' : d + (j + 1) = a := hdim
  refine ⟨by omega, ?_⟩
  have h1 : j + 1 + d + (n - a) = n := by omega
  have h2 : j + 1 + d + (m - a) = m := by omega
  rw [h1, h2] at hch
  exact hch

/-- **Proper flat charts of a compactified tangle** (the chart clause of Wei Prop 3.34,
`compact_proper_tangle`): for an `m`-tangle whose tower is fibrewise open over a one-point base,
the realised marked set `M` of the completion, with `∂M` its part in the new part, has proper flat
charts in the closed cube in dimensions `(n, m)`. -/
theorem properFlatCharts [Finite B] [Subsingleton B] {A : LSTower B n Bool} {m : ℕ}
    (ht : A.IsTangle m) (hT : A.tower.IsFibOpen) :
    ProperFlatCharts univ (A.tower.completion.extMarkedImage (marked A.label))
      A.tower.completion.newPart
      (A.tower.completion.extMarkedImage (marked A.label) ∩ A.tower.completion.newPart) n m :=
  properFlatCharts_of_hasBoundaryCharts ht hT (hasBoundaryCharts ht hT)

end FCT.Truss.LSTower
