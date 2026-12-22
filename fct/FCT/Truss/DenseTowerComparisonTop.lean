module

public import FCT.Truss.DenseTowerComparisonReflect

/-!
# Terminal coarsenings against diagram's normaliser, given realisation (B4, `wt/briefs/N-fct-tower.md`)

Consequences of `Corr.exists` and `Corr.le_iff`.  Corresponding tower coarsenings are unique
and invariant under factorisation equivalence.  An outgoing coarsening corresponding to
diagram's normaliser `TC.N` is terminal.  Conversely, once `TC.N` corresponds to *some* outgoing
coarsening, the terminal outgoing coarsenings are exactly those corresponding to `TC.N`.  At height
one every tower coarsening corresponds to an outgoing coarsening.

## Main declarations

* `Corr.toTC_zero`, `Corr.surj_zero`: at height one, `Out.toTC` corresponds, and every tower
  coarsening corresponds to an outgoing coarsening.
* `Corr.unique`, `Corr.of_equiv`.
* **`Corr.isTop_of_N`**: correspondence to `TC.N` makes an outgoing coarsening terminal.
* **`Corr.isTop_iff`**: if `TC.N` corresponds to some outgoing coarsening, then `R` is terminal
  iff it corresponds to `TC.N`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

open scoped IterDec

universe u

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]

section HeightOne

variable {B : PartOrd.{u}} {F : PartOrd.{u}} {p : Bundle B F} {L : F ⥤ C} {G : Graph}
  {pt : Fin G.n ≃ B} {Z : ZBundle G ((catLevel C).iter 0)} {hZ : Z.OK}
  (P : TPres 0 (.snoc .base p) L pt Z hZ)

/-- At height one, `Out.toTC` gives the corresponding tower coarsening. -/
lemma Corr.toTC_zero (R : LSTower.Out ⟨F, .snoc .base p, L⟩) :
    Corr 0 ⟨F, .snoc .base p, L⟩ pt Z hZ P R
      (LSTower.Out.toTC (Bundle.DensePres.toZPres hZ P) R) := fun b j => by
  rw [show BCoarsening.ret (LSTower.Out.toTC (Bundle.DensePres.toZPres hZ P) R) =
    LSTower.Out.fam (Bundle.DensePres.toZPres hZ P).toPres R from LSTower.Out.ret_toB _ R]
  exact @decide_eq_true_iff _ (Classical.dec _)

/-- **At height one every tower coarsening corresponds to an outgoing coarsening.** -/
theorem Corr.surj_zero (r : TC 0 Z hZ) :
    ∃ R : LSTower.Out ⟨F, .snoc .base p, L⟩, Corr 0 ⟨F, .snoc .base p, L⟩ pt Z hZ P R r := by
  obtain ⟨R, rfl⟩ := LSTower.Out.exists_toTC_eq (Bundle.DensePres.toZPres hZ P) r
  exact ⟨R, Corr.toTC_zero P R⟩

end HeightOne

variable {n : ℕ} {B : PartOrd.{u}} {A : LSTower B (n + 1) C} {G : Graph}
  {pt : Fin G.n ≃ B} {Z : ZBundle G ((catLevel C).iter n)} {hZ : Z.OK}
  {P : TPres n A.tower A.label pt Z hZ} {R R' : LSTower.Out A} {r r' : TC n Z hZ}

/-- **Corresponding tower coarsenings are unique.** -/
theorem Corr.unique (h : Corr n A pt Z hZ P R r) (h' : Corr n A pt Z hZ P R r') : r = r' :=
  le_antisymm ((Corr.le_iff h h').1 le_rfl) ((Corr.le_iff h' h).1 le_rfl)

/-- Correspondence is invariant under factorisation equivalence. -/
theorem Corr.of_equiv (h : Corr n A pt Z hZ P R r) (h₁ : R ≤ R') (h₂ : R' ≤ R) :
    Corr n A pt Z hZ P R' r := by
  obtain ⟨r', h', -⟩ := Corr.exists n A pt Z hZ P R'
  obtain rfl : r = r' := le_antisymm ((Corr.le_iff h h').1 h₁) ((Corr.le_iff h' h).1 h₂)
  exact h'

/-- **An outgoing coarsening corresponding to the normaliser is terminal.** -/
theorem Corr.isTop_of_N (h : Corr n A pt Z hZ P R (TC.N n Z hZ)) : IsTop R := fun R' => by
  obtain ⟨r', h', -⟩ := Corr.exists n A pt Z hZ P R'
  exact (Corr.le_iff h' h).2 (TC.isTop_N (catLevel_lawful C) n Z hZ r')

/-- **Terminal coarsenings against the normaliser**: if the normaliser corresponds to some
outgoing coarsening, then `R` is terminal iff it corresponds to the normaliser. -/
theorem Corr.isTop_iff (hN : ∃ R₀, Corr n A pt Z hZ P R₀ (TC.N n Z hZ)) :
    IsTop R ↔ Corr n A pt Z hZ P R (TC.N n Z hZ) := by
  refine ⟨fun hR => ?_, Corr.isTop_of_N⟩
  obtain ⟨R₀, h₀⟩ := hN
  obtain ⟨r, h, -⟩ := Corr.exists n A pt Z hZ P R
  obtain rfl : r = TC.N n Z hZ :=
    le_antisymm (TC.isTop_N (catLevel_lawful C) n Z hZ r) ((Corr.le_iff h₀ h).1 (hR R₀))
  exact h

end FCT.Truss
