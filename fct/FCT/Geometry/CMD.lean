module

public import FCT.Geometry.LocalBrace
public import FCT.Truss.StratifiedNormalForm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Transverse signatures and combinatorial manifold diagrams (Wei Def 3.17)

Wei's combinatorial manifold diagrams (TT `CMD.lean`, `LocalNormalisation.lean`, statements
only; Def 3.17–3.19 and Appendix A.23–A.24 of the thesis).

* `LSTower.nf A`: a chosen terminal outgoing labelled coarsening of `A` (Construction 2.48,
  `LSTower.exists_isTop'`).
* `LSTower.tdimSig A x`, the **transverse dimension signature** of `x`: the dimension signature of
  the image of the apex in the normal form of the local brace of `x` (Wei `tdimsig`).
  `tdimSigOver_eq`: it does not depend on how the base point of the local brace is named.
* `dimSig_le_tdimSig`: the dimension signature of `x` is at most its transverse signature (Wei
  `dimension_le_transverse`); so a cell regular at every level has the all-regular, transversal
  transverse signature (`tdimSig_eq_of_dimSig`, `isTransversal_one`).
* `dimSig_eq_of_isTop`, `tdimSig_eq_of_isTop`: the apex signature can be read in any terminal
  coarsening of the local brace.
* **`Coarsening.tdimSig_map`**: labelled coarsenings preserve transverse signatures (Wei
  `transverse_invariance`).  The restriction `r` of a coarsening to local braces composed with the
  normaliser of the target is again terminal (its target is normal,
  `isTop_iff_isNormal_tgt`), so the two normal forms are comparable both ways, and coarsenings do
  not decrease dimension signatures.
* `IsTransversal s`: the signature is `(1, …, 1, 0, …, 0)`; `IsCMD A`: every transverse signature
  is transversal; `IsCMDmn m A`: for Boolean labels, moreover `m < n` and marked cells have total
  transverse dimension at most `m` (Wei `IsCMDmn`).
* **`Coarsening.isCMDmn_iff`**: the CMD condition and the bound are invariant under labelled
  coarsenings (Wei `cmd_coarsening_iff`).

Convention: dimension `1` is regular, and the signature lists the levels from the base upwards, as
in Wei's `Tower.dimsig`; `Fin.snoc` appends the top level.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Transversal signatures -/

/-- The total dimension of a signature. -/
def totalDim {n : ℕ} (s : Fin n → Fin 2) : ℕ := ∑ i, (s i : ℕ)

/-- A signature is **transversal** if its regular entries are exactly the initial ones:
`s = (1, …, 1, 0, …, 0)` (Wei `TransversalSignature`). -/
def IsTransversal {n : ℕ} (s : Fin n → Fin 2) : Prop :=
  ∀ i, (s i : ℕ) = if (i : ℕ) < totalDim s then 1 else 0

lemma totalDim_mono {n : ℕ} {s t : Fin n → Fin 2} (h : s ≤ t) : totalDim s ≤ totalDim t :=
  Finset.sum_le_sum fun i _ => h i

lemma totalDim_one (n : ℕ) : totalDim (fun _ : Fin n => (1 : Fin 2)) = n := by
  simp [totalDim]

/-- The all-regular signature is transversal. -/
lemma isTransversal_one (n : ℕ) : IsTransversal (fun _ : Fin n => (1 : Fin 2)) := fun i => by
  rw [totalDim_one]; simp [i.isLt]

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-! ### Normal forms and transverse signatures -/

/-- A chosen normal form: a terminal outgoing labelled coarsening (Construction 2.48). -/
noncomputable def nf (A : LSTower B n C) : Out A := (exists_isTop' A).choose

lemma isTop_nf (A : LSTower B n C) : IsTop A.nf := (exists_isTop' A).choose_spec

/-- Labelled coarsenings do not decrease the dimension signature. -/
lemma Coarsening.dimSig_le {A D : LSTower B n C} (c : Coarsening A D) (x : A.top) :
    A.tower.dimSig x ≤ D.tower.dimSig (c.toFun x) :=
  c.isCoarsening.dimSig_le x

/-- The transverse signature of `x`, computed in the local brace over a named base point. -/
noncomputable def tdimSigOver (A : LSTower B n C) (x : A.top) (b : B) (hb : A.tower.proj x = b) :
    Fin n → Fin 2 :=
  (A.localBraceOver x b hb).nf.tgt.tower.dimSig ((A.localBraceOver x b hb).nf.map.toFun (A.apex x))

/-- **The transverse dimension signature** of `x`: the dimension signature of the apex of the
normalised local brace of `x` (Wei `tdimsig`). -/
noncomputable def tdimSig (A : LSTower B n C) (x : A.top) : Fin n → Fin 2 :=
  A.tdimSigOver x _ rfl

lemma tdimSigOver_eq (A : LSTower B n C) (x : A.top) (b : B) (hb : A.tower.proj x = b) :
    A.tdimSigOver x b hb = A.tdimSig x := by
  subst hb; rfl

/-- **The dimension signature is at most the transverse signature** (Wei
`dimension_le_transverse`). -/
theorem dimSig_le_tdimSig (A : LSTower B n C) (x : A.top) : A.tower.dimSig x ≤ A.tdimSig x := by
  have h := (A.localBraceOver x _ rfl).nf.map.dimSig_le (A.apex x)
  rwa [show (A.localBraceOver x _ rfl).tower.dimSig (A.apex x) = A.tower.dimSig x from
    STower.dimSig_localBraceOver _ _ _ _ _] at h

/-- **Two terminal coarsenings give the same dimension signature at every point**: they factor
through each other, and coarsenings do not decrease dimension signatures. -/
theorem dimSig_eq_of_isTop {L : LSTower B n C} {R R' : Out L} (hR : IsTop R) (hR' : IsTop R')
    (t : L.top) : R.tgt.tower.dimSig (R.map.toFun t) = R'.tgt.tower.dimSig (R'.map.toFun t) := by
  obtain ⟨h, hh⟩ := hR R'
  obtain ⟨k, hk⟩ := hR' R
  have e₁ : R.map.toFun t = h.toFun (R'.map.toFun t) :=
    (congrArg (fun g : Coarsening L R.tgt => g.toFun t) hh).symm
  have e₂ : R'.map.toFun t = k.toFun (R.map.toFun t) :=
    (congrArg (fun g : Coarsening L R'.tgt => g.toFun t) hk).symm
  refine le_antisymm ?_ ?_
  · rw [e₂]; exact k.dimSig_le _
  · rw [e₁]; exact h.dimSig_le _

/-- The transverse signature can be read in any terminal coarsening of the local brace. -/
theorem tdimSig_eq_of_isTop (A : LSTower B n C) (x : A.top) {b : B} (hb : A.tower.proj x = b)
    {R : Out (A.localBraceOver x b hb)} (hR : IsTop R) :
    A.tdimSig x = R.tgt.tower.dimSig (R.map.toFun (A.apex x)) := by
  rw [← A.tdimSigOver_eq x b hb]
  exact dimSig_eq_of_isTop (isTop_nf _) hR _

/-- **Labelled coarsenings preserve transverse signatures** (Wei `transverse_invariance`).  The
restriction `r` of `c` to local braces followed by the normaliser of the target has a normal
target, so it is terminal (`isTop_iff_isNormal_tgt`). -/
theorem Coarsening.tdimSig_map {A D : LSTower B n C} (c : Coarsening A D) (x : A.top) :
    D.tdimSig (c.toFun x) = A.tdimSig x := by
  have hb' : D.tower.proj (c.toFun x) = A.tower.proj x := c.isCoarsening.proj_eq x
  set LD := D.localBraceOver (c.toFun x) _ hb'
  let r : Coarsening (A.localBraceOver x _ rfl) LD := c.localBraceOver x _ rfl hb'
  let R : Out (A.localBraceOver x _ rfl) := ⟨LD.nf.tgt, r.comp LD.nf.map⟩
  have hR : IsTop R :=
    (isTop_iff_isNormal_tgt R).2 (isNormal_tgt_of_isTop (A := LD) LD.isTop_nf)
  rw [A.tdimSig_eq_of_isTop x rfl hR, ← D.tdimSigOver_eq (c.toFun x) _ hb']
  rfl

/-- A cell whose dimension signature is regular at every level has the same transverse
signature. -/
theorem tdimSig_eq_of_dimSig (A : LSTower B n C) (x : A.top) (hx : ∀ i, A.tower.dimSig x i = 1) :
    A.tdimSig x = A.tower.dimSig x :=
  funext fun i => le_antisymm (by rw [hx]; exact Fin.le_last _) (A.dimSig_le_tdimSig x i)

/-! ### Combinatorial manifold diagrams -/

/-- Every transverse signature is transversal (Wei `IsCMD`). -/
def IsCMD (A : LSTower B n C) : Prop := ∀ x, IsTransversal (A.tdimSig x)

/-- An **`(m, n)`-combinatorial manifold diagram** (Wei Def 3.17, `IsCMDmn`): a Boolean-labelled
tower of height `n > m` whose transverse signatures are transversal and whose marked cells have
total transverse dimension at most `m`. -/
def IsCMDmn (m : ℕ) (A : LSTower B n Bool) : Prop :=
  m < n ∧ A.IsCMD ∧ ∀ x, A.label.obj x = true → totalDim (A.tdimSig x) ≤ m

/-- **The CMD condition is invariant under labelled coarsenings.** -/
theorem Coarsening.isCMD_iff {A D : LSTower B n C} (c : Coarsening A D) : A.IsCMD ↔ D.IsCMD := by
  refine ⟨fun h y => ?_, fun h x => ?_⟩
  · obtain ⟨x, rfl⟩ := c.surjective y
    rw [c.tdimSig_map]; exact h x
  · rw [← c.tdimSig_map]; exact h _

/-- **The CMD condition and the bound on marked transverse dimensions are invariant under labelled
coarsenings** (Wei `cmd_coarsening_iff`). -/
theorem Coarsening.isCMDmn_iff {m : ℕ} {A D : LSTower B n Bool} (c : Coarsening A D) :
    A.IsCMDmn m ↔ D.IsCMDmn m := by
  refine and_congr Iff.rfl (and_congr c.isCMD_iff ⟨fun h y hy => ?_, fun h x hx => ?_⟩)
  · obtain ⟨x, rfl⟩ := c.surjective y
    rw [c.tdimSig_map]; exact h x ((c.label_obj x).symm.trans hy)
  · rw [← c.tdimSig_map]; exact h _ ((c.label_obj x).trans hx)

end LSTower

end FCT.Truss
