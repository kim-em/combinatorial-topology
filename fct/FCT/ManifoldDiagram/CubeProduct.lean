module

public import FCT.ManifoldDiagram.Basic
public import FCT.Truss.DenseTowerComparisonClass

/-!
# Products with the open cube truss (MD arXiv:2208.13758, Lemma 2.3.1(1), combinatorially)

MD Lemma 2.3.1(1) says that the normalized truss of `𝕀ᵏ × f` is `O𝕋ᵏ × NFTrs f`.  On the truss
side, the product with the open `k`-cube truss is the `k`-fold shift (`k` unit bundles
underneath, MD Defn. 2.2.7, Term. 2.2.8).  This file proves the combinatorial content:

* `LSTower.Coarsening.shift`, **`LSTower.isTop_shift`**: normal forms commute with the product
  with the open cube truss: the shift of a terminal coarsening is terminal.
* `IsTransversal.cons_one`, **`isTransversal_cons_one_iff`**: a regular entry underneath keeps
  transversality.
* **`LSTower.coneCrit_cons`**, **`LSTower.coneCrit_shift`**: the cone criterion at a cell of
  `O𝕋ᵏ × A` is the cone criterion at the cell of `A`.
* `LSTower.isFibOpen_shift_iff`, **`LSTower.isCombMDiag_shift_iff`**: `O𝕋ᵏ × U` is a combinatorial
  manifold diagram iff `U` is.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-- **A regular entry underneath keeps transversality.** -/
lemma IsTransversal.cons_one {m : ℕ} {s : Fin m → Fin 2} (h : IsTransversal s) :
    IsTransversal (Fin.cons (α := fun _ => Fin 2) 1 s) := fun i => by
  rw [totalDim_cons]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [Fin.cons_succ, h j]
    simp [Nat.add_comm 1 (totalDim s)]

lemma isTransversal_cons_one_iff {m : ℕ} {s : Fin m → Fin 2} :
    IsTransversal (Fin.cons (α := fun _ => Fin 2) 1 s) ↔ IsTransversal s :=
  ⟨IsTransversal.of_cons, IsTransversal.cons_one⟩

namespace LSTower

variable {B E : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- The `k`-fold shift of a labelled coarsening. -/
def Coarsening.shift {U V : LSTower B (n + 1) C} (c : Coarsening U V) :
    (k : ℕ) → Coarsening (U.shift k) (V.shift k)
  | 0 => c
  | k + 1 => (c.shift k).cons (Bundle.unit B)

/-- **Normal forms commute with products with the open cube truss** (MD Lemma 2.3.1(1),
combinatorially): the `k`-fold shift of a terminal coarsening is terminal. -/
theorem isTop_shift {U : LSTower B (n + 1) C} {R : Out U} (hR : IsTop R) (k : ℕ) :
    IsTop (⟨R.tgt.shift k, R.map.shift k⟩ : Out (U.shift k)) :=
  (isTop_iff_isNormal_tgt _).2 ((isNormal_shift_iff k).2 (isNormal_tgt_of_isTop hR))

/-- The cone criterion can be read in any terminal coarsening of the local brace over a named
base point. -/
theorem coneCrit_iff_of_isTop_over (A : LSTower B n C) (x : A.top) {b : B}
    (hb : A.tower.proj x = b) {R : Out (A.localBraceOver x b hb)} (hR : IsTop R) :
    A.ConeCrit x ↔ IsTransversal (R.tgt.tower.dimSig (R.map.toFun (A.apex x))) ∧
      OwnLabel R (A.apex x) := by
  subst hb
  exact A.coneCrit_iff_of_isTop x hR

/-- **The cone criterion does not see a point-regular bundle underneath**: the normal form of the
local brace of `y` in `cons p A` is the normal form of its local brace in `A` with the restricted
bundle underneath. -/
theorem coneCrit_cons {p : Bundle B E} (hp : p.IsPointRegular) (A : LSTower E (n + 1) C)
    (y : A.top) : (A.cons p).ConeCrit y ↔ A.ConeCrit y := by
  have hb : (STower.cons p A.tower).proj y = p.proj (A.tower.proj y) := by
    rw [STower.proj_cons]; rfl
  let p' : Bundle (PartOrd.of (Set.Iic (p.proj (A.tower.proj y))))
      (PartOrd.of (Set.Iic (A.tower.proj y))) := p.restrict (A.tower.proj y)
  set N := (A.localBraceOver y _ rfl).nf
  have hT := STower.localBraceOver_cons p A.tower y hb
  let i : Coarsening ((A.cons p).localBraceOver y _ hb) ((A.localBraceOver y _ rfl).cons p') :=
    ⟨OrderHom.id, by
      change (STower.cons p A.tower).localBraceOver y _ hb |>.IsCoarsening _ _
      rw [hT]; exact .id _, rfl⟩
  let R : Out ((A.cons p).localBraceOver y _ hb) := ⟨N.tgt.cons p', i.comp (N.map.cons p')⟩
  have hR : IsTop R := (isTop_iff_isNormal_tgt R).2
    ((isNormal_tgt_of_isTop (A.localBraceOver y _ rfl).isTop_nf).cons (hp.restrict _))
  rw [coneCrit_iff_of_isTop_over (A.cons p) y hb hR, ← (A.cons p).tdimSig_eq_of_isTop y hb hR,
    tdimSig_cons hp, isTransversal_cons_one_iff, ConeCrit]
  exact Iff.rfl

/-- **The cone criterion on a product with the open cube truss** is the cone criterion on the
factor. -/
theorem coneCrit_shift (k : ℕ) (U : LSTower B (n + 1) C) (u : U.top) :
    (U.shift k).ConeCrit u ↔ U.ConeCrit u := by
  induction k with
  | zero => rfl
  | succ k ih => exact (coneCrit_cons (Bundle.isPointRegular_unit B) (U.shift k) u).trans ih

/-- **Shifting keeps and reflects fibrewise openness**: unit bundles have open fibres. -/
theorem isFibOpen_shift_iff (k : ℕ) (U : LSTower B (n + 1) C) :
    (U.shift k).tower.IsFibOpen ↔ U.tower.IsFibOpen := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (STower.cons (Bundle.unit B) (U.shift k).tower).IsFibOpen ↔ _
    rw [STower.isFibOpen_cons, ih]
    exact and_iff_right fun x a ha => absurd ((Bundle.unitFibre_dim B x a).symm.trans ha)
      (by decide)

variable {P : Type u₁} [PartialOrder P]

/-- **`O𝕋ᵏ × U` is a combinatorial manifold diagram iff `U` is** (MD Defn. 2.2.10 with
Lemma 2.3.1(1), combinatorially). -/
theorem isCombMDiag_shift_iff (k : ℕ) (U : LSTower B (n + 1) P) :
    (U.shift k).IsCombMDiag ↔ U.IsCombMDiag := by
  constructor
  · rintro ⟨hS, hO, hN, hC⟩
    have hO' := (isFibOpen_shift_iff k U).1 hO
    exact ⟨hS, hO', (isNormal_shift_iff k).1 hN, fun x => (U.isCombConicalAt_iff hO' x).2
      ((coneCrit_shift k U x).1 (((U.shift k).isCombConicalAt_iff hO x).1 (hC x)))⟩
  · rintro ⟨hS, hO, hN, hC⟩
    have hO' := (isFibOpen_shift_iff k U).2 hO
    exact ⟨hS, hO', (isNormal_shift_iff k).2 hN, fun x => ((U.shift k).isCombConicalAt_iff hO' x).2
      ((coneCrit_shift k U x).2 ((U.isCombConicalAt_iff hO x).1 (hC x)))⟩

end LSTower

end FCT.Truss
