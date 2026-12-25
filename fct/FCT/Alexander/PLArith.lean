module

public import TauCeti.Topology.PL.Product
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Arithmetic of PL functions

Sums, scalar multiples, maxima and minima of real PL functions are PL, and so is a map into
`Fin n → ℝ` whose coordinates are PL. Each is a composite of the pairing `x ↦ (f x, g x)`
(Tau Ceti `IsPLOn.prodMk`), a continuous linear map and, for `max` and `min`, the absolute value
(Tau Ceti `isPLOn_abs`), through `max a b = (a + b + |a - b|) / 2`.

These are used by the explicit charts of the native Alexander theorem (PLAN §5.2 W3), whose
formulas are built from clamps `max (-s) (min a s)` of affine functions (`FCT.Alexander.CapChart`).

Only Mathlib and `TauCeti` are imported.
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {s : Set E}
  {f g : E → ℝ}

/-- A continuous linear map applied to a PL function is PL. -/
theorem _root_.TauCeti.IsPLOn.clm_comp {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] {φ : E → F} (hφ : TauCeti.IsPLOn φ s)
    (L : F →L[ℝ] G) : TauCeti.IsPLOn (fun x => L (φ x)) s :=
  (TauCeti.isPLOn_continuousAffineMap L.toContinuousAffineMap univ).comp hφ fun _ _ => mem_univ _

theorem isPLOn_const (c : ℝ) (s : Set E) : TauCeti.IsPLOn (fun _ => c) s :=
  TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) s

theorem _root_.TauCeti.IsPLOn.add (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => f x + g x) s :=
  (hf.prodMk hg).clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem _root_.TauCeti.IsPLOn.const_mul (hf : TauCeti.IsPLOn f s) (c : ℝ) :
    TauCeti.IsPLOn (fun x => c * f x) s :=
  (hf.clm_comp (c • ContinuousLinearMap.id ℝ ℝ)).congr fun x _ => by simp

theorem _root_.TauCeti.IsPLOn.neg (hf : TauCeti.IsPLOn f s) : TauCeti.IsPLOn (fun x => -f x) s :=
  (hf.const_mul (-1)).congr fun x _ => by simp

theorem _root_.TauCeti.IsPLOn.sub (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => f x - g x) s :=
  (hf.add hg.neg).congr fun x _ => by simp [sub_eq_add_neg]

theorem _root_.TauCeti.IsPLOn.add_const (hf : TauCeti.IsPLOn f s) (c : ℝ) :
    TauCeti.IsPLOn (fun x => f x + c) s :=
  hf.add (isPLOn_const c s)

theorem _root_.TauCeti.IsPLOn.abs (hf : TauCeti.IsPLOn f s) : TauCeti.IsPLOn (fun x => |f x|) s :=
  (TauCeti.isPLOn_abs univ).comp hf fun _ _ => mem_univ _

theorem _root_.TauCeti.IsPLOn.max (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => max (f x) (g x)) s := by
  refine (((hf.add hg).add (hf.sub hg).abs).const_mul (1 / 2)).congr fun x _ => ?_
  dsimp only
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring

theorem _root_.TauCeti.IsPLOn.min (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => min (f x) (g x)) s :=
  (hf.neg.max hg.neg).neg.congr fun x _ => by simp [max_neg_neg]

/-- A coordinate of `ι → ℝ` is PL. -/
theorem isPLOn_apply {ι : Type*} (i : ι) (s : Set (ι → ℝ)) :
    TauCeti.IsPLOn (fun x : ι → ℝ => x i) s :=
  TauCeti.isPLOn_continuousAffineMap (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).toContinuousAffineMap s

/-- **Maps with PL coordinates are PL.** -/
theorem isPLOn_pi_fin {n : ℕ} {φ : E → Fin n → ℝ} (h : ∀ i, TauCeti.IsPLOn (fun x => φ x i) s) :
    TauCeti.IsPLOn φ s := by
  induction n with
  | zero =>
    exact (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : Fin 0 → ℝ))
      s).congr fun x _ => funext fun i => i.elim0
  | succ n ih =>
    have ht : TauCeti.IsPLOn (fun x => Fin.tail (φ x)) s := ih fun i => h i.succ
    refine (((h 0).prodMk ht).clm_comp
      ((Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ).toContinuousLinearEquiv :
        ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))).congr fun x _ => ?_
    change φ x = Fin.cons (φ x 0) (Fin.tail (φ x))
    exact (Fin.cons_self_tail _).symm

end FCT.Geometry
