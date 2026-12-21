module

public import Diagram.Internal.Eval.UnitDec

/-!
# Diagram.Internal.Eval.Unit3 — words and events with a weak unit (PLAN §7.1 K1, §7.2 N4)

A weak unit `u0` reads as the letter `.unit`, which evaluates to an identity. So deleting it from
a word keeps the end point (`wEnd_unit`) and the value (`Gens1.evalW_unit`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe v u

section Words

variable (P : CheckedPres)

theorem letter?_u0 (a : Nat) : letter? P a u0 = some .unit := rfl

theorem wEnd_u0 (a : Nat) (v : Word) : wEnd P a (u0 :: v) = wEnd P a v := wEnd_cons P (letter?_u0 P a)

/-- Deleting a weak unit keeps the end point of a word. -/
theorem wEnd_unit (a : Nat) (u v : Word) : wEnd P a (u ++ u0 :: v) = wEnd P a (u ++ v) := by
  rw [wEnd_append, wEnd_append]
  rfl

end Words

section Eval

variable {P : CheckedPres} {C : Type u} [Category.{v} C] (G : Gens1 P C)

/-- Deleting a weak unit keeps the value of a word. -/
theorem Gens1.evalW_unit {a b : Nat} (u v : Word) (h : wEnd P a (u ++ u0 :: v) = some b)
    (h' : wEnd P a (u ++ v) = some b) : G.evalW a (u ++ u0 :: v) b h = G.evalW a (u ++ v) b h' := by
  have hu : ∃ x, wEnd P a u = some x := by
    rw [wEnd_append] at h
    cases hx : wEnd P a u with
    | none => rw [hx] at h; exact absurd h (by simp)
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hu⟩ := hu
  rw [G.evalW_append u _ hu, G.evalW_append u _ hu]
  congr 1
  rw [G.evalW_cons (letter?_u0 P x)]
  exact Category.id_comp _

end Eval

section Whisk

open Bicategory

universe w₁ v₁ u₁

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A whiskered 2-cell between `eqToHom`s depends only on the 1-cells it is whiskered by. -/
theorem heq_whisk {a x y b : B} {X X' : a ⟶ x} {Y Y' : y ⟶ b} {S T : x ⟶ y} (θ : S ⟶ T)
    (hX : X = X') (hY : Y = Y') {W₁ W₁' W₂ W₂' : a ⟶ b} (e1 : W₁ = (X ≫ S) ≫ Y)
    (e1' : W₁' = (X' ≫ S) ≫ Y') (e2 : (X ≫ T) ≫ Y = W₂) (e2' : (X' ≫ T) ≫ Y' = W₂') :
    HEq (eqToHom e1 ≫ (X ◁ θ) ▷ Y ≫ eqToHom e2) (eqToHom e1' ≫ (X' ◁ θ) ▷ Y' ≫ eqToHom e2') := by
  subst hX hY
  obtain rfl : W₁ = W₁' := e1.trans e1'.symm
  obtain rfl : W₂ = W₂' := e2.symm.trans e2'
  rfl

end Whisk

namespace Gens2

open Bicategory

universe w₂ v₂ u₂

variable {P : CheckedPres} {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  (G : Gens2 P B)

/-- Two events of the same generator, between prefixes and suffixes of equal values, have
equal values. -/
theorem evalEv_heq_split {a b x y i : Nat} {A R A₀ R₀ : Word} {s t : Diag 1}
    (hst : bd2 P .cell i = some (s, t)) (h : evOK P a b (A ++ s.cospans ++ R) (A.length, i))
    (h₀ : evOK P a b (A₀ ++ s.cospans ++ R₀) (A₀.length, i)) (hA : wEnd P a A = some x)
    (hA₀ : wEnd P a A₀ = some x) (hy : wEnd P x s.cospans = some y) (hR : wEnd P y R = some b)
    (hR₀ : wEnd P y R₀ = some b) (eA : G.evalW a A x hA = G.evalW a A₀ x hA₀)
    (eR : G.evalW y R b hR = G.evalW y R₀ b hR₀) :
    HEq (G.evalEv a b _ _ h) (G.evalEv a b _ _ h₀) := by
  have hh := h
  obtain ⟨s', t', x', y', hst', hx', hsx, hy', ht, -⟩ := hh
  rw [hst] at hst'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
  have eT : ∀ {A R : Word}, (A ++ s.cospans ++ R).take A.length = A := fun {A R} => by simp
  have eD : ∀ {A R : Word}, (A ++ s.cospans ++ R).drop (A.length + s.cospans.length) = R :=
    fun {A R} => by simp [List.append_assoc]
  have hx₁ : wEnd P a ((A ++ s.cospans ++ R).take (A.length, i).1) = some x := by
    show wEnd P a ((A ++ s.cospans ++ R).take A.length) = some x; rw [eT]; exact hA
  rw [eT, hA] at hx'
  obtain rfl := Option.some.inj hx'
  have ht' : wEnd P x t.cospans = some y := by rw [hy] at hy'; obtain rfl := Option.some.inj hy'; exact ht
  have hv₁ : wEnd P y ((A ++ s.cospans ++ R).drop ((A.length, i).1 + s.cospans.length)) = some b := by
    show wEnd P y ((A ++ s.cospans ++ R).drop (A.length + s.cospans.length)) = some b
    rw [eD]; exact hR
  have hx₂ : wEnd P a ((A₀ ++ s.cospans ++ R₀).take (A₀.length, i).1) = some x := by
    show wEnd P a ((A₀ ++ s.cospans ++ R₀).take A₀.length) = some x; rw [eT]; exact hA₀
  have hv₂ : wEnd P y ((A₀ ++ s.cospans ++ R₀).drop ((A₀.length, i).1 + s.cospans.length)) =
      some b := by
    show wEnd P y ((A₀ ++ s.cospans ++ R₀).drop (A₀.length + s.cospans.length)) = some b
    rw [eD]; exact hR₀
  rw [G.evalEv_split h hst hx₁ hy hsx ht' hv₁ (G.evalW_congr eT _ hA) (G.evalW_congr eD _ hR),
    G.evalEv_split h₀ hst hx₂ hy hsx ht' hv₂ (G.evalW_congr eT _ hA₀) (G.evalW_congr eD _ hR₀)]
  exact heq_whisk _ eA eR _ _ _ _

end Gens2

end Diagram.Internal.Eval
