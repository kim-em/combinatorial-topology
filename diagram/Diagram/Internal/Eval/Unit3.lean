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

theorem heq_comp {C : Type u₁} [Category.{v₁} C] {X X' Y Y' Z Z' : C} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

end Whisk

/-! ## One event on a word with a weak unit -/

section Event

variable (P : CheckedPres)

/-- `X₀` is `X`, or `X` with one weak unit deleted. -/
def Del (X X₀ : Word) : Prop := X = X₀ ∨ ∃ p q, X = p ++ u0 :: q ∧ X₀ = p ++ q

theorem wEnd_del {X X₀ : Word} (h : Del X X₀) (a : Nat) : wEnd P a X = wEnd P a X₀ := by
  rcases h with rfl | ⟨p, q, rfl, rfl⟩
  · rfl
  · exact wEnd_unit P a p q

/-- The event `e` on a word with a weak unit at `p`, with the unit deleted: to the right of the
unit, its offset moves one place left. -/
def erE (p : Nat) (e : Event) : Event := (if p < e.1 then e.1 - 1 else e.1, e.2)

/-- The position of the weak unit after the event. -/
def erP (p : Nat) (e : Event) : Nat :=
  if p < e.1 then p else
    match bd2 P .cell e.2 with
    | some (s, t) => p + t.cospans.length - s.cospans.length
    | none => p

variable {P}

/-- **An event on a word with a weak unit**, when no declared source contains the unit: it lies
on one side of the unit, and with the unit deleted it is typed between the same parts. -/
theorem evOK_unit (hU : BdUnitFree P) {a b : Nat} {u v : Word} {e : Event}
    (h : evOK P a b (u ++ u0 :: v) e) :
    ∃ s t A R A₀ R₀ x y, bd2 P .cell e.2 = some (s, t) ∧ s.src.gen.id = x ∧
      wEnd P x t.cospans = some y ∧ u ++ u0 :: v = A ++ s.cospans ++ R ∧ u ++ v = A₀ ++ s.cospans ++ R₀ ∧
      e.1 = A.length ∧ (erE u.length e).1 = A₀.length ∧ Del A A₀ ∧ Del R R₀ ∧
      wEnd P a A = some x ∧ wEnd P x s.cospans = some y ∧ wEnd P y R = some b ∧
      ∃ u' v', A ++ t.cospans ++ R = u' ++ u0 :: v' ∧ A₀ ++ t.cospans ++ R₀ = u' ++ v' ∧
        u'.length = erP P u.length e ∧ (u0 ∉ u → u0 ∉ u') := by
  have h0 := h
  obtain ⟨s, t, x, y, hst, hx, hsx, hy, ht, hblk, hv, hk⟩ := h
  have hw := evOK.split P hst h0
  set k := e.1 with hkdef
  set p := u.length with hp
  have hlen : (u ++ u0 :: v).length = p + 1 + v.length := by simp [hp]; omega
  have hside : k + s.cospans.length ≤ p ∨ p < k := by
    by_contra hc
    push_neg at hc
    have hm : s.cospans[p - k]? = some u0 := by
      rw [← hblk, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show k + (p - k) = p by omega, hp, List.getElem?_append_right (le_refl _)]
      simp
    exact (hU _ _ _ hst).1 (List.mem_of_getElem? hm)
  rcases hside with hL | hR
  · -- left of the unit
    have e1 : (u ++ u0 :: v).take k = u.take k := List.take_append_of_le_length (by omega)
    have e2 : (u ++ u0 :: v).drop (k + s.cospans.length) =
        u.drop (k + s.cospans.length) ++ u0 :: v := List.drop_append_of_le_length (by omega)
    rw [e1, e2] at hw
    have hu : u = u.take k ++ s.cospans ++ u.drop (k + s.cospans.length) := by
      have := hw
      rw [show u.take k ++ s.cospans ++ (u.drop (k + s.cospans.length) ++ u0 :: v) =
        (u.take k ++ s.cospans ++ u.drop (k + s.cospans.length)) ++ u0 :: v by simp] at this
      exact List.append_cancel_right this
    refine ⟨s, t, u.take k, u.drop (k + s.cospans.length) ++ u0 :: v, u.take k,
      u.drop (k + s.cospans.length) ++ v, x, y, hst, hsx, ht, hw, ?_, ?_, ?_, Or.inl rfl,
      Or.inr ⟨_, _, rfl, rfl⟩, ?_, hy, ?_, u.take k ++ t.cospans ++ u.drop (k + s.cospans.length),
      v, by simp, by simp, ?_, ?_⟩
    · conv_lhs => rw [hu]
      simp
    · simp; omega
    · simp only [erE, hkdef]; rw [if_neg (by omega)]; simp; omega
    · rw [← e1]; exact hx
    · rw [← e2]; exact hv
    · simp only [erP, ← hkdef, ← hp, hst]
      rw [if_neg (by omega)]
      simp; omega
    · intro hu hm
      simp only [List.mem_append] at hm
      rcases hm with (hm | hm) | hm
      · exact hu (List.mem_of_mem_take hm)
      · exact (hU _ _ _ hst).2 hm
      · exact hu (List.mem_of_mem_drop hm)
  · -- right of the unit
    set m := k - p - 1 with hm
    have e1 : (u ++ u0 :: v).take k = u ++ u0 :: v.take m := by
      rw [show k = u.length + (m + 1) by omega, List.take_append]; simp
    have e2 : (u ++ u0 :: v).drop (k + s.cospans.length) = v.drop (m + s.cospans.length) := by
      rw [show k + s.cospans.length = u.length + (m + s.cospans.length + 1) by omega,
        List.drop_append]
      simp
    rw [e1, e2] at hw
    have hv' : v = v.take m ++ s.cospans ++ v.drop (m + s.cospans.length) := by
      have := hw
      simp only [List.append_assoc, List.cons_append] at this
      have := List.append_cancel_left this
      simpa using this
    refine ⟨s, t, u ++ u0 :: v.take m, v.drop (m + s.cospans.length), u ++ v.take m,
      v.drop (m + s.cospans.length), x, y, hst, hsx, ht, hw, ?_, ?_, ?_,
      Or.inr ⟨_, _, rfl, rfl⟩, Or.inl rfl, ?_, hy, ?_, u, v.take m ++ t.cospans ++
        v.drop (m + s.cospans.length), by simp, by simp, ?_, ?_⟩
    · conv_lhs => rw [hv']
      simp
    · simp; omega
    · simp only [erE, hkdef]; rw [if_pos hR]; simp; omega
    · rw [← e1]; exact hx
    · rw [← e2]; exact hv
    · simp only [erP, ← hkdef, ← hp]; rw [if_pos hR]
    · exact id

variable (P)

/-- An event list on a word with a weak unit at `p`, with the unit deleted. -/
def erEv : Nat → List Event → List Event
  | _, [] => []
  | p, e :: es => erE p e :: erEv (erP P p e) es

/-- The position of the weak unit after an event list. -/
def erPos : Nat → List Event → Nat
  | p, [] => p
  | p, e :: es => erPos (erP P p e) es

variable {P}

theorem erE_eq {p : Nat} {e : Event} {A₀ : Word} (h : (erE p e).1 = A₀.length) :
    erE p e = (A₀.length, e.2) := Prod.ext h rfl

/-- **An event list on a word with a weak unit**, with the unit deleted, is typed, and its result
is the result of the original list with the unit deleted. -/
theorem seqOK_unit (hU : BdUnitFree P) {a b : Nat} : ∀ (es : List Event) {u v : Word},
    seqOK P a b (u ++ u0 :: v) es →
    seqOK P a b (u ++ v) (erEv P u.length es) ∧ ∃ u' v', seqApply P (u ++ u0 :: v) es =
      u' ++ u0 :: v' ∧ seqApply P (u ++ v) (erEv P u.length es) = u' ++ v' ∧
      u'.length = erPos P u.length es ∧ (u0 ∉ u → u0 ∉ u')
  | [], u, v, h => ⟨by show wEnd P a (u ++ v) = some b; rw [← wEnd_unit]; exact h,
      u, v, rfl, rfl, rfl, id⟩
  | e :: es, u, v, h => by
    obtain ⟨s, t, A, R, A₀, R₀, x, y, hst, hsx, ht, hw, hw₀, hk, hk₀, dA, dR, hA, hy, hR, u', v',
      e1, e2, hl, hnu⟩ := evOK_unit hU h.1
    have he : e = (A.length, e.2) := Prod.ext hk rfl
    have h2 := h.2
    rw [hw, he, evApply_split P hst, e1] at h2
    obtain ⟨ih1, u'', v'', f1, f2, fl, fnu⟩ := seqOK_unit hU es h2
    have hA₀ : wEnd P a A₀ = some x := by rw [← wEnd_del P dA]; exact hA
    have hR₀ : wEnd P y R₀ = some b := by rw [← wEnd_del P dR]; exact hR
    have ok₀ : evOK P a b (u ++ v) (erE u.length e) := by
      rw [hw₀, erE_eq hk₀]; exact evOK_of_split P hst hA₀ hsx hy ht hR₀
    have ap₀ : evApply P (u ++ v) (erE u.length e) = u' ++ v' := by
      rw [hw₀, erE_eq hk₀, evApply_split P hst, e2]
    refine ⟨⟨ok₀, ?_⟩, u'', v'', ?_, ?_, ?_, fun hu => fnu (hnu hu)⟩
    · show seqOK P a b (evApply P (u ++ v) (erE u.length e)) (erEv P (erP P u.length e) es)
      rw [ap₀, ← hl]; exact ih1
    · show seqApply P (evApply P (u ++ u0 :: v) e) es = _
      rw [hw, he, evApply_split P hst, e1]; exact f1
    · show seqApply P (evApply P (u ++ v) (erE u.length e)) (erEv P (erP P u.length e) es) = _
      rw [ap₀, ← hl]; exact f2
    · show u''.length = erPos P (erP P u.length e) es
      rw [← hl]; exact fl

end Event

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

theorem evalEv_heq_congr {a b : Nat} {w w' : Word} {e e' : Event} (hw : w = w') (he : e = e')
    (h : evOK P a b w e) (h' : evOK P a b w' e') : HEq (G.evalEv a b w e h) (G.evalEv a b w' e' h') := by
  subst hw he; rfl

theorem evalSeq_heq_congr {a b : Nat} {w w' : Word} {es es' : List Event} (hw : w = w')
    (he : es = es') (h : seqOK P a b w es) (h' : seqOK P a b w' es') :
    HEq (G.evalSeq a b w es h) (G.evalSeq a b w' es' h') := by
  subst hw he; rfl

theorem evalW_del {a b : Nat} {X X₀ : Word} (d : Del X X₀) (h : wEnd P a X = some b)
    (h' : wEnd P a X₀ = some b) : G.evalW a X b h = G.evalW a X₀ b h' := by
  rcases d with rfl | ⟨p, q, rfl, rfl⟩
  · rfl
  · exact G.evalW_unit p q h h'

theorem evalW_unit_of {a b : Nat} {w w₀ u v : Word} (e : w = u ++ u0 :: v) (e₀ : w₀ = u ++ v)
    (h : wEnd P a w = some b) (h' : wEnd P a w₀ = some b) : G.evalW a w b h = G.evalW a w₀ b h' := by
  subst e e₀; exact G.evalW_unit u v h h'

/-- **Deleting a weak unit keeps the value of an event list.** -/
theorem evalSeq_unit (hU : BdUnitFree P) {a b : Nat} : ∀ (es : List Event) {u v : Word}
    (h : seqOK P a b (u ++ u0 :: v) es) (h₀ : seqOK P a b (u ++ v) (erEv P u.length es)),
    HEq (G.evalSeq a b _ es h) (G.evalSeq a b _ _ h₀)
  | [], u, v, h, h₀ => by
    show HEq (𝟙 _) (𝟙 _)
    rw [G.evalW_unit u v _ (seqOK.src_end P h₀)]
  | e :: es, u, v, h, h₀ => by
    obtain ⟨s, t, A, R, A₀, R₀, x, y, hst, hsx, ht, hw, hw₀, hk, hk₀, dA, dR, hA, hy, hR, u', v',
      e1, e2, hl, -⟩ := evOK_unit hU h.1
    have he : e = (A.length, e.2) := Prod.ext hk rfl
    have hA₀ : wEnd P a A₀ = some x := by rw [← wEnd_del P dA]; exact hA
    have hR₀ : wEnd P y R₀ = some b := by rw [← wEnd_del P dR]; exact hR
    have ap : evApply P (u ++ u0 :: v) e = u' ++ u0 :: v' := by
      rw [hw, he, evApply_split P hst, e1]
    have ap₀ : evApply P (u ++ v) (erE u.length e) = u' ++ v' := by
      rw [hw₀, erE_eq hk₀, evApply_split P hst, e2]
    obtain ⟨-, U, V, f1, f2, -, -⟩ := seqOK_unit hU (e :: es) h
    have k1 : seqOK P a b (u' ++ u0 :: v') es := by rw [← ap]; exact h.2
    have k2 : seqOK P a b (u' ++ v') (erEv P u'.length es) := by rw [← ap₀, hl]; exact h₀.2
    show HEq (G.evalEv a b _ e h.1 ≫ G.evalSeq a b _ es h.2)
      (G.evalEv a b _ (erE u.length e) h₀.1 ≫ G.evalSeq a b _ (erEv P (erP P u.length e) es) h₀.2)
    refine heq_comp (G.evalW_unit u v _ _) (G.evalW_unit_of ap ap₀ _ _)
      (G.evalW_unit_of f1 f2 _ _) ?_ ?_
    · refine (G.evalEv_heq_congr hw he _ (evOK_of_split P hst hA hsx hy ht hR)).trans
        ((G.evalEv_heq_split hst _ (evOK_of_split P hst hA₀ hsx hy ht hR₀) hA hA₀ hy hR hR₀
          (G.evalW_del dA hA hA₀) (G.evalW_del dR hR hR₀)).trans
        (G.evalEv_heq_congr hw₀.symm (erE_eq hk₀).symm _ _))
    · exact (G.evalSeq_heq_congr ap rfl _ k1).trans ((evalSeq_unit hU es k1 k2).trans
        (G.evalSeq_heq_congr ap₀.symm (by rw [hl]) _ _))

end Gens2

end Diagram.Internal.Eval
