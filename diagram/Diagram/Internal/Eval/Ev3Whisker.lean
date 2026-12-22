module

public import Diagram.Internal.Eval.SesquiEval
public import Diagram.Internal.Eval.Chain

/-!
# Diagram.Internal.Eval.Ev3Whisker — whiskering coherence for 3-events (PLAN §7.1 K1, `n = 4`)

In a Gray-enriched sesquicategory (`Eval.GraySesqui`), a list of 3-events on an event list
`E₀` on a word `s`, shifted into a larger event list `Epre ++ shift E₀ ++ Epost` on `U s V`,
has the value of the list on `E₀` in context: whiskered by the values of the words `U` and `V`
and of the events `Epre` and `Epost` (`Gens3S.evalSeq3_whisker`). This is the whiskering
coherence law of `Eval.GrayEval` one dimension up. It is what places a 4-generator in context:
the source of a 4-event is the shifted source of its generator.

* `cx`: a 3-cell in context (whiskered by 1-cells, then by 2-cells), the shape of
  `Gens2S.ctx₃`. `cx_comp`: a 3-cell in context in context is a 3-cell in the composite context.
  Its proof normalises both sides with the strict laws of whiskering by 1-cells and of the hom
  Gray categories.
* `Ev3.shift`, `ev3At_whisker`, `ev3ApplyAt_whisker`, `seq3_whisker`: shifted 3-events stay
  typed and act inside their block.
* `Gens2S.ctx₃_id`, `Gens2S.ctx₃_comp`, `Gens2S.ctx₃_ctx₃`: `ctx₃` is a functor, and a 3-cell in
  context in context is a 3-cell in the composite context.
* `Gens3S.evalEv3_whisker`, `Gens3S.evalSeq3_whisker`: the values.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## 3-cells in context, abstractly -/

section Gray

variable {C : Type*} [Category C] [GrayCategory C]

/-- Whiskering by two 1-cells, folded into their composite. -/
theorem gray_whiskerLeft_whiskerLeft {a b c d : C} (X : a ⟶ b) (Y : b ⟶ c) {η θ : c ⟶ d}
    (Θ : η ⟶ θ) : X ⊲ Y ⊲ Θ = eqToHom (Category.assoc X Y η).symm ≫
      (X ≫ Y) ⊲ Θ ≫ eqToHom (Category.assoc X Y θ) := by
  simp [GrayCategory.comp_whiskerLeft]

/-- Whiskering by two 1-cells on the right, folded into their composite. -/
theorem gray_whiskerRight_whiskerRight {a b c d : C} {η θ : a ⟶ b} (Θ : η ⟶ θ)
    (X : b ⟶ c) (Y : c ⟶ d) : Θ ⊳ X ⊳ Y = eqToHom (Category.assoc η X Y) ≫
      Θ ⊳ (X ≫ Y) ≫ eqToHom (Category.assoc θ X Y).symm := by
  simp [GrayCategory.whiskerRight_comp]

/-- A 2-cell whiskered on both sides by equal 1-cells, up to transports. -/
theorem gray_whisk_cancel {a b c d : C} {X X' : a ⟶ b} {η θ : b ⟶ c} {Y Y' : c ⟶ d}
    (hX : X = X') (hY : Y = Y') (Θ : η ⟶ θ) {Q₁ Q₂ R₁ R₂ : a ⟶ d} (p₁ : Q₁ = _) (p₂ : _ = Q₂)
    (q₀ : Q₁ = R₁) (q₁ : R₁ = _) (q₂ : _ = R₂) (q₃ : R₂ = Q₂) :
    eqToHom p₁ ≫ X ⊲ Θ ⊳ Y ≫ eqToHom p₂ =
      eqToHom q₀ ≫ eqToHom q₁ ≫ X' ⊲ Θ ⊳ Y' ≫ eqToHom q₂ ≫ eqToHom q₃ := by
  subst hX hY q₀ q₃; simp

/-- Transports around a 2-cell, regrouped. -/
theorem gray_eqToHom_sandwich {a b : C} {f g f₀ g₀ f₁ g₁ : a ⟶ b} (X : f ⟶ g)
    (p : f₀ = f) (q : g = g₀) (r : f₀ = f₁) (s : f₁ = f) (t : g = g₁) (u : g₁ = g₀) :
    eqToHom p ≫ X ≫ eqToHom q = eqToHom r ≫ (eqToHom s ≫ X ≫ eqToHom t) ≫ eqToHom u := by
  subst p q r t; simp

/-- Transports around an identity cancel. -/
theorem eqToHom_id_sandwich {D : Type*} [Category D] {a b : D} (p : a = b) (q : b = a) :
    eqToHom p ≫ 𝟙 b ≫ eqToHom q = 𝟙 a := by
  subst p; simp

/-- Transports between two composable 3-cells cancel. -/
theorem eqToHom_comp_sandwich {D : Type*} [Category D] {a a' b m c c' : D} (X : a' ⟶ b)
    (Y : b ⟶ c) (p : a = a') (r : b = m) (r' : m = b) (q : c = c') :
    (eqToHom p ≫ X ≫ eqToHom r) ≫ eqToHom r' ≫ Y ≫ eqToHom q = eqToHom p ≫ (X ≫ Y) ≫
      eqToHom q := by
  subst r; simp

/-- Regrouping transports around a 3-cell. -/
theorem eqToHom_sandwich_assoc {D : Type*} [Category D] {a b c d e e' f : D} (X : c ⟶ d)
    (p : a = c) (q : d = f) (p' : a = b) (r : b = c) (s : d = e) (s' : e = e') (t : e' = f) :
    eqToHom p ≫ X ≫ eqToHom q = eqToHom p' ≫ (eqToHom r ≫ (X ≫ eqToHom s) ≫ eqToHom s') ≫
      eqToHom t := by
  subst p' r s s' t; simp

theorem gray_eqToHom_sandwich' {a b : C} {f g f' g' f₀ g₀ f₁ g₁ : a ⟶ b} (X : f ⟶ g) (X' : f' ⟶ g')
    (hf : f = f') (hg : g = g') (hX : X = eqToHom hf ≫ X' ≫ eqToHom hg.symm)
    (p : f₀ = f) (q : g = g₀) (r : f₀ = f₁) (s : f₁ = f') (t : g' = g₁) (u : g₁ = g₀) :
    eqToHom p ≫ X ≫ eqToHom q = eqToHom r ≫ (eqToHom s ≫ X' ≫ eqToHom t) ≫ eqToHom u := by
  subst hf hg p q r t; simp at hX; subst hX; simp

end Gray

section Sesqui

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

@[simp] theorem sesqui_wl₃_eqToHom {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h}
    (p : η = θ) : f ⊴₃ eqToHom p = eqToHom (congrArg (f ⊴ ·) p) := by
  cases p; simp

@[simp] theorem sesqui_eqToHom_wr₃ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (p : η = θ)
    (h : b ⟶ c) : eqToHom p ⊵₃ h = eqToHom (congrArg (· ⊵ h) p) := by
  cases p; simp

/-- **A 3-cell in context**: whiskered by the 1-cells `U` and `V`, then composed with the 2-cells
`A` before and `Bq` after (by the whiskering of the hom Gray category). This is the shape of
`Gens2S.ctx₃`. -/
def cx {a x y b : B} {U : a ⟶ x} {V : y ⟶ b} {S Z : x ⟶ y} {W N N' F : a ⟶ b}
    (A : W ⟶ N) (e₁ : N = (U ≫ S) ≫ V) (e₂ : (U ≫ Z) ≫ V = N') (Bq : N' ⟶ F)
    {φ ψ : S ⟶ Z} (Θ : φ ⟶ ψ) :
    A ≫ ((eqToHom e₁ ≫ ((U ⊴ φ) ⊵ V ≫ eqToHom e₂)) ≫ Bq) ⟶
      A ≫ ((eqToHom e₁ ≫ ((U ⊴ ψ) ⊵ V ≫ eqToHom e₂)) ≫ Bq) :=
  A ⊲ ((eqToHom e₁ ⊲ ((U ⊴₃ Θ) ⊵₃ V ⊳ eqToHom e₂)) ⊳ Bq)

section Cx

variable {a x y b : B} {U : a ⟶ x} {V : y ⟶ b} {S Z : x ⟶ y} {W N N' F : a ⟶ b}
  (A : W ⟶ N) (e₁ : N = (U ≫ S) ≫ V) (e₂ : (U ≫ Z) ≫ V = N') (Bq : N' ⟶ F)

theorem cx_id (φ : S ⟶ Z) : cx A e₁ e₂ Bq (𝟙 φ) = 𝟙 _ := by
  simp [cx]

theorem cx_comp' {φ ψ χ : S ⟶ Z} (Θ : φ ⟶ ψ) (Φ : ψ ⟶ χ) :
    cx A e₁ e₂ Bq (Θ ≫ Φ) = cx A e₁ e₂ Bq Θ ≫ cx A e₁ e₂ Bq Φ := by
  simp [cx]

theorem cx_eqToHom {φ ψ : S ⟶ Z} (p : φ = ψ) :
    cx A e₁ e₂ Bq (eqToHom p) = eqToHom (by rw [p]) := by
  cases p; exact cx_id _ _ _ _ _

end Cx

/-- **A 3-cell in context in context** is the 3-cell in the composite context, up to transports.
The inner context is on `S₀`, inside the outer one; the composite context whiskers by `U ≫ U₁`
and `V₁ ≫ V`, and composes with `A` then the whiskered `A₁` before, and with the whiskered `B₁`
then `Bq` after. -/
theorem cx_comp {a x x' y' y b : B} {U : a ⟶ x} {U₁ : x ⟶ x'} {V₁ : y' ⟶ y} {V : y ⟶ b}
    {S Z : x' ⟶ y'} {S₀ N₁ N₁' F₁ : x ⟶ y} {W N N' F Nb Nb' : a ⟶ b} {Ub : a ⟶ x'}
    {Vb : y' ⟶ b}
    (A₁ : S₀ ⟶ N₁) (e₁' : N₁ = (U₁ ≫ S) ≫ V₁) (e₂' : (U₁ ≫ Z) ≫ V₁ = N₁') (B₁ : N₁' ⟶ F₁)
    (A : W ⟶ N) (e₁ : N = (U ≫ S₀) ≫ V) (e₂ : (U ≫ F₁) ≫ V = N') (Bq : N' ⟶ F)
    (Ab : W ⟶ Nb) (e₁b : Nb = (Ub ≫ S) ≫ Vb) (e₂b : (Ub ≫ Z) ≫ Vb = Nb') (Bb : Nb' ⟶ F)
    (hU : Ub = U ≫ U₁) (hV : Vb = V₁ ≫ V) (c₁ : (U ≫ N₁) ≫ V = Nb) (c₂ : Nb' = (U ≫ N₁') ≫ V)
    (hA : Ab = A ≫ eqToHom e₁ ≫ (U ⊴ A₁) ⊵ V ≫ eqToHom c₁)
    (hB : Bb = eqToHom c₂ ≫ (U ⊴ B₁) ⊵ V ≫ eqToHom e₂ ≫ Bq)
    {φ ψ : S ⟶ Z} (Γ : φ ⟶ ψ) :
    cx Ab e₁b e₂b Bb Γ = eqToHom (by
        subst hU hV c₁ c₂ hA hB e₁ e₁' e₂ e₂'
        simp [comp_wl, wr_comp, wassoc]) ≫ cx A e₁ e₂ Bq (cx A₁ e₁' e₂' B₁ Γ) ≫ eqToHom (by
        subst hU hV c₁ c₂ hA hB e₁ e₁' e₂ e₂'
        simp [comp_wl, wr_comp, wassoc]) := by
  subst hU hV c₁ c₂ hA hB e₁ e₁' e₂ e₂'
  unfold cx
  simp only [eqToHom_refl, GrayCategory.whiskerRight_id,
    comp_wl₃, wr₃_comp, wassoc₃, wl₃_whiskerLeft, wl₃_whiskerRight, wr₃_whiskerLeft,
    wr₃_whiskerRight, wl₃_comp, comp_wr₃, sesqui_wl₃_eqToHom, sesqui_eqToHom_wr₃,
    GrayCategory.whiskerLeft_comp, GrayCategory.comp_whiskerRight, gray_whiskerLeft_whiskerLeft,
    gray_whiskerRight_whiskerRight, GrayCategory.whisker_assoc, gray_whiskerLeft_eqToHom,
    gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  apply gray_whisk_cancel
  · simp
  · simp

end Sesqui

/-! ## Shifted 3-events -/

/-- A 3-event shifted by `j` events and `k` letters. -/
abbrev Ev3.shift (j k : Nat) (e : Ev3) : Ev3 := (e.1 + j, e.2.1 + k, e.2.2)

theorem shiftEvs_eq_map (k : Nat) (es : List Event) :
    shiftEvs k es = es.map (fun e => (e.1 + k, e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

@[simp] theorem length_shiftEvs (k : Nat) (es : List Event) : (shiftEvs k es).length = es.length := by
  simp [shiftEvs_eq_map]

theorem shiftEvs_take (k i : Nat) (es : List Event) :
    (shiftEvs k es).take i = shiftEvs k (es.take i) := by
  simp [shiftEvs_eq_map, List.map_take]

theorem shiftEvs_drop (k i : Nat) (es : List Event) :
    (shiftEvs k es).drop i = shiftEvs k (es.drop i) := by
  simp [shiftEvs_eq_map, List.map_drop]

section Whisk

variable {P : CheckedPres} {a b x y : Nat} {w s U V : Word} {Epre Epost : List Event}

theorem seqOK_take {E : List Event} (h : seqOK P a b w E) (i : Nat) : seqOK P a b w (E.take i) := by
  rw [← List.take_append_drop i E] at h
  exact ((seqOK_append P).mp h).1

/-- The block of a typed 3-event lies inside its event list. -/
theorem ev3At.le {d : Bd3 P} {E : List Event} {e : Ev3} (h : ev3At P d a b w E e) :
    e.1 + d.es.length ≤ E.length := by
  have h0 := congrArg List.length h.2.2.1
  have := h.2.1
  simp only [List.length_take, List.length_drop, length_shiftEvs] at h0
  omega

theorem ev3At.wle {d : Bd3 P} {E : List Event} {e : Ev3} (h : ev3At P d a b w E e) :
    e.2.1 + d.w.length ≤ (seqApply P w (E.take e.1)).length := by
  have h0 := congrArg List.length h.2.2.2.2.2.1
  have := h.2.2.2.1
  simp only [List.length_take, List.length_drop] at h0
  omega

variable (hW : seqApply P w Epre = U ++ s ++ V) (hU : wEnd P a U = some x)
  (hV : wEnd P y V = some b)

include hW in
/-- The words of a shifted event list are the shifted words. -/
theorem seqApply_shiftIn {E : List Event} (hE : seqOK P x y s E) :
    seqApply P w (Epre ++ shiftEvs U.length E) = U ++ seqApply P s E ++ V := by
  rw [seqApply_append, hW]; exact seqApply_whisker P hE

include hW hU hV in
theorem seqOK_shiftIn {E : List Event} (hpre : seqOK P a b w Epre) (hE : seqOK P x y s E)
    (hpost : seqOK P a b (U ++ seqApply P s E ++ V) Epost) :
    seqOK P a b w (Epre ++ (shiftEvs U.length E ++ Epost)) := by
  refine (seqOK_append P).mpr ⟨hpre, (seqOK_append P).mpr ⟨?_, ?_⟩⟩
  · rw [hW]; exact seqOK_whisker P hU hV hE
  · rw [hW, seqApply_whisker P hE]; exact hpost

omit hW hU hV in
theorem take_shiftIn {E₀ : List Event} {i : Nat} (hi : i ≤ E₀.length) :
    (Epre ++ (shiftEvs U.length E₀ ++ Epost)).take (i + Epre.length) =
      Epre ++ shiftEvs U.length (E₀.take i) := by
  rw [Nat.add_comm, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.take_append_of_le_length (by simp; omega), shiftEvs_take]

omit hW hU hV in
theorem drop_shiftIn {E₀ : List Event} {i : Nat} (hi : i ≤ E₀.length) :
    (Epre ++ (shiftEvs U.length E₀ ++ Epost)).drop (i + Epre.length) =
      shiftEvs U.length (E₀.drop i) ++ Epost := by
  rw [Nat.add_comm, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp; omega), shiftEvs_drop]

include hW in
theorem word_shiftIn {E₀ : List Event} (hE : seqOK P x y s E₀) {i : Nat} (hi : i ≤ E₀.length) :
    seqApply P w ((Epre ++ (shiftEvs U.length E₀ ++ Epost)).take (i + Epre.length)) =
      U ++ seqApply P s (E₀.take i) ++ V := by
  rw [take_shiftIn hi]; exact seqApply_shiftIn hW (seqOK_take hE _)

include hW hU hV in
/-- **A shifted 3-event stays typed.** -/
theorem ev3At_whisker {d : Bd3 P} {E₀ : List Event} {e : Ev3} (h : ev3At P d x y s E₀ e)
    (hpre : seqOK P a b w Epre) (hpost : seqOK P a b (U ++ seqApply P s E₀ ++ V) Epost) :
    ev3At P d a b w (Epre ++ (shiftEvs U.length E₀ ++ Epost)) (e.shift Epre.length U.length) := by
  have hle := h.le
  have hwle := h.wle
  obtain ⟨hE, h1, h2, h3, h4, h5, h6⟩ := h
  have hword := word_shiftIn (Epost := Epost) hW hE (i := e.1) (by omega)
  refine ⟨seqOK_shiftIn hW hU hV hpre hE hpost, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · dsimp only [Ev3.shift]
    rw [Nat.add_comm, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega), shiftEvs_drop, shiftEvs_take, h2,
      shiftEvs_shiftEvs]
  · simp only [hword]; simp; omega
  · simp only [hword]
    rw [take_whisker _ _ _ h3, wEnd_append_of P _ hU]; exact h4
  · simp only [hword]
    rw [drop_whisker _ _ _ h3, List.take_append_of_le_length (by simp; omega), h5]
  · simp only [hword]
    rw [show e.2.1 + U.length + d.w.length = (e.2.1 + d.w.length) + U.length by omega,
      drop_whisker _ _ _ hwle, wEnd_append_of P _ h6, hV]

omit hW hU hV in
/-- **A shifted 3-event acts inside its block.** -/
theorem ev3ApplyAt_whisker {d : Bd3 P} {E₀ : List Event} {e : Ev3} (h : ev3At P d x y s E₀ e) :
    ev3ApplyAt P d (Epre ++ (shiftEvs U.length E₀ ++ Epost)) (e.shift Epre.length U.length) =
      Epre ++ (shiftEvs U.length (ev3ApplyAt P d E₀ e) ++ Epost) := by
  have hle := h.le
  dsimp only [ev3ApplyAt, Ev3.shift]
  rw [Nat.add_comm e.1, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.take_append_of_le_length (by simp; omega),
    show Epre.length + e.1 + d.es.length = Epre.length + (e.1 + d.es.length) by omega,
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (by simp; omega)]
  simp only [shiftEvs_take, shiftEvs_drop, shiftEvs_append, shiftEvs_shiftEvs, List.append_assoc]

include hW hU hV in
/-- **Shifted lists of 3-events stay typed and act inside their block.** -/
theorem seq3_whisker {E₀ : List Event} {L₀ : List Ev3} (hpre : seqOK P a b w Epre)
    (hE₀ : seqOK P x y s E₀) (h₀ : seq3OK P x y s E₀ L₀)
    (hpost : seqOK P a b (U ++ seqApply P s E₀ ++ V) Epost) :
    seq3OK P a b w (Epre ++ (shiftEvs U.length E₀ ++ Epost))
        (L₀.map (Ev3.shift Epre.length U.length)) ∧
      seq3Apply P (Epre ++ (shiftEvs U.length E₀ ++ Epost))
          (L₀.map (Ev3.shift Epre.length U.length)) =
        Epre ++ (shiftEvs U.length (seq3Apply P E₀ L₀) ++ Epost) := by
  induction L₀ generalizing E₀ with
  | nil => exact ⟨trivial, rfl⟩
  | cons e L ih =>
    obtain ⟨d, hd, he⟩ := h₀.1
    have hb := ev3At_whisker hW hU hV he hpre hpost
    have happ : ev3Apply P (Epre ++ (shiftEvs U.length E₀ ++ Epost))
        (e.shift Epre.length U.length) =
        Epre ++ (shiftEvs U.length (ev3Apply P E₀ e) ++ Epost) := by
      rw [ev3Apply_eq (e := e.shift _ _) hd, ev3Apply_eq hd]
      exact ev3ApplyAt_whisker he
    have hpost' : seqOK P a b (U ++ seqApply P s (ev3Apply P E₀ e) ++ V) Epost := by
      rw [h₀.1.apply_tgt]; exact hpost
    obtain ⟨ih1, ih2⟩ := ih h₀.1.apply_ok h₀.2 hpost'
    refine ⟨⟨⟨d, hd, hb⟩, ?_⟩, ?_⟩
    · change seq3OK P a b w (ev3Apply P _ (e.shift Epre.length U.length)) _
      rw [happ]; exact ih1
    · change seq3Apply P (ev3Apply P _ (e.shift Epre.length U.length)) _ = _
      rw [happ]; exact ih2

end Whisk

/-! ## Values -/

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B) {a b x y : Nat} {w s U V : Word} {Epre Epost : List Event}
  (hpre : seqOK P a b w Epre) (hW : seqApply P w Epre = U ++ s ++ V) (hU : wEnd P a U = some x)
  (hV : wEnd P y V = some b) (hs : wEnd P x s = some y)

theorem ctx₃_eq_cx {Z F : Word} {E₂ : List Event} (hZ : wEnd P x Z = some y)
    (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)
    {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (Θ : φ ⟶ ψ) :
    G.ctx₃ hpre hU hV hs hZ hW hE₂ hF Θ = cx (G.evalSeq a b w Epre hpre) (G.ctx_e1 hpre hU hV hs hW)
      (G.ctx_e2 hU hV hZ hE₂) (G.evalSeqTo a b _ F E₂ hE₂ hF) Θ := rfl

theorem ctx₃_id {Z F : Word} {E₂ : List Event} (hZ : wEnd P x Z = some y)
    (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)
    (φ : G.evalW x s y hs ⟶ G.evalW x Z y hZ) :
    G.ctx₃ hpre hU hV hs hZ hW hE₂ hF (𝟙 φ) = 𝟙 _ :=
  cx_id _ _ _ _ _

theorem ctx₃_comp {Z F : Word} {E₂ : List Event} (hZ : wEnd P x Z = some y)
    (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)
    {φ ψ χ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (Θ : φ ⟶ ψ) (Φ : ψ ⟶ χ) :
    G.ctx₃ hpre hU hV hs hZ hW hE₂ hF (Θ ≫ Φ) =
      G.ctx₃ hpre hU hV hs hZ hW hE₂ hF Θ ≫ G.ctx₃ hpre hU hV hs hZ hW hE₂ hF Φ :=
  cx_comp' _ _ _ _ _ _

include hW in
/-- The value of events after a shifted block. -/
theorem evalSeq_shiftIn {E E' : List Event} (hE : seqOK P x y s E)
    (hE' : E' = Epre ++ shiftEvs U.length E) (h' : seqOK P a b w E')
    (c : (G.evalW a U x hU ≫ G.evalW x (seqApply P s E) y (seqOK.tgt_end P hE)) ≫
      G.evalW y V b hV = G.evalW a (seqApply P w E') b (seqOK.tgt_end P h')) :
    G.evalSeq a b w E' h' = G.evalSeq a b w Epre hpre ≫ eqToHom (G.ctx_e1 hpre hU hV hs hW) ≫
      (G.evalW a U x hU ⊴ G.evalSeq x y s E hE) ⊵ G.evalW y V b hV ≫ eqToHom c := by
  subst hE'
  rw [G.evalSeq_append w Epre _ h', G.evalSeq_congrW hW _ (seqOK_whisker P hU hV hE),
    G.evalSeq_whisker hU hV hE]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The value of events from a shifted block on. -/
theorem evalSeqTo_shiftIn {W₂ Z F W'' : Word} {E₂ E'' : List Event} (hE₂ : seqOK P x y W₂ E₂)
    (hZ₂ : seqApply P W₂ E₂ = Z) (hZ : wEnd P x Z = some y)
    (hpost : seqOK P a b (U ++ Z ++ V) Epost) (hF : seqApply P (U ++ Z ++ V) Epost = F)
    (hW'' : W'' = U ++ W₂ ++ V) (hE'' : E'' = shiftEvs U.length E₂ ++ Epost)
    (h'' : seqOK P a b W'' E'') (hF'' : seqApply P W'' E'' = F)
    (c : G.evalW a W'' b (seqOK.src_end P h'') =
      (G.evalW a U x hU ≫ G.evalW x W₂ y (seqOK.src_end P hE₂)) ≫ G.evalW y V b hV) :
    G.evalSeqTo a b W'' F E'' h'' hF'' = eqToHom c ≫
      (G.evalW a U x hU ⊴ G.evalSeqTo x y W₂ Z E₂ hE₂ hZ₂) ⊵ G.evalW y V b hV ≫
      eqToHom (G.ctx_e2 hU hV hZ hpost) ≫ G.evalSeqTo a b (U ++ Z ++ V) F Epost hpost hF := by
  subst hW'' hE'' hZ₂
  have hA : seqApply P (U ++ W₂ ++ V) (shiftEvs U.length E₂) = U ++ seqApply P W₂ E₂ ++ V :=
    seqApply_whisker P hE₂
  unfold evalSeqTo
  rw [G.evalSeq_append _ (shiftEvs U.length E₂) Epost h'', G.evalSeq_whisker hU hV hE₂,
    G.evalSeq_congrW hA _ hpost]
  simp only [wl_comp, comp_wr, sesqui_wl_eqToHom, sesqui_eqToHom_wr, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **A 3-cell in context in context**, for the contexts of `ctx₃`: the context on `w` given by
`Epre`, `U`, `V` and `Epost`, around the context on `s` given by `E₁`, `U₁`, `V₁` and `E₂`, is the
context given by `Epre ++ shift E₁`, `U ++ U₁`, `V₁ ++ V` and `shift E₂ ++ Epost`. -/
theorem ctx₃_ctx₃ {x' y' : Nat} {Z F U₁ V₁ S' Z' Ub Vb : Word} {E₁ E₂ E₁b E₂b : List Event}
    (hZ : wEnd P x Z = some y) (hpost : seqOK P a b (U ++ Z ++ V) Epost)
    (hF : seqApply P (U ++ Z ++ V) Epost = F)
    (hE₁ : seqOK P x y s E₁) (hU₁ : wEnd P x U₁ = some x') (hV₁ : wEnd P y' V₁ = some y)
    (hS' : wEnd P x' S' = some y') (hZ' : wEnd P x' Z' = some y')
    (hW₁ : seqApply P s E₁ = U₁ ++ S' ++ V₁) (hE₂ : seqOK P x y (U₁ ++ Z' ++ V₁) E₂)
    (hF₁ : seqApply P (U₁ ++ Z' ++ V₁) E₂ = Z)
    (hE₁b : seqOK P a b w E₁b) (hUb : wEnd P a Ub = some x') (hVb : wEnd P y' Vb = some b)
    (hWb : seqApply P w E₁b = Ub ++ S' ++ Vb) (hE₂b : seqOK P a b (Ub ++ Z' ++ Vb) E₂b)
    (hFb : seqApply P (Ub ++ Z' ++ Vb) E₂b = F)
    (hl₁ : E₁b = Epre ++ shiftEvs U.length E₁) (hlU : Ub = U ++ U₁) (hlV : Vb = V₁ ++ V)
    (hl₂ : E₂b = shiftEvs U.length E₂ ++ Epost)
    {φ ψ : G.evalW x' S' y' hS' ⟶ G.evalW x' Z' y' hZ'} (Γ : φ ⟶ ψ) :
    ∃ p q, G.ctx₃ hE₁b hUb hVb hS' hZ' hWb hE₂b hFb Γ = eqToHom p ≫
      G.ctx₃ hpre hU hV hs hZ hW hpost hF (G.ctx₃ hE₁ hU₁ hV₁ hS' hZ' hW₁ hE₂ hF₁ Γ) ≫
        eqToHom q := by
  subst hl₁ hlU hlV hl₂
  have hUe : G.evalW a (U ++ U₁) x' hUb = G.evalW a U x hU ≫ G.evalW x U₁ x' hU₁ :=
    G.evalW_append U U₁ hU hUb
  have hVe : G.evalW y' (V₁ ++ V) b hVb = G.evalW y' V₁ y hV₁ ≫ G.evalW y V b hV :=
    G.evalW_append V₁ V hV₁ hVb
  have hsE := seqOK.tgt_end P hE₁
  have c₁ : (G.evalW a U x hU ≫ G.evalW x (seqApply P s E₁) y hsE) ≫ G.evalW y V b hV =
      G.evalW a (seqApply P w (Epre ++ shiftEvs U.length E₁)) b (seqOK.tgt_end P hE₁b) :=
    (G.ctx_e1 (E₁ := Epre ++ shiftEvs U.length E₁) hE₁b hU hV hsE
      (seqApply_shiftIn hW hE₁)).symm
  have hW'' : U ++ U₁ ++ Z' ++ (V₁ ++ V) = U ++ (U₁ ++ Z' ++ V₁) ++ V := by simp
  have c₂ : G.evalW a (U ++ U₁ ++ Z' ++ (V₁ ++ V)) b (seqOK.src_end P hE₂b) =
      (G.evalW a U x hU ≫ G.evalW x (U₁ ++ Z' ++ V₁) y (seqOK.src_end P hE₂)) ≫
        G.evalW y V b hV :=
    (G.evalW_congr hW'' _ (by rw [← hW'']; exact seqOK.src_end P hE₂b)).trans
      (G.ctx_e2 hU hV (seqOK.src_end P hE₂) (by rw [← hW'']; exact hE₂b)).symm
  rw [ctx₃_eq_cx, ctx₃_eq_cx, ctx₃_eq_cx]
  exact ⟨_, _, cx_comp _ _ _ _ _ _ _ _ _ _ _ _ hUe hVe c₁ c₂
    (G.evalSeq_shiftIn hpre hW hU hV hs hE₁ rfl hE₁b c₁)
    (G.evalSeqTo_shiftIn hU hV hE₂ hF₁ hZ hpost hF hW'' rfl hE₂b hFb c₂) Γ⟩

end Gens2S

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens3S P B)

/-- The value of a 3-event, from its boundary. -/
theorem evalEv3_eq {a b : Nat} {w F : Word} {E : List Event} {e : Ev3} {d : Bd3 P}
    (h : ev3OK P a b w E e) (hF : seqApply P w E = F) (hd : bd3Ev? P e.2.2 = some d) :
    G.evalEv3 h hF = G.evalEv3At (h.at hd) hF (G.hom3 e.2.2 d hd) ≫
      eqToHom (G.evalSeqTo_congr (ev3Apply_eq hd).symm _ _ _ _) := by
  unfold evalEv3
  split
  · rename_i d' hd'
    obtain rfl := Option.some.inj (hd'.symm.trans hd)
    rfl
  · rename_i hd'
    exact absurd (hd'.symm.trans hd) (by simp)

variable {a b x y : Nat} {w s U V Z F : Word} {Epre Epost : List Event}
  (hpre : seqOK P a b w Epre) (hW : seqApply P w Epre = U ++ s ++ V) (hU : wEnd P a U = some x)
  (hV : wEnd P y V = some b) (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y)
  (hpost : seqOK P a b (U ++ Z ++ V) Epost) (hF : seqApply P (U ++ Z ++ V) Epost = F)

/-- **A shifted 3-event has the value of the 3-event in context.** -/
theorem evalEv3_whisker {E₀ Eb : List Event} {e : Ev3} (h₀ : ev3OK P x y s E₀ e)
    (hZ₀ : seqApply P s E₀ = Z) (hEb : Eb = Epre ++ (shiftEvs U.length E₀ ++ Epost))
    (hb : ev3OK P a b w Eb (e.shift Epre.length U.length)) (hbF : seqApply P w Eb = F) :
    G.evalEv3 hb hbF = eqToHom (by
        subst hEb
        exact G.evalSeqTo_ctx hpre hU hV hs hZ hW hpost hF h₀.ok hZ₀ _ _) ≫
      G.ctx₃ hpre hU hV hs hZ hW hpost hF (G.evalEv3 h₀ hZ₀) ≫ eqToHom (by
        subst hEb
        obtain ⟨d, hd, he⟩ := id h₀
        have hl : ev3Apply P (Epre ++ (shiftEvs U.length E₀ ++ Epost)) (e.shift Epre.length U.length) =
            Epre ++ (shiftEvs U.length (ev3Apply P E₀ e) ++ Epost) := by
          rw [ev3Apply_eq (e := e.shift _ _) hd, ev3Apply_eq hd]; exact ev3ApplyAt_whisker he
        exact (G.evalSeqTo_ctx hpre hU hV hs hZ hW hpost hF h₀.apply_ok
          (h₀.apply_tgt.trans hZ₀) (hl ▸ hb.apply_ok) (hl ▸ (hb.apply_tgt.trans hbF))).symm.trans
          (G.evalSeqTo_congr hl.symm _ _ _ _)) := by
  subst hEb
  obtain ⟨d, hd, he⟩ := id h₀
  have hb' := hb.at hd
  have hle := he.le
  have hwle := he.wle
  have hword := word_shiftIn (Epost := Epost) hW he.1 he.2.1
  have hl₁ := take_shiftIn (Epre := Epre) (U := U) (Epost := Epost) he.2.1
  have hlU : (seqApply P w ((Epre ++ (shiftEvs U.length E₀ ++ Epost)).take (e.1 + Epre.length))).take
      (e.2.1 + U.length) = U ++ (seqApply P s (E₀.take e.1)).take e.2.1 := by
    rw [hword, take_whisker _ _ _ he.2.2.2.1]
  have hlV : (seqApply P w ((Epre ++ (shiftEvs U.length E₀ ++ Epost)).take (e.1 + Epre.length))).drop
      (e.2.1 + U.length + d.w.length) =
      (seqApply P s (E₀.take e.1)).drop (e.2.1 + d.w.length) ++ V := by
    rw [hword, show e.2.1 + U.length + d.w.length = (e.2.1 + d.w.length) + U.length by omega,
      drop_whisker _ _ _ hwle]
  have hl₂ : (Epre ++ (shiftEvs U.length E₀ ++ Epost)).drop (e.1 + Epre.length + d.es.length) =
      shiftEvs U.length (E₀.drop (e.1 + d.es.length)) ++ Epost := by
    rw [show e.1 + Epre.length + d.es.length = (e.1 + d.es.length) + Epre.length by omega]
    exact drop_shiftIn hle
  rw [G.evalEv3_eq hb hbF hd, G.evalEv3_eq h₀ hZ₀ hd]
  unfold Gens2S.evalEv3At
  dsimp only
  obtain ⟨p, q, hc⟩ := G.ctx₃_ctx₃ hpre hW hU hV hs hZ hpost hF he.pre he.hU he.hV
    (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) he.word ((he.after _ d.ok) ▸ he.post)
    (by rw [← he.after _ d.ok, ← hZ₀]; conv_rhs => rw [he.split]
        simp only [seqApply_append])
    hb'.pre hb'.hU hb'.hV hb'.word ((hb'.after _ d.ok) ▸ hb'.post)
    (by rw [← hb'.after _ d.ok, ← hbF]; conv_rhs => rw [hb'.split]
        simp only [seqApply_append])
    hl₁ hlU hlV hl₂ (G.hom3 e.2.2 d hd)
  rw [hc]
  simp only [Gens2S.ctx₃_eq_cx, cx_comp', cx_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  erw [G.ctx₃_eq_cx hpre hW hU hV hs hZ hpost hF]
  erw [cx_comp', cx_eqToHom]
  apply eqToHom_sandwich_assoc

/-- **A shifted list of 3-events has the value of the list in context.** -/
theorem evalSeq3_whisker {E₀ Eb : List Event} {L₀ : List Ev3} (hE₀ : seqOK P x y s E₀)
    (h₀ : seq3OK P x y s E₀ L₀) (hZ₀ : seqApply P s E₀ = Z)
    (hEb : Eb = Epre ++ (shiftEvs U.length E₀ ++ Epost)) (hbE : seqOK P a b w Eb)
    (hb : seq3OK P a b w Eb (L₀.map (Ev3.shift Epre.length U.length)))
    (hbF : seqApply P w Eb = F) :
    ∃ p q, G.evalSeq3 Eb hbE hbF _ hb = eqToHom p ≫
      G.ctx₃ hpre hU hV hs hZ hW hpost hF (G.evalSeq3 E₀ hE₀ hZ₀ L₀ h₀) ≫ eqToHom q := by
  induction L₀ generalizing E₀ Eb with
  | nil =>
    subst hEb
    refine ⟨G.evalSeqTo_ctx hpre hU hV hs hZ hW hpost hF hE₀ hZ₀ _ _,
      (G.evalSeqTo_ctx hpre hU hV hs hZ hW hpost hF hE₀ hZ₀ _ _).symm, ?_⟩
    change 𝟙 _ = _ ≫ G.ctx₃ hpre hU hV hs hZ hW hpost hF (𝟙 _) ≫ _
    rw [G.ctx₃_id hpre hW hU hV hs hZ hpost hF]
    exact (eqToHom_id_sandwich _ _).symm
  | cons e L ih =>
    subst hEb
    obtain ⟨d, hd, he⟩ := id h₀.1
    have happ : ev3Apply P (Epre ++ (shiftEvs U.length E₀ ++ Epost))
        (e.shift Epre.length U.length) =
        Epre ++ (shiftEvs U.length (ev3Apply P E₀ e) ++ Epost) := by
      rw [ev3Apply_eq (e := e.shift _ _) hd, ev3Apply_eq hd]
      exact ev3ApplyAt_whisker he
    obtain ⟨p', q', hc⟩ := ih h₀.1.apply_ok h₀.2 (h₀.1.apply_tgt.trans hZ₀) happ
      hb.1.apply_ok hb.2 (hb.1.apply_tgt.trans hbF)
    have hw := G.evalEv3_whisker hpre hW hU hV hs hZ hpost hF h₀.1 hZ₀ rfl hb.1 hbF
    refine ⟨G.evalSeqTo_ctx hpre hU hV hs hZ hW hpost hF hE₀ hZ₀ _ _, q', ?_⟩
    change G.evalEv3 hb.1 hbF ≫ G.evalSeq3 _ hb.1.apply_ok (hb.1.apply_tgt.trans hbF) _ hb.2 =
      _ ≫ G.ctx₃ hpre hU hV hs hZ hW hpost hF (G.evalEv3 h₀.1 hZ₀ ≫
        G.evalSeq3 _ h₀.1.apply_ok (h₀.1.apply_tgt.trans hZ₀) L h₀.2) ≫ _
    rw [hw, hc, G.ctx₃_comp hpre hW hU hV hs hZ hpost hF]
    apply eqToHom_comp_sandwich


end Gens3S

end Diagram.Internal.Eval
