module

public import Diagram.Internal.Eval.MergeValS
public import Diagram.Internal.Eval.Ev3Whisker

/-!
# Diagram.Internal.Eval.GrayCohS — far-apart 3-cells interchange up to a 4-cell
(PLAN §7.1 K1, `n = 4`)

In a Gray category two 3-cells on disjoint stretches of an event list commute
(`Gens2G.far_comm`, `Eval.GrayCoh`): the hom 2-categories are strict. In a Gray-enriched
sesquicategory the homs are Gray categories, so the two orders differ by an invertible 4-cell,
the interchanger of the hom Gray category. This is the value of the interchanger of two 3-events
of a 3-slice of a 4-diagram.

* `grayWL₃Iso`, `grayWR₃Iso`: an invertible 3-cell of a Gray category whiskered by a 1-cell.
* `conjIso`: an invertible 2-cell between transported 1-cells, in a strict bicategory.
* `grayFarIso`: in an arbitrary Gray category, `A ⊲ (θ₁ ⊳ K)` then `M' ⊲ (θ₂ ⊳ D)` against
  `M ⊲ (θ₂ ⊳ D)` then `A ⊲ (θ₁ ⊳ K')`, with their transports: the interchanger of `θ₁ ⊳ C` and
  `θ₂`, whiskered by `A` and `D`.
* `Gens2S.farIchg`: **far-apart 3-cells interchange**: a 3-cell on `X` and one on `Y` in an event
  context (`inCtx`), with the events `C` between them, in either order, as an invertible 4-cell.
* `Gens2S.evalEv3At_inCtx`: the value of a 3-event is the value of the 3-event on its own stretch
  of events (`ev3At.stretch`), in the context of the events before and after it.
* `pair_ok₂`, `pair_ok₁`, `pair_end`: a 3-event `e₁` and a 3-event `e₂` right of the target
  stretch of `e₁` can be applied in the other order, and both orders end at the same event list.
* `Gens2S.ichgEv3`: **the interchanger of two 3-events**: the values of the two orders, related by
  an invertible 4-cell (`farIchg`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

section Abstract

variable {C : Type u} [Category.{v} C] [GrayCategory.{w₃, w₂, v} C]

/-- Left whiskering of an invertible 3-cell by a 1-cell, in a Gray category. -/
def grayWL₃Iso {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (i : η ≅ θ) :
    f ⊲ η ≅ f ⊲ θ where
  hom := f ⊲₃ i.hom
  inv := f ⊲₃ i.inv
  hom_inv_id := by rw [← whiskerLeft₃_comp]; simp
  inv_hom_id := by rw [← whiskerLeft₃_comp]; simp

/-- Right whiskering of an invertible 3-cell by a 1-cell, in a Gray category. -/
def grayWR₃Iso {a b c : C} {f g : a ⟶ b} {η θ : f ⟶ g} (i : η ≅ θ) (h : b ⟶ c) :
    η ⊳ h ≅ θ ⊳ h where
  hom := i.hom ⊳₃ h
  inv := i.inv ⊳₃ h
  hom_inv_id := by rw [← comp_whiskerRight₃]; simp
  inv_hom_id := by rw [← comp_whiskerRight₃]; simp

/-- An invertible 2-cell between two 1-cells, conjugated by transports. -/
def conjIso {𝒞 : Type*} [Bicategory 𝒞] [Bicategory.Strict 𝒞] {X Y : 𝒞} {S T : X ⟶ Y}
    {Z Z' : 𝒞} (p : Z = X) (q : Y = Z') (i : S ≅ T) :
    eqToHom p ≫ S ≫ eqToHom q ≅ eqToHom p ≫ T ≫ eqToHom q :=
  Bicategory.whiskerLeftIso (eqToHom p) (Bicategory.whiskerRightIso i (eqToHom q))

/-- The first order of two far-apart 3-cells, as the source of their interchanger. -/
theorem grayFar_src {V₀ V₁ V₂ V₃ V₄ V₅ : C} (A : V₀ ⟶ V₁) {X X' : V₁ ⟶ V₂} (θ₁ : X ⟶ X')
    (Cm : V₂ ⟶ V₃) {Y Y' : V₃ ⟶ V₄} (θ₂ : Y ⟶ Y') (D : V₄ ⟶ V₅)
    {K : V₂ ⟶ V₅} (k : K = Cm ≫ Y ≫ D) {M' : V₀ ⟶ V₃} (m' : M' = A ≫ X' ≫ Cm)
    {T₀ T₁ T₁' T₃' : V₀ ⟶ V₅}
    (t₀ : T₀ = A ≫ X ≫ K) (t₁ : T₁ = A ≫ X' ≫ K) (t₁' : T₁' = M' ≫ Y ≫ D)
    (t₃' : T₃' = M' ≫ Y' ≫ D) (c₁ : T₁ = T₁')
    (p : T₀ = A ≫ ((X ≫ Cm) ≫ Y) ≫ D) (q : A ≫ ((X' ≫ Cm) ≫ Y') ≫ D = T₃') :
    (eqToHom t₀ ≫ A ⊲ (θ₁ ⊳ K) ≫ eqToHom t₁.symm) ≫ eqToHom c₁ ≫
        (eqToHom t₁' ≫ M' ⊲ (θ₂ ⊳ D) ≫ eqToHom t₃'.symm) =
      eqToHom p ≫ A ⊲ ((θ₁ ⊳ Cm) ⊳ Y ≫ (X' ≫ Cm) ⊲ θ₂) ⊳ D ≫ eqToHom q := by
  subst k m' t₀ t₁ t₁' t₃'
  simp only [whiskerRight_comp, comp_whiskerLeft, whisker_assoc, whiskerLeft_comp,
    comp_whiskerRight, gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The second order of two far-apart 3-cells, as the target of their interchanger. -/
theorem grayFar_tgt {V₀ V₁ V₂ V₃ V₄ V₅ : C} (A : V₀ ⟶ V₁) {X X' : V₁ ⟶ V₂} (θ₁ : X ⟶ X')
    (Cm : V₂ ⟶ V₃) {Y Y' : V₃ ⟶ V₄} (θ₂ : Y ⟶ Y') (D : V₄ ⟶ V₅)
    {K' : V₂ ⟶ V₅} (k' : K' = Cm ≫ Y' ≫ D) {M : V₀ ⟶ V₃} (m : M = A ≫ X ≫ Cm)
    {T₀ T₀' T₂ T₂' T₃ : V₀ ⟶ V₅}
    (t₀' : T₀' = M ≫ Y ≫ D) (t₂ : T₂ = A ≫ X ≫ K') (t₂' : T₂' = M ≫ Y' ≫ D)
    (t₃ : T₃ = A ≫ X' ≫ K') (c₀ : T₀ = T₀') (c₂ : T₂' = T₂)
    (p : T₀ = A ≫ ((X ≫ Cm) ≫ Y) ≫ D) (q : A ≫ ((X' ≫ Cm) ≫ Y') ≫ D = T₃) :
    eqToHom c₀ ≫ (eqToHom t₀' ≫ M ⊲ (θ₂ ⊳ D) ≫ eqToHom t₂'.symm) ≫ eqToHom c₂ ≫
        (eqToHom t₂ ≫ A ⊲ (θ₁ ⊳ K') ≫ eqToHom t₃.symm) =
      eqToHom p ≫ A ⊲ ((X ≫ Cm) ⊲ θ₂ ≫ (θ₁ ⊳ Cm) ⊳ Y') ⊳ D ≫ eqToHom q := by
  subst k' m t₀' t₂ t₂' t₃
  simp only [whiskerRight_comp, comp_whiskerLeft, whisker_assoc, whiskerLeft_comp,
    comp_whiskerRight, gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **Far-apart 3-cells interchange**, in a Gray category, with transports: the interchanger of
`θ₁ ⊳ C` and `θ₂`, whiskered by `A` and `D`. -/
def grayFarIso {V₀ V₁ V₂ V₃ V₄ V₅ : C} (A : V₀ ⟶ V₁) {X X' : V₁ ⟶ V₂} (θ₁ : X ⟶ X')
    (Cm : V₂ ⟶ V₃) {Y Y' : V₃ ⟶ V₄} (θ₂ : Y ⟶ Y') (D : V₄ ⟶ V₅)
    {K K' : V₂ ⟶ V₅} (k : K = Cm ≫ Y ≫ D) (k' : K' = Cm ≫ Y' ≫ D)
    {M M' : V₀ ⟶ V₃} (m : M = A ≫ X ≫ Cm) (m' : M' = A ≫ X' ≫ Cm)
    {T₀ T₀' T₁ T₁' T₂ T₂' T₃ T₃' : V₀ ⟶ V₅}
    (t₀ : T₀ = A ≫ X ≫ K) (t₀' : T₀' = M ≫ Y ≫ D) (t₁ : T₁ = A ≫ X' ≫ K)
    (t₁' : T₁' = M' ≫ Y ≫ D) (t₂ : T₂ = A ≫ X ≫ K') (t₂' : T₂' = M ≫ Y' ≫ D)
    (t₃ : T₃ = A ≫ X' ≫ K') (t₃' : T₃' = M' ≫ Y' ≫ D)
    (c₀ : T₀ = T₀') (c₁ : T₁ = T₁') (c₂ : T₂' = T₂) (c₃ : T₃' = T₃) :
    (eqToHom t₀ ≫ A ⊲ (θ₁ ⊳ K) ≫ eqToHom t₁.symm) ≫ eqToHom c₁ ≫
        (eqToHom t₁' ≫ M' ⊲ (θ₂ ⊳ D) ≫ eqToHom t₃'.symm) ≫ eqToHom c₃ ≅
      eqToHom c₀ ≫ (eqToHom t₀' ≫ M ⊲ (θ₂ ⊳ D) ≫ eqToHom t₂'.symm) ≫ eqToHom c₂ ≫
        (eqToHom t₂ ≫ A ⊲ (θ₁ ⊳ K') ≫ eqToHom t₃.symm) :=
  have p : T₀ = A ≫ ((X ≫ Cm) ≫ Y) ≫ D := by rw [t₀, k]; simp
  have q : A ≫ ((X' ≫ Cm) ≫ Y') ≫ D = T₃ := by rw [t₃, k']; simp
  eqToIso (by
      have h := congrArg (· ≫ eqToHom c₃)
        (grayFar_src A θ₁ Cm θ₂ D k m' t₀ t₁ t₁' t₃' c₁ p (q.trans c₃.symm))
      simp only [Category.assoc, eqToHom_trans] at h ⊢
      exact h) ≪≫
    conjIso p q (grayWL₃Iso A (grayWR₃Iso (interchange (θ₁ ⊳ Cm) θ₂) D)) ≪≫
    eqToIso (grayFar_tgt A θ₁ Cm θ₂ D k' m t₀' t₂ t₂' t₃ c₀ c₂ p q).symm

/-- A 3-cell in an event context, against the same 3-cell on its own stretch of events (in the
trivial event context) whiskered by the event context, with transports. -/
theorem gray_stretch {V₀ V₁ V₂ V₂' V₃ : C} (A : V₀ ⟶ V₁) {S S' : V₁ ⟶ V₂} (θ : S ⟶ S')
    (K : V₂ ⟶ V₃) {A' : V₀ ⟶ V₁} (hA : A' = A) {I : V₁ ⟶ V₁} (hI : I = 𝟙 V₁)
    {J : V₂ ⟶ V₂'} (j : V₂ = V₂') (hJ : J = eqToHom j) {K' : V₂' ⟶ V₃}
    (hK : K' = eqToHom j.symm ≫ K) {T₀ T₁ L₀ L₁ : V₀ ⟶ V₃} (p₁ : T₀ = A ≫ S ≫ K)
    (p₂ : A ≫ S' ≫ K = T₁) {X X' Y : V₁ ⟶ V₂'} (r₁ : X = I ≫ S ≫ J) (r₂ : I ≫ S' ≫ J = Y)
    (r₃ : Y = X') (s₁ : L₀ = A' ≫ X ≫ K') (s₂ : A' ≫ X' ≫ K' = L₁) (q₁ : T₀ = L₀)
    (q₂ : L₁ = T₁) :
    eqToHom p₁ ≫ A ⊲ (θ ⊳ K) ≫ eqToHom p₂ =
      eqToHom q₁ ≫ (eqToHom s₁ ≫
        A' ⊲ (((eqToHom r₁ ≫ I ⊲ (θ ⊳ J) ≫ eqToHom r₂) ≫ eqToHom r₃) ⊳ K') ≫
        eqToHom s₂) ≫ eqToHom q₂ := by
  subst j
  rw [eqToHom_refl] at hJ
  rw [eqToHom_refl, Category.id_comp] at hK
  subst hA hI hJ hK
  subst p₁ p₂ r₁ r₂ r₃ s₁ s₂
  simp only [GrayCategory.id_whiskerLeft, GrayCategory.whiskerRight_id, eqToHom_refl,
    Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
    gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

end Abstract

/-! ## A 3-event as a 3-cell in an event context -/

section Ev3Ctx

variable {P : CheckedPres} {a b : Nat} {w : Word} {E : List Event} {e : Ev3} {d : Bd3 P}
  (h : ev3At P d a b w E e)
include h

/-- A 3-event on its own stretch of events: the generator at `(0, k)` on the shifted source
events, on the word at the 3-event. -/
theorem ev3At.stretch : ev3At P d a b (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es)
    (0, e.2.1, e.2.2) := by
  refine ⟨h.mid, Nat.zero_le _, ?_, h.2.2.2.1, h.hU, h.2.2.2.2.2.1, h.hV⟩
  rw [List.drop_zero, List.take_of_length_le (by simp)]

omit h in
theorem stretch_apply : ev3ApplyAt P d (shiftEvs e.2.1 d.es) (0, e.2.1, e.2.2) =
    shiftEvs e.2.1 d.es' := by
  simp only [ev3ApplyAt, List.take_zero, List.nil_append, Nat.zero_add]
  rw [List.drop_of_length_le (by simp), List.append_nil]

/-- The shifted target events of a 3-event are typed on the word at the 3-event. -/
theorem ev3At.mid' : seqOK P a b (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es') :=
  seqOK_shift_of h.word h.len h.hU h.hV d.ok'

theorem ev3At.hF₂ {F : Word} (hF : seqApply P w E = F) :
    seqApply P (seqApply P (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es))
      (E.drop (e.1 + d.es.length)) = F := by
  rw [← hF]
  conv_rhs => rw [h.split]
  simp only [seqApply_append]

end Ev3Ctx

/-! ## Two 3-events on disjoint stretches -/

section Pair

variable {P : CheckedPres} {a b : Nat} {w : Word} {d : Bd3 P}

/-- A 3-event at the end of a prefix of the event list, from its source events shifted after
the prefix and the conditions on the word there. -/
theorem ev3At_of_split {Pre Post : List Event} {k i : Nat}
    (hE : seqOK P a b w (Pre ++ (shiftEvs k d.es ++ Post)))
    (hk : k ≤ (seqApply P w Pre).length) (hU : wEnd P a ((seqApply P w Pre).take k) = some d.a)
    (hw : ((seqApply P w Pre).drop k).take d.w.length = d.w)
    (hV : wEnd P d.b ((seqApply P w Pre).drop (k + d.w.length)) = some b) :
    ev3At P d a b w (Pre ++ (shiftEvs k d.es ++ Post)) (Pre.length, k, i) := by
  refine ⟨hE, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.take_left', List.drop_left'] <;>
    try (first | exact hk | exact hU | exact hw | exact hV)
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

variable {d₁ d₂ : Bd3 P} {E : List Event} {e₁ e₂ : Ev3}
  (h₁ : ev3At P d₁ a b w E e₁) (h₂ : ev3At P d₂ a b w (ev3ApplyAt P d₁ E e₁) e₂)
  (hj : e₁.1 + d₁.es'.length ≤ e₂.1)

/-- The events between the two stretches. -/
abbrev pairC (d₁ : Bd3 P) (E : List Event) (e₁ e₂ : Ev3) : List Event :=
  (E.drop (e₁.1 + d₁.es.length)).take (e₂.1 - e₁.1 - d₁.es'.length)

/-- The events after the second stretch. -/
abbrev pairE₃ (d₁ d₂ : Bd3 P) (E : List Event) (e₁ e₂ : Ev3) : List Event :=
  (E.drop (e₁.1 + d₁.es.length)).drop (e₂.1 - e₁.1 - d₁.es'.length + d₂.es.length)

/-- The second 3-event, before the first. -/
abbrev pairE₂' (d₁ : Bd3 P) (e₂ : Ev3) : Ev3 :=
  (e₂.1 + d₁.es.length - d₁.es'.length, e₂.2)

include h₁ h₂ hj

omit h₂ hj in
theorem pair_take₁ : (E.take e₁.1).length = e₁.1 := by
  have := h₁.2.1; simp; omega

omit h₂ in
theorem pair_take₂ : (ev3ApplyAt P d₁ E e₁).take e₂.1 =
    E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es' ++ pairC d₁ E e₁ e₂) := by
  have hl := pair_take₁ h₁
  have h0 : (E.take e₁.1).length ≤ e₂.1 := by omega
  have h0' : (shiftEvs e₁.2.1 d₁.es').length ≤ e₂.1 - e₁.1 := by
    rw [length_shiftEvs]; omega
  simp only [ev3ApplyAt, pairC, List.take_append, List.take_of_length_le h0,
    List.take_of_length_le h0', length_shiftEvs, hl, Nat.sub_sub]

omit h₂ in
theorem pair_drop₂ : (ev3ApplyAt P d₁ E e₁).drop e₂.1 =
    (E.drop (e₁.1 + d₁.es.length)).drop (e₂.1 - e₁.1 - d₁.es'.length) := by
  have hl := pair_take₁ h₁
  have h0 : (E.take e₁.1).length ≤ e₂.1 := by omega
  have h0' : (shiftEvs e₁.2.1 d₁.es').length ≤ e₂.1 - e₁.1 := by
    rw [length_shiftEvs]; omega
  simp only [ev3ApplyAt, List.drop_append, List.drop_eq_nil_of_le h0,
    List.drop_eq_nil_of_le h0', length_shiftEvs, hl, Nat.sub_sub, List.nil_append]

/-- The event list in five parts: before, the first stretch, between, the second stretch, and
after. -/
theorem pair_split : E = E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es ++ (pairC d₁ E e₁ e₂ ++
    (shiftEvs e₂.2.1 d₂.es ++ pairE₃ d₁ d₂ E e₁ e₂))) := by
  have h3 := h₂.2.2.1
  rw [pair_drop₂ h₁ hj] at h3
  conv_lhs => rw [h₁.split]
  congr 2
  conv_lhs => rw [← List.take_append_drop (e₂.1 - e₁.1 - d₁.es'.length)
    (E.drop (e₁.1 + d₁.es.length))]
  congr 1
  conv_lhs => rw [← List.take_append_drop d₂.es.length
    ((E.drop (e₁.1 + d₁.es.length)).drop (e₂.1 - e₁.1 - d₁.es'.length))]
  rw [h3, List.drop_drop]

/-- The event list after the first 3-event, in five parts. -/
theorem pair_split' : ev3ApplyAt P d₁ E e₁ = E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es' ++
    (pairC d₁ E e₁ e₂ ++ (shiftEvs e₂.2.1 d₂.es ++ pairE₃ d₁ d₂ E e₁ e₂))) := by
  conv_lhs => rw [ev3ApplyAt]
  congr 2
  conv_lhs => rw [pair_split h₁ h₂ hj]
  rw [← List.append_assoc, List.drop_left' (by simp [pair_take₁ h₁])]

omit h₂ in
/-- The events after the second stretch, after the first 3-event. -/
theorem pair_drop₃ : (ev3ApplyAt P d₁ E e₁).drop (e₂.1 + d₂.es.length) =
    pairE₃ d₁ d₂ E e₁ e₂ := by
  rw [← List.drop_drop, pair_drop₂ h₁ hj, List.drop_drop]

omit h₂ in
/-- The word at the second 3-event, after the first. -/
theorem pair_word : seqApply P w ((ev3ApplyAt P d₁ E e₁).take e₂.1) =
    seqApply P (seqApply P (seqApply P w (E.take e₁.1)) (shiftEvs e₁.2.1 d₁.es))
      (pairC d₁ E e₁ e₂) := by
  rw [pair_take₂ h₁ hj, seqApply_append, seqApply_append, h₁.after_eq]

/-- The event list in the order of the second 3-event first: before it, and after it. -/
theorem pair_split₂ : E = (E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es ++ pairC d₁ E e₁ e₂)) ++
    (shiftEvs e₂.2.1 d₂.es ++ pairE₃ d₁ d₂ E e₁ e₂) := by
  conv_lhs => rw [pair_split h₁ h₂ hj]
  simp only [List.append_assoc]

theorem pair_len : (E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es ++ pairC d₁ E e₁ e₂)).length =
    e₂.1 + d₁.es.length - d₁.es'.length := by
  have hE := h₁.2.1
  have h2 := h₂.2.1
  have hd := h₁.2.2.1
  have hdl := congrArg List.length hd
  simp only [ev3ApplyAt, List.length_append, length_shiftEvs, List.length_take,
    List.length_drop] at h2 hdl ⊢
  omega

omit h₁ h₂ hj in
theorem take_drop_of_split {E' Pre Y Post : List Event} (h : E' = Pre ++ (Y ++ Post)) :
    E'.take Pre.length = Pre ∧ E'.drop (Pre.length + Y.length) = Post := by
  subst h; simp

omit h₁ h₂ hj in
theorem take_drop_of_split' {E' Pre Y Post : List Event} {n m : Nat}
    (h : E' = Pre ++ (Y ++ Post)) (hn : Pre.length = n) (hm : Y.length = m) :
    E'.take n = Pre ∧ E'.drop (n + m) = Post := by
  subst hn hm; exact take_drop_of_split h

/-- **The second 3-event comes first**: it is typed on the event list before the first. -/
theorem pair_ok₂ : ev3At P d₂ a b w E (pairE₂' d₁ e₂) := by
  have hs := pair_split₂ h₁ h₂ hj
  have hlen := pair_len h₁ h₂ hj
  have hw := pair_word h₁ hj
  have hok := h₁.1
  have hk := h₂.2.2.2.1
  have hU := h₂.hU
  have hwd := h₂.2.2.2.2.2.1
  have hV := h₂.hV
  rw [hw, ← seqApply_append, ← seqApply_append] at hk hU hwd hV
  have e : pairE₂' d₁ e₂ =
      ((E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es ++ pairC d₁ E e₁ e₂)).length, e₂.2.1, e₂.2.2) := by
    rw [hlen]
  rw [e]
  generalize E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es ++ pairC d₁ E e₁ e₂) = Pre at hs hk hU hwd hV
  generalize pairE₃ d₁ d₂ E e₁ e₂ = Post at hs
  rw [hs] at hok ⊢
  exact ev3At_of_split hok hk hU hwd hV

/-- The event list after the second 3-event, applied first. -/
theorem pair_apply₂ : ev3ApplyAt P d₂ E (pairE₂' d₁ e₂) =
    (E.take e₁.1 ++ (shiftEvs e₁.2.1 d₁.es ++ pairC d₁ E e₁ e₂)) ++
      (shiftEvs e₂.2.1 d₂.es' ++ pairE₃ d₁ d₂ E e₁ e₂) := by
  have hs := take_drop_of_split (pair_split₂ h₁ h₂ hj)
  simp only [ev3ApplyAt]
  rw [← pair_len h₁ h₂ hj, hs.1, ← length_shiftEvs e₂.2.1 d₂.es, hs.2]

theorem pair_apply₂' : ev3ApplyAt P d₂ E (pairE₂' d₁ e₂) = E.take e₁.1 ++
    (shiftEvs e₁.2.1 d₁.es ++ (pairC d₁ E e₁ e₂ ++ (shiftEvs e₂.2.1 d₂.es' ++
      pairE₃ d₁ d₂ E e₁ e₂))) := by
  rw [pair_apply₂ h₁ h₂ hj]; simp only [List.append_assoc]

/-- **The first 3-event comes second**: it is typed on the event list after the second. -/
theorem pair_ok₁ : ev3At P d₁ a b w (ev3ApplyAt P d₂ E (pairE₂' d₁ e₂)) e₁ := by
  have hok := (pair_ok₂ h₁ h₂ hj).apply_ok
  have e := pair_apply₂' h₁ h₂ hj
  rw [e] at hok ⊢
  have := ev3At_of_split (i := e₁.2.2) hok h₁.2.2.2.1 h₁.hU h₁.2.2.2.2.2.1 h₁.hV
  rwa [pair_take₁ h₁] at this

omit h₂ in
/-- The event list after both 3-events, in five parts. -/
theorem pair_apply₁₂ : ev3ApplyAt P d₂ (ev3ApplyAt P d₁ E e₁) e₂ = E.take e₁.1 ++
    (shiftEvs e₁.2.1 d₁.es' ++ (pairC d₁ E e₁ e₂ ++ (shiftEvs e₂.2.1 d₂.es' ++
      pairE₃ d₁ d₂ E e₁ e₂))) := by
  rw [ev3ApplyAt, pair_take₂ h₁ hj, pair_drop₃ h₁ hj]
  simp only [List.append_assoc]

/-- The typing of the five parts. -/
theorem pair_oks {F : Word} (hF : seqApply P w E = F) :
    seqOK P a b w (E.take e₁.1) ∧
    seqOK P a b (seqApply P w (E.take e₁.1)) (shiftEvs e₁.2.1 d₁.es) ∧
    seqOK P a b (seqApply P (seqApply P w (E.take e₁.1)) (shiftEvs e₁.2.1 d₁.es))
      (pairC d₁ E e₁ e₂) ∧
    seqOK P a b (seqApply P (seqApply P (seqApply P w (E.take e₁.1)) (shiftEvs e₁.2.1 d₁.es))
      (pairC d₁ E e₁ e₂)) (shiftEvs e₂.2.1 d₂.es) ∧
    seqOK P a b (seqApply P (seqApply P (seqApply P (seqApply P w (E.take e₁.1))
      (shiftEvs e₁.2.1 d₁.es)) (pairC d₁ E e₁ e₂)) (shiftEvs e₂.2.1 d₂.es))
      (pairE₃ d₁ d₂ E e₁ e₂) ∧
    seqApply P (seqApply P (seqApply P (seqApply P (seqApply P w (E.take e₁.1))
      (shiftEvs e₁.2.1 d₁.es)) (pairC d₁ E e₁ e₂)) (shiftEvs e₂.2.1 d₂.es))
      (pairE₃ d₁ d₂ E e₁ e₂) = F := by
  have hE := h₁.1
  have hs := pair_split h₁ h₂ hj
  rw [hs] at hE
  rw [hs] at hF
  simp only [seqOK_append, seqApply_append] at hE hF
  exact ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2, hF⟩

/-- The two orders end at the same event list. -/
theorem pair_end : ev3ApplyAt P d₁ (ev3ApplyAt P d₂ E (pairE₂' d₁ e₂)) e₁ =
    ev3ApplyAt P d₂ (ev3ApplyAt P d₁ E e₁) e₂ := by
  have hs := take_drop_of_split' (pair_apply₂' h₁ h₂ hj) (pair_take₁ h₁) (length_shiftEvs _ _)
  rw [ev3ApplyAt, hs.1, hs.2, ev3ApplyAt, pair_take₂ h₁ hj, pair_drop₃ h₁ hj]
  simp only [List.append_assoc]

end Pair

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

section Far

variable {a b : Nat} {w W₁ W₂ W₃ W₄ F : Word} {E₁ X X' C Y Y' E₃ : List Event}
  (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁)
  (hX : seqOK P a b W₁ X) (hW₂ : seqApply P W₁ X = W₂)
  (hX' : seqOK P a b W₁ X') (hW₂' : seqApply P W₁ X' = W₂)
  (hC : seqOK P a b W₂ C) (hW₃ : seqApply P W₂ C = W₃)
  (hY : seqOK P a b W₃ Y) (hW₄ : seqApply P W₃ Y = W₄)
  (hY' : seqOK P a b W₃ Y') (hW₄' : seqApply P W₃ Y' = W₄)
  (h₃ : seqOK P a b W₄ E₃) (hF : seqApply P W₄ E₃ = F)

/-- **Far-apart 3-cells interchange**: a 3-cell on `X` and one on `Y`, with the events `C`
between them, in either order, related by an invertible 4-cell (the interchanger of the hom Gray
category). In a Gray category the two orders are equal (`Gens2G.far_comm`). -/
def farIchg (Θ₁ : G.evalSeqTo a b W₁ W₂ X hX hW₂ ⟶ G.evalSeqTo a b W₁ W₂ X' hX' hW₂')
    (Θ₂ : G.evalSeqTo a b W₃ W₄ Y hY hW₄ ⟶ G.evalSeqTo a b W₃ W₄ Y' hY' hW₄') :
    G.inCtx h₁ hW₁ hX hW₂ (Gens2G.ctx_ok hC hW₃ hY hW₄ h₃) (Gens2G.ctx_tgt hW₃ hW₄ hF) hX'
          hW₂' Θ₁ ≫
        eqToHom (G.evalSeqTo_congr (Gens2G.far_l (E₁ := E₁) (C := C) (E₃ := E₃)) _ _ _ _) ≫
        G.inCtx (Gens2G.ctx_ok h₁ hW₁ hX' hW₂' hC) (Gens2G.ctx_tgt hW₁ hW₂' hW₃) hY hW₄ h₃ hF
          hY' hW₄' Θ₂ ≫
        eqToHom (G.evalSeqTo_congr (Gens2G.far_l (E₁ := E₁) (C := C) (E₃ := E₃)).symm _ _ _ _) ≅
      eqToHom (G.evalSeqTo_congr (Gens2G.far_l (E₁ := E₁) (C := C) (E₃ := E₃)) _ _ _ _) ≫
        G.inCtx (Gens2G.ctx_ok h₁ hW₁ hX hW₂ hC) (Gens2G.ctx_tgt hW₁ hW₂ hW₃) hY hW₄ h₃ hF hY'
          hW₄' Θ₂ ≫
        eqToHom (G.evalSeqTo_congr (Gens2G.far_l (E₁ := E₁) (C := C) (E₃ := E₃)).symm _ _ _ _) ≫
        G.inCtx h₁ hW₁ hX hW₂ (Gens2G.ctx_ok hC hW₃ hY' hW₄' h₃) (Gens2G.ctx_tgt hW₃ hW₄' hF)
          hX' hW₂' Θ₁ :=
  grayFarIso (G.evalSeqTo a b w W₁ E₁ h₁ hW₁) Θ₁ (G.evalSeqTo a b W₂ W₃ C hC hW₃) Θ₂
    (G.evalSeqTo a b W₄ F E₃ h₃ hF) (G.ctx_split hC hW₃ hY hW₄ h₃ hF)
    (G.ctx_split hC hW₃ hY' hW₄' h₃ hF) (G.ctx_split h₁ hW₁ hX hW₂ hC hW₃)
    (G.ctx_split h₁ hW₁ hX' hW₂' hC hW₃) (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _)
    (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _)
    (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _) _ _ _ _

end Far

/-- The value of an empty list of events, through a transport. -/
theorem evalSeqTo_nil_of {a b : Nat} {W F : Word} {es : List Event} (hes : es = [])
    (h : seqOK P a b W es) (hF : seqApply P W es = F) :
    G.evalSeqTo a b W F es h hF =
      eqToHom (G.evalW_congr (by subst hes; exact hF) _ _) := by
  subst hes; exact Category.id_comp _

/-- The value of events on equal words, through a transport. -/
theorem evalSeqTo_congrW {a b : Nat} {W W' F : Word} (hW : W = W') {es : List Event}
    (h : seqOK P a b W es) (h' : seqOK P a b W' es) (hF : seqApply P W es = F)
    (hF' : seqApply P W' es = F) :
    G.evalSeqTo a b W F es h hF =
      eqToHom (G.evalW_congr hW _ _) ≫ G.evalSeqTo a b W' F es h' hF' := by
  subst hW; simp

section Ev3

variable {a b : Nat} {w F : Word} {E : List Event} {e : Ev3} {d : Bd3 P}
  (h : ev3At P d a b w E e) (hF : seqApply P w E = F)

/-- **A 3-event is a 3-cell in an event context**: its value is the value of the 3-event on its
own stretch of events (`ev3At.stretch`), whiskered by the values of the events before and after
it in the hom Gray category. -/
theorem evalEv3At_inCtx
    (Γ : G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es d.ok rfl ⟶
      G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es' d.ok' d.tgt) :
    G.evalEv3At h hF Γ =
      eqToHom (G.evalSeqTo_congr h.split h.1 (Gens2G.ctx_ok h.pre rfl h.mid rfl h.post) hF
          (Gens2G.ctx_tgt rfl rfl (h.hF₂ hF))) ≫
        G.inCtx h.pre rfl h.mid rfl h.post (h.hF₂ hF) h.mid' h.after_eq
          (G.evalEv3At h.stretch rfl Γ ≫
            eqToHom (G.evalSeqTo_congr stretch_apply _ h.mid' _ h.after_eq)) ≫
        eqToHom (G.evalSeqTo_congr rfl _ _ _ _) := by
  unfold evalEv3At inCtx ctx₃
  refine gray_stretch (C := G.obj a ⟶ G.obj b) _ _ _ (Category.comp_id _) rfl _
    (G.evalSeqTo_nil_of ?_ _ _) (G.evalSeqTo_congrW (h.after _ d.ok) _ _ _ _)
    _ _ _ _ _ _ _ _ _
  exact List.drop_of_length_le (by simp)

/-- `evalEv3At_inCtx`, through any equal event lists and words around the 3-event. -/
theorem evalEv3At_inCtx' {E₁ E₂ : List Event} {W₁ W₂ : Word} (hE₁ : E.take e.1 = E₁)
    (hE₂ : E.drop (e.1 + d.es.length) = E₂) (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁)
    (hX : seqOK P a b W₁ (shiftEvs e.2.1 d.es)) (hW₂ : seqApply P W₁ (shiftEvs e.2.1 d.es) = W₂)
    (h₂ : seqOK P a b W₂ E₂) (hF₂ : seqApply P W₂ E₂ = F)
    (hX' : seqOK P a b W₁ (shiftEvs e.2.1 d.es'))
    (hW₂' : seqApply P W₁ (shiftEvs e.2.1 d.es') = W₂)
    (h₀ : ev3At P d a b W₁ (shiftEvs e.2.1 d.es) (0, e.2.1, e.2.2))
    (Γ : G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es d.ok rfl ⟶
      G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es' d.ok' d.tgt) :
    G.evalEv3At h hF Γ =
      eqToHom (G.evalSeqTo_congr (h.split.trans (by rw [hE₁, hE₂])) h.1
          (Gens2G.ctx_ok h₁ hW₁ hX hW₂ h₂) hF (Gens2G.ctx_tgt hW₁ hW₂ hF₂)) ≫
        G.inCtx h₁ hW₁ hX hW₂ h₂ hF₂ hX' hW₂'
          (G.evalEv3At h₀ hW₂ Γ ≫ eqToHom (G.evalSeqTo_congr stretch_apply _ hX' _ hW₂')) ≫
        eqToHom (G.evalSeqTo_congr (by rw [ev3ApplyAt, hE₁, hE₂]) _ _ _ _) := by
  subst hE₁ hE₂ hW₁ hW₂
  exact G.evalEv3At_inCtx h hF Γ

end Ev3

section Ichg3

variable {a b : Nat} {w F : Word} {d₁ d₂ : Bd3 P} {E : List Event} {e₁ e₂ : Ev3}
  (h₁ : ev3At P d₁ a b w E e₁) (h₂ : ev3At P d₂ a b w (ev3ApplyAt P d₁ E e₁) e₂)
  (hj : e₁.1 + d₁.es'.length ≤ e₂.1) (hF : seqApply P w E = F)
  (Γ₁ : G.evalSeqTo d₁.a d₁.b d₁.w (seqApply P d₁.w d₁.es) d₁.es d₁.ok rfl ⟶
    G.evalSeqTo d₁.a d₁.b d₁.w (seqApply P d₁.w d₁.es) d₁.es' d₁.ok' d₁.tgt)
  (Γ₂ : G.evalSeqTo d₂.a d₂.b d₂.w (seqApply P d₂.w d₂.es) d₂.es d₂.ok rfl ⟶
    G.evalSeqTo d₂.a d₂.b d₂.w (seqApply P d₂.w d₂.es) d₂.es' d₂.ok' d₂.tgt)

/-- **The interchanger of two 3-events**: a 3-event `e₁` and a 3-event `e₂` after it, on a
stretch of events right of the target stretch of `e₁`, against `e₂` first (`pairE₂'`) and then
`e₁`. The two orders are typed (`pair_ok₂`, `pair_ok₁`) and end at the same event list
(`pair_end`); their values are related by an invertible 4-cell, the interchanger of the values of
the two 3-events on their own stretches (`farIchg`). -/
def ichgEv3 :
    G.evalEv3At h₁ hF Γ₁ ≫ G.evalEv3At h₂ (h₁.apply_tgt.trans hF) Γ₂ ≅
      G.evalEv3At (pair_ok₂ h₁ h₂ hj) hF Γ₂ ≫
        G.evalEv3At (pair_ok₁ h₁ h₂ hj) ((pair_ok₂ h₁ h₂ hj).apply_tgt.trans hF) Γ₁ ≫
        eqToHom (G.evalSeqTo_congr (pair_end h₁ h₂ hj) _ _ _ _) :=
  have o := pair_oks h₁ h₂ hj hF
  have hw := pair_word h₁ hj
  have hY' := hw ▸ h₂.mid'
  have hW₄' := hw ▸ h₂.after_eq
  have h₀₂ := hw ▸ h₂.stretch
  have s₁ := take_drop_of_split' (pair_split h₁ h₂ hj) (pair_take₁ h₁) (length_shiftEvs _ _)
  have s₂ := take_drop_of_split' (pair_split₂ h₁ h₂ hj) (pair_len h₁ h₂ hj)
    (length_shiftEvs _ _)
  have s₃ := take_drop_of_split' (pair_apply₂' h₁ h₂ hj) (pair_take₁ h₁) (length_shiftEvs _ _)
  eqToIso (by
      rw [G.evalEv3At_inCtx' h₁ hF rfl s₁.2 o.1 rfl o.2.1 rfl
          (Gens2G.ctx_ok o.2.2.1 rfl o.2.2.2.1 rfl o.2.2.2.2.1)
          (Gens2G.ctx_tgt rfl rfl o.2.2.2.2.2) h₁.mid' h₁.after_eq h₁.stretch,
        G.evalEv3At_inCtx' h₂ (h₁.apply_tgt.trans hF) (pair_take₂ h₁ hj) (pair_drop₃ h₁ hj)
          (Gens2G.ctx_ok o.1 rfl h₁.mid' h₁.after_eq o.2.2.1)
          (Gens2G.ctx_tgt rfl h₁.after_eq rfl) o.2.2.2.1 rfl o.2.2.2.2.1 o.2.2.2.2.2 hY' hW₄' h₀₂]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]) ≪≫
    conjIso (G.evalSeqTo_congr (pair_split h₁ h₂ hj) _ _ _ _)
      (G.evalSeqTo_congr (pair_apply₁₂ h₁ hj).symm _ _ _ _)
      (G.farIchg o.1 rfl o.2.1 rfl h₁.mid' h₁.after_eq o.2.2.1 rfl o.2.2.2.1 rfl hY' hW₄'
        o.2.2.2.2.1 o.2.2.2.2.2
        (G.evalEv3At h₁.stretch rfl Γ₁ ≫
          eqToHom (G.evalSeqTo_congr stretch_apply _ h₁.mid' _ h₁.after_eq))
        (G.evalEv3At h₀₂ rfl Γ₂ ≫ eqToHom (G.evalSeqTo_congr stretch_apply _ hY' _ hW₄'))) ≪≫
    eqToIso (by
      rw [G.evalEv3At_inCtx' (pair_ok₂ h₁ h₂ hj) hF s₂.1 s₂.2
          (Gens2G.ctx_ok o.1 rfl o.2.1 rfl o.2.2.1) (Gens2G.ctx_tgt rfl rfl rfl) o.2.2.2.1 rfl
          o.2.2.2.2.1 o.2.2.2.2.2 hY' hW₄' h₀₂,
        G.evalEv3At_inCtx' (pair_ok₁ h₁ h₂ hj) ((pair_ok₂ h₁ h₂ hj).apply_tgt.trans hF) s₃.1 s₃.2
          o.1 rfl o.2.1 rfl (Gens2G.ctx_ok o.2.2.1 rfl hY' hW₄' o.2.2.2.2.1)
          (Gens2G.ctx_tgt rfl hW₄' o.2.2.2.2.2) h₁.mid' h₁.after_eq h₁.stretch]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc])

end Ichg3

end Gens2S

end Diagram.Internal.Eval
