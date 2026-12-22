module

public import Diagram.Internal.Eval.IchgWhisk
public import Diagram.Internal.Eval.Model4
public import Diagram.Internal.Eval.StepShift
public import Diagram.Internal.Eval.MergeValS

/-!
# Diagram.Internal.Eval.GStepsWhisk — reorderings whiskered by 1-cells (PLAN §7.1 K1, `n = 4`)

A reordering of events (`Gens2S.GSteps`) on a word `w` and a reordering of the shifted events on
`U' w V'` are related when the value of the second is the value of the first in the context of
`U'` and `V'`, up to transports (`GSteps.Whisk`). The constructors of reorderings respect the
relation, and so do the keyed insertion sort and the sort of a merge cone.

* `EqConj`: two morphisms equal up to transports at both ends.
* `cx_unit_left`, `GSteps.pre_iso`: a reordering after events is the reordering in the context of
  those events, with empty words around it.
* `Gens2S.ctx₃_conj`, `Gens2S.evalSeqTo_ctx₀`: `ctx₃` respects `EqConj`; shifted events in a
  context of words only.
* `GSteps.Whisk` with `refl`, `trans`, `ofEq`, `vac`, `cons`, `swap`, `swapK`: the relation and
  the constructors.
* `GSteps.Whisk.insSteps`, `GSteps.Whisk.sortSteps`, `GSteps.Whisk.sortIso`: the insertion sort,
  the sort, and the sort of a shifted merge cone (`MergeG.shift`, under `MergeG.OffsOK`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-- Two morphisms equal up to transports at both ends. -/
def EqConj {C : Type*} [Category C] {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ (p : X = X') (q : Y' = Y), f = eqToHom p ≫ g ≫ eqToHom q

namespace EqConj

variable {C : Type*} [Category C]

theorem refl {X Y : C} (f : X ⟶ Y) : EqConj f f := ⟨rfl, rfl, by simp⟩

theorem symm {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : EqConj f g) : EqConj g f := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p.symm, q.symm, by simp⟩

theorem trans {X Y X' Y' X'' Y'' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
    (h : EqConj f g) (h' : EqConj g k) : EqConj f k := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h'
  exact ⟨p.trans p', q'.trans q, by simp⟩

theorem comp {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h : EqConj f f') (h' : EqConj g g') : EqConj (f ≫ g) (f' ≫ g') := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h'
  exact ⟨p, q', by simp⟩

theorem eqToHom_left {X X' Y Y' : C} (p : X = X') (f : X' ⟶ Y') (q : Y' = Y) :
    EqConj (eqToHom p ≫ f ≫ eqToHom q) f := ⟨p, q, rfl⟩

theorem id {X Y : C} (p : X = Y) : EqConj (𝟙 X) (𝟙 Y) := ⟨p, p.symm, by simp⟩

theorem of_eq {X Y : C} {f g : X ⟶ Y} (h : f = g) : EqConj f g := h ▸ refl f

end EqConj

section Unit
variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

/-- Transports around a 2-cell whiskered on the right by an identity. -/
theorem gray_whisk_cancel₂ {C : Type*} [Category C] [GrayCategory C] {a b c : C}
    {X X' : a ⟶ b} {η θ : b ⟶ c} {Y : c ⟶ c}
    (hX : X = X') (hY : Y = 𝟙 c) (Θ : η ⟶ θ) {Q₁ Q₂ : a ⟶ c} (p₁ : Q₁ = _) (p₂ : _ = Q₂)
    (q₁ : Q₁ = _) (q₂ : _ = Q₂) :
    eqToHom p₁ ≫ X ⊲ Θ ⊳ Y ≫ eqToHom p₂ = eqToHom q₁ ≫ X' ⊲ Θ ≫ eqToHom q₂ := by
  subst hX hY; simp [GrayCategory.whiskerRight_id]

/-- A 3-cell in the context of identity 1-cells and an identity after it: whiskered on the left
by the 2-cell before it, up to transports. -/
theorem cx_unit_left {a b : B} {S Z W N N' : a ⟶ b} (U : a ⟶ a) (V : b ⟶ b) (hU : U = 𝟙 a)
    (hV : V = 𝟙 b) (A : W ⟶ N) (e₁ : N = (U ≫ S) ≫ V) (e₂ : (U ≫ Z) ≫ V = N') (Bq : N' ⟶ Z)
    {φ ψ : S ⟶ Z} (Θ : φ ⟶ ψ) (A₀ : W ⟶ S) (c : N = S) (d : N' = Z)
    (hA : A = A₀ ≫ eqToHom c.symm) (hB : Bq = eqToHom d) :
    EqConj (cx A e₁ e₂ Bq Θ) (A₀ ⊲ Θ) := by
  subst hU hV hA hB
  subst e₁ e₂
  refine ⟨?p, ?q, ?_⟩
  case p => simp [id_wl, wr_id]
  case q => simp [id_wl, wr_id]
  unfold cx
  simp only [id_wl₃, wr₃_id, eqToHom_refl, GrayCategory.whiskerRight_id,
    GrayCategory.whiskerLeft_comp, GrayCategory.comp_whiskerRight,
    gray_whiskerLeft_whiskerLeft, gray_whiskerRight_whiskerRight, GrayCategory.whisker_assoc,
    gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  apply gray_whisk_cancel₂ <;> simp

end Unit

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  {G : Gens2S P B}

namespace GSteps

variable {a b : Nat}

/-- A reordering after events `A` is the reordering in the context of `A`. -/
theorem pre_iso {w : Word} (A : List Event) {es es' : List Event}
    (s : G.GSteps a b (seqApply P w A) es es') (h : seqOK P a b w (A ++ es)) {F : Word}
    (hF : seqApply P w (A ++ es) = F) (hZ : wEnd P a F = some b) :
    EqConj ((pre A s).iso h hF).hom
      (G.ctx₃ (U := []) (V := []) (E₂ := []) ((seqOK_append P).mp h).1 rfl rfl
        (seqOK.tgt_end P ((seqOK_append P).mp h).1) hZ (by simp)
        (show wEnd P a ([] ++ F ++ []) = some b by simpa using hZ) (by simp [seqApply])
        (s.iso ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])).hom) := by
  unfold ctx₃
  refine EqConj.trans ?_ (cx_unit_left _ _ rfl rfl _ _ _ _
    (s.iso ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])).hom
    (G.evalSeqTo a b w _ A ((seqOK_append P).mp h).1 rfl) ?_ ?_ ?_ ?_).symm
  · dsimp only [pre, Iso.trans_hom, eqToIso.hom, grayWLIso]
    exact EqConj.eqToHom_left _ _ _
  · rfl
  · exact G.evalW_congr (by simp) _ _
  · simp [evalSeqTo]
  · exact Category.id_comp _

end GSteps

/-- An empty event list is typed when its word is. -/
theorem nilOK {P : CheckedPres} {a b : Nat} {w : Word} (h : wEnd P a w = some b) :
    seqOK P a b w [] := h

/-- An empty event list ends at its word. -/
theorem nilApply {P : CheckedPres} {w W : Word} (h : w = W) : seqApply P w [] = W := h

section CtxConj

variable (G) {a b x y : Nat} {w s U V Z F : Word} {E₁ E₂ : List Event}
  (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
  (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
  (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)

/-- `ctx₃` respects equality up to transports. -/
theorem ctx₃_conj {φ ψ φ' ψ' : G.evalW x s y hs ⟶ G.evalW x Z y hZ} {Θ : φ ⟶ ψ}
    {Θ' : φ' ⟶ ψ'} (h : EqConj Θ Θ') :
    EqConj (G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF Θ) (G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF Θ') := by
  obtain ⟨p, q, rfl⟩ := h
  rw [ctx₃_comp, ctx₃_comp, ctx₃_eqToHom, ctx₃_eqToHom]
  exact EqConj.eqToHom_left _ _ _

/-- The value of shifted events, in the context of words only. -/
theorem evalSeqTo_ctx₀ {U' V' w wb F : Word} {es : List Event} (hU' : wEnd P a U' = some x)
    (hV' : wEnd P y V' = some b) (hwb : wb = U' ++ w ++ V') (h : seqOK P x y w es)
    (hF : seqApply P w es = F) (hZ : wEnd P x F = some y)
    (hb : seqOK P a b wb (shiftEvs U'.length es))
    (hFb : seqApply P wb (shiftEvs U'.length es) = U' ++ F ++ V') :
    G.evalSeqTo a b wb (U' ++ F ++ V') _ hb hFb =
      G.ctx (E₁ := []) (E₂ := []) (nilOK (seqOK.src_end P hb)) hU' hV' (seqOK.src_end P h) hZ
        (nilApply hwb) (nilOK (wEnd_append₃ P hU' hZ hV')) rfl
        (G.evalSeqTo x y w F es h hF) := by
  have e : shiftEvs U'.length es = [] ++ (shiftEvs U'.length es ++ []) := by simp
  rw [G.evalSeqTo_congr e _ (e ▸ hb) _ (e ▸ hFb)]
  exact G.evalSeqTo_ctx (E₁ := []) (E₂ := []) _ hU' hV' _ hZ hwb _ rfl h hF _ _

end CtxConj

namespace GSteps

variable {a b x y : Nat} {U' V' : Word} (hU' : wEnd P a U' = some x)
  (hV' : wEnd P y V' = some b)

/-- **A reordering and its whiskered form**: `sb` reorders the events of `s`, shifted by `|U'|`,
on a word `U' w V'`, and its value is the value of `s` in the context of `U'` and `V'`, up to
transports. -/
def Whisk {w wb : Word} {es es' Es Es' : List Event} (s : G.GSteps x y w es es')
    (sb : G.GSteps a b wb Es Es') : Prop :=
  ∀ (hwb : wb = U' ++ w ++ V') (_he : Es = shiftEvs U'.length es)
    (_he' : Es' = shiftEvs U'.length es') (h : seqOK P x y w es) (hb : seqOK P a b wb Es)
    {F Fb : Word} (hF : seqApply P w es = F) (hFb : seqApply P wb Es = Fb)
    (hFbe : U' ++ F ++ V' = Fb) (hZ : wEnd P x F = some y),
    EqConj (sb.iso hb hFb).hom
      (G.ctx₃ (E₁ := []) (E₂ := []) (nilOK (seqOK.src_end P hb)) hU' hV' (seqOK.src_end P h) hZ
        (nilApply hwb) (nilOK (wEnd_append₃ P hU' hZ hV')) (nilApply hFbe) (s.iso h hF).hom)

theorem Whisk.refl {w wb : Word} (es Es : List Event) :
    Whisk hU' hV' (G := G) (refl w es) (refl wb Es) := by
  intro hwb he _ h hb F Fb hF hFb hFbe hZ
  subst he hFbe
  change EqConj (𝟙 _) (G.ctx₃ (E₁ := []) (E₂ := []) _ hU' hV' _ hZ _ _ _ (𝟙 _))
  rw [ctx₃_id]
  exact EqConj.id (G.evalSeqTo_ctx₀ hU' hV' hwb h hF hZ hb hFb)

theorem Whisk.trans {w wb : Word} {es es' es'' Es Es' Es'' : List Event}
    {s : G.GSteps x y w es es'} {s' : G.GSteps x y w es' es''} {sb : G.GSteps a b wb Es Es'}
    {sb' : G.GSteps a b wb Es' Es''} (hm : Es' = shiftEvs U'.length es')
    (h₁ : Whisk hU' hV' s sb) (h₂ : Whisk hU' hV' s' sb') :
    Whisk hU' hV' (s.trans s') (sb.trans sb') := by
  intro hwb he he' h hb F Fb hF hFb hFbe hZ
  have e₁ := h₁ hwb he hm h hb hF hFb hFbe hZ
  have e₂ := h₂ hwb hm he' (s.ok h) (sb.ok hb) ((s.tgt h).trans hF) ((sb.tgt hb).trans hFb) hFbe
    hZ
  change EqConj ((sb.iso hb hFb).hom ≫ (sb'.iso (sb.ok hb) ((sb.tgt hb).trans hFb)).hom)
    (G.ctx₃ (E₁ := []) (E₂ := []) _ hU' hV' _ hZ _ _ _ ((s.iso h hF).hom ≫
      (s'.iso (s.ok h) ((s.tgt h).trans hF)).hom))
  rw [ctx₃_comp]
  exact e₁.comp e₂

theorem Whisk.ofEq {w wb : Word} {es es' Es Es' : List Event} (e : es = es') (e' : Es = Es') :
    Whisk hU' hV' (G := G) (w := w) (wb := wb) (ofEq e) (ofEq e') := by
  subst e e'
  exact Whisk.refl hU' hV' es Es

theorem Whisk.cons {w wb : Word} (x₀ X : Event) {es es' Es Es' : List Event}
    {s : G.GSteps x y (evApply P w x₀) es es'} {sb : G.GSteps a b (evApply P wb X) Es Es'}
    (hs : Whisk hU' hV' s sb) :
    Whisk hU' hV' (cons x₀ s) (cons X sb) := by
  intro hwb he he' h hb F Fb hF hFb hFbe hZ
  subst hwb hFbe
  simp only [shiftEvs_cons, List.cons.injEq] at he he'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨-, rfl⟩ := he'

  have hx : evOK P x y w x₀ := h.1
  have hwb' := evApply_whisker P (u := U') (v := V') hx
  have hS : wEnd P x (evApply P w x₀) = some y := seqOK.src_end P h.2
  have hZb : wEnd P a (U' ++ F ++ V') = some b := wEnd_append₃ P hU' hZ hV'
  have hb1 : seqOK P a b (U' ++ w ++ V') [(x₀.1 + U'.length, x₀.2)] :=
    ⟨hb.1, seqOK.src_end P hb.2⟩
  have hs₁ : wEnd P a (seqApply P (U' ++ w ++ V') [(x₀.1 + U'.length, x₀.2)]) = some b :=
    seqOK.src_end P hb.2
  have e₁ := hs hwb' rfl rfl h.2 hb.2 hF hFb rfl hZ
  have L1 := pre_iso (w := U' ++ w ++ V') [(x₀.1 + U'.length, x₀.2)] sb hb hFb hZb
  have R1 := pre_iso (w := w) [x₀] s h hF hZ
  obtain ⟨p₁, q₁, c₁⟩ := G.ctx₃_ctx₃ (Epre := [(x₀.1 + U'.length, x₀.2)]) (U := []) (V := [])
    (Epost := []) (E₁ := []) (E₂ := []) (E₁b := [(x₀.1 + U'.length, x₀.2)]) (E₂b := [])
    hb1 (by simp [seqApply]) rfl rfl hs₁ hZb
    (show wEnd P a ([] ++ (U' ++ F ++ V') ++ []) = some b by simpa using hZb)
    (by simp [seqApply]) hs₁ hU' hV' hS hZ hwb' hZb rfl
    hb1 hU' hV' hwb' hZb rfl (by simp) rfl (by simp) rfl (s.iso h.2 hF).hom
  obtain ⟨p₂, q₂, c₂⟩ := G.ctx₃_ctx₃ (Epre := []) (Epost := []) (E₁ := [x₀]) (U₁ := [])
    (V₁ := []) (E₂ := []) (E₁b := [(x₀.1 + U'.length, x₀.2)]) (E₂b := [])
    (seqOK.src_end P hb) rfl hU' hV' (seqOK.src_end P h) hZ hZb rfl
    ⟨hx, hS⟩ rfl rfl hS hZ (by simp [seqApply])
    (show wEnd P x ([] ++ F ++ []) = some y by simpa using hZ) (by simp [seqApply])
    hb1 hU' hV' hwb' hZb rfl rfl (by simp) rfl rfl (s.iso h.2 hF).hom
  exact L1.trans ((G.ctx₃_conj _ _ _ _ _ _ _ _ e₁).trans ((EqConj.symm ⟨p₁, q₁, c₁⟩).trans
    (EqConj.trans ⟨p₂, q₂, c₂⟩ (G.ctx₃_conj _ _ _ _ _ _ _ _ R1).symm)))

section Swap

variable [GraySesquiI.{w₄, w₃, w₂, v} B] {k₁ i₁ k₂ i₂ K₁ K₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))

theorem Whisk.swap {w wb : Word} (hk : k₁ + t₁.cospans.length ≤ k₂)
    (hK : K₁ + t₁.cospans.length ≤ K₂) (rest Rest : List Event) :
    Whisk hU' hV' (G := G) (w := w) (wb := wb) (GSteps.swap hst₁ hst₂ hk rest)
      (GSteps.swap hst₁ hst₂ hK Rest) := by
  intro hwb he _ h hb F Fb hF hFb hFbe hZ
  subst hwb hFbe
  simp only [shiftEvs_cons, List.cons.injEq, Prod.mk.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hK' : k₁ + U'.length + t₁.cospans.length ≤ k₂ + U'.length := by omega
  let f := Gens2G.swapFive hst₁ hst₂ hk rest h
  let fb := Gens2G.swapFive hst₁ hst₂ hK' (shiftEvs U'.length rest) hb
  have e₁ := Gens2G.swap_l₁ (i₁ := i₁) (i₂ := i₂) rest f
  have e₂ := Gens2G.swap_l₂ (i₁ := i₁) (i₂ := i₂) rest f
  have eb₁ := Gens2G.swap_l₁ (i₁ := i₁) (i₂ := i₂) (shiftEvs U'.length rest) fb
  have eb₂ := Gens2G.swap_l₂ (i₁ := i₁) (i₂ := i₂) (shiftEvs U'.length rest) fb
  have hl : fb.1.U.length = U'.length + f.1.U.length := by have := f.2.1; have := fb.2.1; omega
  have hm : fb.1.M.length = f.1.M.length := by
    have := f.2.1; have := fb.2.1; have := f.2.2; have := fb.2.2; omega
  have hb' : seqOK P a b (U' ++ w ++ V') ((k₂ + U'.length + s₁.cospans.length -
      t₁.cospans.length, i₂) :: (k₁ + U'.length, i₁) :: shiftEvs U'.length rest) :=
    Gens2G.swapE_ok hst₁ hst₂ hK' _ hb
  obtain ⟨p, q, c⟩ := G.ichgIn_whisk hst₁ hst₂ hU' hV' f.1 fb.1 hl hm rest (e₁ ▸ h)
    (e₂ ▸ Gens2G.swapE_ok hst₁ hst₂ hk rest h) (e₁ ▸ hF)
    (e₂ ▸ (Gens2G.swapE_tgt hst₁ hst₂ hk rest h).trans hF) (eb₁ ▸ hb) (eb₂ ▸ hb') (eb₁ ▸ hFb)
    (eb₂ ▸ (Gens2G.swapE_tgt hst₁ hst₂ hK' _ hb).trans hFb) (seqOK.src_end P h) hZ
  dsimp only [GSteps.swap, Iso.trans_hom, eqToIso.hom]
  refine EqConj.trans (EqConj.eqToHom_left _ _ _) (EqConj.trans ⟨p, q, c⟩
    (G.ctx₃_conj _ _ _ _ _ _ _ _ (EqConj.eqToHom_left _ _ _).symm))

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem Whisk.vac {w wb : Word} {es Es Es' : List Event} (es' : List Event)
    (hn : ¬ seqOK P x y w es) (sb : G.GSteps a b wb Es Es') :
    Whisk hU' hV' (vac es' hn) sb := fun _ _ _ h => absurd h hn

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem Whisk.mpr {w wb : Word} {es es₁ es₂ Es Es₁ Es₂ : List Event} (e : es₁ = es₂)
    (eb : Es₁ = Es₂) {s : G.GSteps x y w es es₂} {sb : G.GSteps a b wb Es Es₂}
    (hc : G.GSteps x y w es es₁ = G.GSteps x y w es es₂)
    (hcb : G.GSteps a b wb Es Es₁ = G.GSteps a b wb Es Es₂) (h : Whisk hU' hV' s sb) :
    Whisk hU' hV' (Eq.mpr hc s) (Eq.mpr hcb sb) := by
  subst e eb
  exact h

theorem Whisk.swapK {w wb : Word} (X Y : Event) (hk : X.1 + tgtLen P X.2 ≤ Y.1)
    (hkb : X.1 + U'.length + tgtLen P X.2 ≤ Y.1 + U'.length) (rest Rest : List Event) :
    Whisk hU' hV' (Gens2S.swapK (G := G) (a := x) (b := y) w X Y hk rest)
      (Gens2S.swapK (G := G) (a := a) (b := b) wb (X.1 + U'.length, X.2) (Y.1 + U'.length, Y.2)
        hkb Rest) := by
  rcases X with ⟨k₁, i₁⟩
  rcases Y with ⟨k₂, i₂⟩
  unfold Gens2S.swapK
  split <;> split
  all_goals try (exfalso; simp_all; done)
  all_goals try (exact Whisk.vac hU' hV' _ _ _)
  rename_i s₁ t₁ s₂ t₂ h₁ h₂ s₁' t₁' s₂' t₂' h₁' h₂'
  obtain ⟨rfl, rfl⟩ : s₁ = s₁' ∧ t₁ = t₁' := by simpa using h₁.symm.trans h₁'
  obtain ⟨rfl, rfl⟩ : s₂ = s₂' ∧ t₂ = t₂' := by simpa using h₂.symm.trans h₂'
  dsimp only
  exact Whisk.mpr hU' hV' (by simp [unshift, srcLen_eq h₁, tgtLen_eq h₁])
    (by simp [unshift, srcLen_eq h₁, tgtLen_eq h₁]) _ _ (Whisk.swap hU' hV' h₁ h₂ _ _ _ _)

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem map_fst_shiftKE (n : Nat) (L : List KEv) :
    (L.map (shiftKE n)).map Prod.fst = shiftEvs n (L.map Prod.fst) := by
  simp [shiftEvs_eq_map]

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem unshift_shift (n : Nat) {X Y : Event} (hk : X.1 + tgtLen P X.2 ≤ Y.1) :
    unshift P (X.1 + n, X.2) (Y.1 + n, Y.2) = ((unshift P X Y).1 + n, (unshift P X Y).2) := by
  simp only [unshift, Prod.mk.injEq, and_true]
  omega

theorem Whisk.insSteps (e : KEv) : (L Lb : List KEv) → (hL : Lb = L.map (shiftKE U'.length)) →
    (w wb : Word) → (h : InsOK P e L) → (hb : InsOK P (shiftKE U'.length e) Lb) →
    Whisk hU' hV' (Gens2S.insSteps (G := G) (a := x) (b := y) e L w h)
      (Gens2S.insSteps (G := G) (a := a) (b := b) (shiftKE U'.length e) Lb wb hb)
  | [], Lb, hL, w, wb, _, _ => by
    subst hL
    exact Whisk.refl hU' hV' _ _
  | f :: L, [], hL, _, _, _, _ => by simp at hL
  | f :: L, fb :: Lb, hL, w, wb, h, hb => by
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨rfl, hL⟩ := hL
    unfold Gens2S.insSteps
    by_cases hxy : f.2 ≤ e.2
    · simp only [hxy, shiftKE, ↓reduceDIte]
      exact Whisk.ofEq hU' hV' _ _
    · simp only [hxy, shiftKE, ↓reduceDIte]
      have h' := h.resolve_left hxy
      refine Whisk.trans hU' hV' ?_ (Whisk.swapK hU' hV' _ _ _ _ _ _)
        (Whisk.trans hU' hV' ?_ (Whisk.cons hU' hV' _ _ (Whisk.insSteps e L Lb hL _ _ h'.2 _))
          (Whisk.ofEq hU' hV' _ _))
      · subst hL
        simp only [shiftEvs_cons, unshift_shift U'.length h'.1, map_fst_shiftKE]
      · subst hL
        have hi := insK_shift P U'.length e L h'.2
        simp only [shiftKE] at hi
        simp only [shiftEvs_cons, unshift_shift U'.length h'.1, hi,
          map_fst_shiftKE]

theorem Whisk.sortSteps : (L Lb : List KEv) → (hL : Lb = L.map (shiftKE U'.length)) →
    (w wb : Word) → (h : SortOK P L) → (hb : SortOK P Lb) →
    Whisk hU' hV' (Gens2S.sortSteps (G := G) (a := x) (b := y) L w h)
      (Gens2S.sortSteps (G := G) (a := a) (b := b) Lb wb hb)
  | [], Lb, hL, w, wb, _, _ => by
    subst hL
    exact Whisk.refl hU' hV' _ _
  | f :: L, [], hL, _, _, _, _ => by simp at hL
  | f :: L, fb :: Lb, hL, w, wb, h, hb => by
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨rfl, hL⟩ := hL
    have hs : sortK P Lb = (sortK P L).map (shiftKE U'.length) := by
      subst hL; exact sortK_shift P U'.length L h.1
    refine Whisk.trans hU' hV' ?_
      (Whisk.cons hU' hV' _ _ (Whisk.sortSteps L Lb hL _ _ h.1 hb.1))
      (Whisk.insSteps hU' hV' f (sortK P L) (sortK P Lb) hs _ _ h.2 hb.2)
    simp only [shiftEvs_cons, hs, map_fst_shiftKE]

theorem Whisk.sortIso (G : Gens3S P B) {w wb : Word} {m : MergeG} {src srcb : List (List Event)}
    (j : Nat) (hsrc : m.src P = some src) (hsrcb : (m.shift j U'.length).src P = some srcb)
    (hm : m.Sorts P) (hmb : (m.shift j U'.length).Sorts P) (hoff : m.OffsOK P) :
    Whisk hU' hV' (G.sortIso (a := x) (b := y) w hsrc hm)
      (G.sortIso (a := a) (b := b) wb hsrcb hmb) := by
  have hK := MergeG.srcK_shift P hoff j U'.length
  refine Whisk.trans hU' hV' ?_ (Whisk.ofEq hU' hV' _ _)
    (Whisk.trans hU' hV' ?_ (Whisk.sortSteps hU' hV' _ _ hK _ _ hm.1 hmb.1)
      (Whisk.ofEq hU' hV' _ _))
  · rw [hK, map_fst_shiftKE]
  · rw [hK, sortK_shift P _ _ hm.1, map_fst_shiftKE]

end Swap

end GSteps

end Gens2S

end Diagram.Internal.Eval
