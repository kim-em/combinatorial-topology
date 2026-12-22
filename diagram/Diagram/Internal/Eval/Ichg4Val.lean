module

public import Diagram.Internal.Eval.Ichg4

/-!
# Diagram.Internal.Eval.Ichg4Val — the value of an interchanger of steps (PLAN §7.1 K1, `n = 4`)

The two steps of an interchanger (`Eval.Ichg4`) act on disjoint windows of heights: the lower
step `u` on the bottom heights `Lo`, the upper step `v₀` on the rest `Hi`. Each order of the two
steps has the value of `u` on `Lo` and of `v₀` on `Hi`, each in the context of the other window,
and the two orders are related by the interchanger of the hom Gray category (`Gens2S.farIchg`,
§8zn of the notes).

* `MStep.shift_zero`, `shiftH_zero`, `MStep.next_lo`, `MStep.next_hi`: a step on the bottom
  window, or shifted up past it, on all the heights. `ichgOrd₁_next`, `ichgOrd₂_next`,
  `ichg_ends`: both orders end at the same heights.
* `Ichg4.At.ends`, `Ichg4.At.split`, `Ichg4.At.parts_ok`, `Ichg4.At.apply_ok`,
  `Ichg4OK.apply_ok`, `Ichg4OK.apply_tgt`: the steps after a typed interchanger are typed and end
  at the same heights.
* `Gens3S.winIchg`: the interchanger of the values of the two steps on their windows, as an
  invertible 4-cell. `Gens3S.lo_ctx`, `Gens3S.hi_ctx`: each step on all the heights is the step on
  its window in context (`Gens3S.mstepVal_whisk`). `Gens3S.ord₁_val`, `Gens3S.ord₂_val`: the
  values of the two orders are its source and target, up to transports.
* `Gens3S.ichgValAt`, `Gens3S.evalIchg4At`, `Gens3S.evalIchg4`: **the value of a typed
  interchanger**, a 4-cell from the value of the steps to the value of the steps after it, the
  interchanger on its heights whiskered by the values of the steps before and after it.

It needs only a `GraySesqui` with the interchanger of 2-cells along a 0-cell (`GraySesquiI`), as
the values of steps do; the naturality 4-cells `ιL` and `ιR` are not used.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## Windows -/

theorem MItem.shift_zero : MItem.shift 0 = id := by
  funext x; cases x <;> rfl

theorem MergeG.shift_zero : MergeG.shift 0 0 = id := by
  funext m; simp [MergeG.shift, MItem.shift_zero]

@[simp] theorem MStep.shift_zero (s : MStep) : s.shift 0 0 = s := by
  simp [MStep.shift, MergeG.shift_zero]

@[simp] theorem shiftH_zero (hs : List (List Event)) : shiftH 0 hs = hs := by
  have : shiftEvs 0 = id := funext shiftEvs_zero
  simp [shiftH, this]

section Win

variable (P : CheckedPres) {a b : Nat} {w : Word}

/-- A step on the bottom heights, on more heights. -/
theorem MStep.next_lo {s : MStep} (hs : s.ShiftOK P) {Lo : List (List Event)} (h : s.OK P a b w Lo)
    (Hi : List (List Event)) : s.next P (Lo ++ Hi) = s.next P Lo ++ Hi := by
  simpa using MStep.next_shift (pre := []) (k := 0) (post := Hi) hs h

/-- A step shifted up past heights `Lo`. -/
theorem MStep.next_hi {s : MStep} (hs : s.ShiftOK P) {Hi : List (List Event)} (h : s.OK P a b w Hi)
    (Lo : List (List Event)) : (s.shift Lo.length 0).next P (Lo ++ Hi) = Lo ++ s.next P Hi := by
  simpa using MStep.next_shift (pre := Lo) (k := 0) (post := []) hs h

/-- Lower first, the steps end at the heights after both. -/
theorem ichgOrd₁_next {w' : Word} {u v₀ : MStep} (su : u.ShiftOK P) (sv : v₀.ShiftOK P)
    {Lo Hi : List (List Event)} (hu : u.OK P a b w Lo) (hv : v₀.OK P a b w' Hi)
    (hc : Lo.length = u.top) :
    steps3Apply P (Lo ++ Hi) (ichgOrd₁ P (Lo ++ Hi) u v₀) = u.next P Lo ++ v₀.next P Hi := by
  simp only [ichgOrd₁, steps3Apply, List.take_left' hc, MStep.next_lo P su hu,
    MStep.next_hi P sv hv]

/-- Upper first, the steps end at the same heights. -/
theorem ichgOrd₂_next {w' : Word} {u v₀ : MStep} (su : u.ShiftOK P) (sv : v₀.ShiftOK P)
    {Lo Hi : List (List Event)} (hu : u.OK P a b w Lo) (hv : v₀.OK P a b w' Hi)
    (hc : Lo.length = u.top) :
    steps3Apply P (Lo ++ Hi) (ichgOrd₂ u v₀) = u.next P Lo ++ v₀.next P Hi := by
  simp only [ichgOrd₂, steps3Apply, ← hc, MStep.next_hi P sv hv, MStep.next_lo P su hu]

/-- Both orders of an interchanger end at the same heights. -/
theorem ichg_ends {w' : Word} {u v₀ : MStep} (su : u.ShiftOK P) (sv : v₀.ShiftOK P)
    {hs : List (List Event)} (hu : u.OK P a b w (hs.take u.top))
    (hv : v₀.OK P a b w' (hs.drop u.top)) (hc : (hs.take u.top).length = u.top) :
    steps3Apply P hs (ichgOrd₁ P hs u v₀) = steps3Apply P hs (ichgOrd₂ u v₀) := by
  have e₁ := ichgOrd₁_next P su sv hu hv hc
  have e₂ := ichgOrd₂_next P su sv hu hv hc
  rw [List.take_append_drop] at e₁ e₂
  rw [e₁, e₂]

end Win

/-! ## Typing -/

namespace Ichg4.At

variable {P : CheckedPres} {a b : Nat} {w : Word} {H : List (List Event)} {L : List MStep}
  {i : Ichg4} {u v₀ : MStep} (h : i.At P a b w H L u v₀)
include h

theorem src : (L.drop i.p).take 2 = ichgSrc P i.lf (hAt P H L i.p) u v₀ := h.2.2.2.2.1
theorem su : u.ShiftOK P := h.2.2.2.2.2.1
theorem sv : v₀.ShiftOK P := h.2.2.2.2.2.2.1
theorem hu : Step3OK P a b w ((hAt P H L i.p).take u.top) u := h.2.2.2.2.2.2.2.1
theorem hv : Step3OK P a b (seqApply P w (flat ((hAt P H L i.p).take u.top)))
    ((hAt P H L i.p).drop u.top) v₀ := h.2.2.2.2.2.2.2.2.1
theorem htgt : Steps3OK P a b w (hAt P H L i.p) (ichgTgt P i.lf (hAt P H L i.p) u v₀) :=
  h.2.2.2.2.2.2.2.2.2

theorem lo_len : ((hAt P H L i.p).take u.top).length = u.top := by
  rw [List.length_take]; exact Nat.min_eq_left h.2.2.2.1

/-- The source and target orders end at the same heights. -/
theorem ends : steps3Apply P (hAt P H L i.p) (ichgSrc P i.lf (hAt P H L i.p) u v₀) =
    steps3Apply P (hAt P H L i.p) (ichgTgt P i.lf (hAt P H L i.p) u v₀) := by
  have e := ichg_ends P h.su h.sv h.hu.1 h.hv.1 h.lo_len
  unfold ichgSrc ichgTgt
  split
  · exact e
  · exact e.symm

/-- The steps: those before the interchanger, its source order, those after it. -/
theorem split : L = L.take i.p ++ (ichgSrc P i.lf (hAt P H L i.p) u v₀ ++ L.drop (i.p + 2)) := by
  rw [← h.src, ← List.append_assoc, ← List.take_add, List.take_append_drop]

theorem parts_ok : Steps3OK P a b w H (L.take i.p) ∧
    Steps3OK P a b w (hAt P H L i.p) (ichgSrc P i.lf (hAt P H L i.p) u v₀) ∧
    Steps3OK P a b w (steps3Apply P (hAt P H L i.p) (ichgSrc P i.lf (hAt P H L i.p) u v₀))
      (L.drop (i.p + 2)) := by
  have h2 : Steps3OK P a b w H
      (L.take i.p ++ (ichgSrc P i.lf (hAt P H L i.p) u v₀ ++ L.drop (i.p + 2))) :=
    h.split ▸ h.2.1
  obtain ⟨hA, hR⟩ := (steps3OK_append _ _ _).mp h2
  obtain ⟨hB, hC⟩ := (steps3OK_append _ _ _).mp hR
  exact ⟨hA, hB, hC⟩

theorem rest_ok : Steps3OK P a b w
    (steps3Apply P (hAt P H L i.p) (ichgTgt P i.lf (hAt P H L i.p) u v₀)) (L.drop (i.p + 2)) :=
  h.ends ▸ h.parts_ok.2.2

theorem apply_ok : Steps3OK P a b w H
    (L.take i.p ++ (ichgTgt P i.lf (hAt P H L i.p) u v₀ ++ L.drop (i.p + 2))) :=
  (steps3OK_append _ _ _).mpr ⟨h.parts_ok.1, (steps3OK_append _ _ _).mpr ⟨h.htgt, h.rest_ok⟩⟩

theorem apply_tgt : steps3Apply P H
    (L.take i.p ++ (ichgTgt P i.lf (hAt P H L i.p) u v₀ ++ L.drop (i.p + 2))) =
      steps3Apply P H L := by
  conv_rhs => rw [h.split]
  simp only [steps3Apply_append]
  exact congrArg (steps3Apply P · _) h.ends.symm

end Ichg4.At

namespace Ichg4OK

variable {P : CheckedPres} {a b : Nat} {w : Word} {H : List (List Event)} {L : List MStep}
  {i : Ichg4}

theorem ok (h : Ichg4OK P a b w H L i) : Steps3OK P a b w H L := by
  obtain ⟨_, _, _, h⟩ := h; exact h.2.1

theorem apply_ok (h : Ichg4OK P a b w H L i) : Steps3OK P a b w H (i.apply P H L) := by
  obtain ⟨_, _, hp, h⟩ := h; rw [Ichg4.apply_eq hp]; exact h.apply_ok

theorem apply_tgt (h : Ichg4OK P a b w H L i) : steps3Apply P H (i.apply P H L) = steps3Apply P H L := by
  obtain ⟨_, _, hp, h⟩ := h; rw [Ichg4.apply_eq hp]; exact h.apply_tgt

end Ichg4OK

/-- The source of an isomorphism. -/
abbrev isoSrc {C : Type*} {_ : Category C} {X Y : C} (_ : X ≅ Y) : C := X

/-- The target of an isomorphism. -/
abbrev isoTgt {C : Type*} {_ : Category C} {X Y : C} (_ : X ≅ Y) : C := Y

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B) {a b : Nat} {w W₂ F : Word}
  {Lo Hi : List (List Event)} {u v₀ : MStep}

/-- Equal steps have values equal up to transports. -/
theorem mstepVal_congrS {hs : List (List Event)} {s s' : MStep} (e : s = s')
    (h : s.OK P a b w hs) (h' : s'.OK P a b w hs) (hF : seqApply P w (flat hs) = F) :
    EqConj (G.mstepVal s h hF) (G.mstepVal s' h' hF) := by
  subst e; exact EqConj.refl _

section WinVal

variable (hu : u.OK P a b w Lo) (hW₂ : seqApply P w (flat Lo) = W₂) (hv : v₀.OK P a b W₂ Hi)
  (hF : seqApply P W₂ (flat Hi) = F)

/-- **The interchanger of two steps on disjoint windows**: the value of the lower step on `Lo`
and that of the upper step on `Hi`, in either order, related by the interchanger of the hom Gray
category (`Gens2S.farIchg`). -/
noncomputable def winIchg :=
  G.toGens2S.farIchg (E₁ := []) (C := []) (E₃ := []) (seqOK.src_end P hu.ok) rfl hu.ok hW₂
    hu.next_ok (hu.next_tgt.trans hW₂) (seqOK.src_end P hv.ok) rfl hv.ok hF hv.next_ok
    (hv.next_tgt.trans hF) (hF ▸ seqOK.tgt_end P hv.ok) rfl (G.mstepVal u hu hW₂)
    (G.mstepVal v₀ hv hF)

/-- The lower step on all the heights is the lower step on `Lo` in context. -/
theorem lo_ctx (su : u.ShiftOK P) {hs : List (List Event)} (hHs : hs = Lo ++ Hi)
    (hb : u.OK P a b w hs) (hF' : seqApply P w (flat hs) = F) {E₂ : List Event} (hE₂ : E₂ = flat Hi)
    (h₂ : seqOK P a b W₂ E₂) (hF₂ : seqApply P W₂ E₂ = F) :
    EqConj (G.mstepVal u hb hF')
      (G.toGens2S.inCtx (E₁ := []) (seqOK.src_end P hu.ok) rfl hu.ok hW₂ h₂ hF₂ hu.next_ok
        (hu.next_tgt.trans hW₂) (G.mstepVal u hu hW₂)) := by
  subst hE₂ hHs
  have hb' : (u.shift ([] : List (List Event)).length ([] : Word).length).OK P a b w
      (Lo ++ Hi) := by simpa using hb
  refine (G.mstepVal_congrS (u.shift_zero).symm hb hb' hF').trans ?_
  refine (G.mstepVal_whisk (pre := []) (post := Hi) (U' := []) (V' := []) rfl rfl
    (seqOK.src_end P hu.ok) (by simp; rfl) (seqOK.src_end P hu.ok) (hW₂ ▸ seqOK.tgt_end P hu.ok)
    (by simpa using h₂) (by simpa using hF₂) su hu hW₂ (by simp) hb' hF').trans ?_
  exact (G.toGens2S.inCtx_eq_ctx₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- The upper step shifted past heights `Lo'` is the upper step on `Hi` in context. -/
theorem hi_ctx (sv : v₀.ShiftOK P) {Lo' hs : List (List Event)} (hHs : hs = Lo' ++ Hi)
    (hb : (v₀.shift Lo'.length 0).OK P a b w hs) (hF' : seqApply P w (flat hs) = F) {E₁ : List Event} (hE₁ : E₁ = flat Lo')
    (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₂) :
    EqConj (G.mstepVal _ hb hF')
      (G.toGens2S.inCtx (E₂ := []) h₁ hW₁ hv.ok hF (hF ▸ seqOK.tgt_end P hv.ok) rfl hv.next_ok
        (hv.next_tgt.trans hF) (G.mstepVal v₀ hv hF)) := by
  subst hE₁
  refine (G.mstepVal_whisk (pre := Lo') (post := []) (U' := []) (V' := []) rfl rfl
    h₁ (by simpa using hW₁) (seqOK.src_end P hv.ok) (hF ▸ seqOK.tgt_end P hv.ok)
    (by simpa using hF ▸ seqOK.tgt_end P hv.ok) (by simp; rfl) sv hv hF (by rw [hHs]; simp) hb
    hF').trans ?_
  exact (G.toGens2S.inCtx_eq_ctx₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- Lower first, the value of the steps is the source of the interchanger. -/
theorem ord₁_val (su : u.ShiftOK P) (sv : v₀.ShiftOK P)
    (hE : seqOK P a b w (flat (Lo ++ Hi))) (hF' : seqApply P w (flat (Lo ++ Hi)) = F)
    (h : Steps3OK P a b w (Lo ++ Hi) [u, v₀.shift (u.next P Lo).length 0]) :
    EqConj (G.evalSteps (Lo ++ Hi) hE hF' _ h) (isoSrc (G.winIchg hu hW₂ hv hF)) := by
  dsimp only [isoSrc]
  rw [G.evalSteps_cons, G.evalSteps_cons]
  refine EqConj.comp (G.lo_ctx hu hW₂ su rfl _ hF' (by simp) _ _) ?_
  refine (EqConj.of_eq (Category.comp_id _)).trans
    (EqConj.trans ?_ (EqConj.eqToHom_left _ _ _).symm)
  refine G.hi_ctx hv hF sv (MStep.next_lo P su hu Hi) _ _ ?_ _ _
  simp

/-- Upper first, the value of the steps is the target of the interchanger. -/
theorem ord₂_val (su : u.ShiftOK P) (sv : v₀.ShiftOK P)
    (hE : seqOK P a b w (flat (Lo ++ Hi))) (hF' : seqApply P w (flat (Lo ++ Hi)) = F)
    (h : Steps3OK P a b w (Lo ++ Hi) [v₀.shift Lo.length 0, u]) :
    EqConj (G.evalSteps (Lo ++ Hi) hE hF' _ h) (isoTgt (G.winIchg hu hW₂ hv hF)) := by
  dsimp only [isoTgt]
  rw [G.evalSteps_cons, G.evalSteps_cons]
  refine EqConj.symm (EqConj.eqToHom_pre _ _ _ (EqConj.symm ?_))
  refine EqConj.comp ?_ ?_
  · refine G.hi_ctx hv hF sv rfl _ _ ?_ _ _
    simp
  · refine (EqConj.of_eq (Category.comp_id _)).trans
      (EqConj.trans ?_ (EqConj.eqToHom_pre _ _ _ (EqConj.refl _)).symm)
    refine G.lo_ctx hu hW₂ su (MStep.next_hi P sv hv Lo) _ _ ?_ _ _
    simp

end WinVal

/-! ### The value of an interchanger -/

section Val

variable {hs : List (List Event)} (su : u.ShiftOK P) (sv : v₀.ShiftOK P)
  (hu : u.OK P a b w (hs.take u.top))
  (hv : v₀.OK P a b (seqApply P w (flat (hs.take u.top))) (hs.drop u.top))
  (hc : (hs.take u.top).length = u.top) (hE : seqOK P a b w (flat hs))
  (hF : seqApply P w (flat hs) = F)

include hF in
theorem win_tgt : seqApply P (seqApply P w (flat (hs.take u.top))) (flat (hs.drop u.top)) = F := by
  rw [← seqApply_append, ← flat_append, List.take_append_drop, hF]

/-- **The value of an interchanger** on the heights `hs` before it, lower step first or not: the
interchanger of the values of the two steps on their windows (`winIchg`), with transports. -/
noncomputable def ichgValAt : (lf : Bool) →
    (h₁ : Steps3OK P a b w hs (ichgSrc P lf hs u v₀)) →
    (h₂ : Steps3OK P a b w hs (ichgTgt P lf hs u v₀)) →
    (G.evalSteps hs hE hF _ h₁ ⟶ G.evalSteps hs hE hF _ h₂ ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat (by
          have e := ichg_ends P su sv hu hv hc
          unfold ichgSrc ichgTgt; split
          · exact e.symm
          · exact e)) (h₂.apply_ok hE) (h₁.apply_ok hE) (h₂.apply_tgt.trans hF)
        (h₁.apply_tgt.trans hF)))
  | true, h₁, h₂ =>
    have hs' : hs = hs.take u.top ++ hs.drop u.top := (List.take_append_drop _ _).symm
    have hE' : seqOK P a b w (flat (hs.take u.top ++ hs.drop u.top)) := hs' ▸ hE
    have hF' : seqApply P w (flat (hs.take u.top ++ hs.drop u.top)) = F := hs' ▸ hF
    conj₄
      ((G.evalSteps_congrH hs' hE hE' hF hF' _ h₁ (hs' ▸ h₁)).trans
        (G.ord₁_val hu rfl hv (win_tgt (u := u) hF) su sv hE' hF' (hs' ▸ h₁)))
      ((EqConj.comp_eqToHom _ _).trans
        ((G.evalSteps_congrH hs' hE hE' hF hF' _ h₂ (hs' ▸ h₂)).trans
          ((G.evalSteps_congrL hE' hF' (by simp [ichgTgt, ichgOrd₂, hc]) (hs' ▸ h₂)
            (by simpa [ichgTgt, ichgOrd₂, hc] using hs' ▸ h₂)).trans
          (G.ord₂_val hu rfl hv (win_tgt (u := u) hF) su sv hE' hF' _))))
      (G.winIchg hu rfl hv (win_tgt (u := u) hF)).hom
  | false, h₁, h₂ =>
    have hs' : hs = hs.take u.top ++ hs.drop u.top := (List.take_append_drop _ _).symm
    have hE' : seqOK P a b w (flat (hs.take u.top ++ hs.drop u.top)) := hs' ▸ hE
    have hF' : seqApply P w (flat (hs.take u.top ++ hs.drop u.top)) = F := hs' ▸ hF
    conj₄
      ((G.evalSteps_congrH hs' hE hE' hF hF' _ h₁ (hs' ▸ h₁)).trans
        ((G.evalSteps_congrL hE' hF' (by simp [ichgSrc, ichgOrd₂, hc]) (hs' ▸ h₁)
            (by simpa [ichgSrc, ichgOrd₂, hc] using hs' ▸ h₁)).trans
          (G.ord₂_val hu rfl hv (win_tgt (u := u) hF) su sv hE' hF' _)))
      ((EqConj.comp_eqToHom _ _).trans
        ((G.evalSteps_congrH hs' hE hE' hF hF' _ h₂ (hs' ▸ h₂)).trans
          (G.ord₁_val hu rfl hv (win_tgt (u := u) hF) su sv hE' hF' (hs' ▸ h₂))))
      (G.winIchg hu rfl hv (win_tgt (u := u) hF)).inv

end Val

section Steps

variable {H : List (List Event)} {L : List MStep} {i : Ichg4}

/-- **The value of an interchanger on a list of steps**, with lower step `u` and upper step
`v₀`: its value on the heights before it (`ichgValAt`), whiskered by the values of the steps
before and after it. -/
noncomputable def evalIchg4At (h : i.At P a b w H L u v₀) (hF : seqApply P w (flat H) = F) :
    G.evalSteps H h.1 hF L h.2.1 ⟶ G.evalSteps H h.1 hF _ h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.apply_tgt) (h.apply_ok.apply_ok h.1)
        (h.2.1.apply_ok h.1) (h.apply_ok.apply_tgt.trans hF) (h.2.1.apply_tgt.trans hF)) :=
  have hA := h.parts_ok.1
  have hB := h.parts_ok.2.1
  have hC := h.parts_ok.2.2
  have hEp := hA.apply_ok h.1
  have hFp := hA.apply_tgt.trans hF
  have hRest := (steps3OK_append _ _ _).mpr ⟨hB, hC⟩
  have hRest' := (steps3OK_append _ _ _).mpr ⟨h.htgt, h.rest_ok⟩
  have i₁ := (G.evalSteps_congrL h.1 hF h.split h.2.1 (h.split ▸ h.2.1)).trans
    ((G.evalSteps_append H h.1 hF _ _ _ hA hRest).trans (EqConj.comp (EqConj.refl _)
      (G.evalSteps_append _ hEp hFp _ _ hRest hB hC)))
  have i₂ := (EqConj.comp_eqToHom _ _).trans
    ((G.evalSteps_append H h.1 hF _ _ h.apply_ok hA hRest').trans (EqConj.comp (EqConj.refl _)
      ((G.evalSteps_append _ hEp hFp _ _ hRest' h.htgt h.rest_ok).trans
        ((EqConj.comp (EqConj.refl _) (EqConj.eqToHom_pre _ _ _
          (G.evalSteps_congrH h.ends _ _ _ _ _ hC h.rest_ok)).symm).trans
          (EqConj.of_eq (Category.assoc _ _ _).symm)))))
  conj₄ i₁ i₂ (G.evalSteps H h.1 hF _ hA ◁
    (G.ichgValAt h.su h.sv h.hu.1 h.hv.1 h.lo_len hEp hFp i.lf hB h.htgt ▷
      G.evalSteps _ (hB.apply_ok hEp) (hB.apply_tgt.trans hFp) _ hC))

/-- Lists of steps that are equal have equal values, up to the transport to a common end. -/
theorem evalSteps_comp_congr (hE : seqOK P a b w (flat H)) (hF : seqApply P w (flat H) = F)
    {L L' : List MStep} (hL : L = L') (h : Steps3OK P a b w H L) (h' : Steps3OK P a b w H L')
    {Y : G.evalW a w b hE.src_end ⟶ G.evalW a F b (by rw [← hF]; exact hE.tgt_end)}
    (p : G.evalSeqTo a b w F (flat (steps3Apply P H L)) (h.apply_ok hE) (h.apply_tgt.trans hF) = Y)
    (p' : G.evalSeqTo a b w F (flat (steps3Apply P H L')) (h'.apply_ok hE)
      (h'.apply_tgt.trans hF) = Y) :
    G.evalSteps H hE hF L h ≫ eqToHom p = G.evalSteps H hE hF L' h' ≫ eqToHom p' := by
  subst hL; rfl

/-- **The value of a typed interchanger**. -/
noncomputable def evalIchg4 (hE : seqOK P a b w (flat H)) (h : Ichg4OK P a b w H L i)
    (hF : seqApply P w (flat H) = F) :
    G.evalSteps H hE hF L h.ok ⟶ G.evalSteps H hE hF (i.apply P H L) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.apply_tgt) (h.apply_ok.apply_ok hE)
        (h.ok.apply_ok hE) (h.apply_ok.apply_tgt.trans hF) (h.ok.apply_tgt.trans hF)) :=
  match hp : i.parts P H L with
  | some (u, v₀) =>
    have hA : i.At P a b w H L u v₀ := by
      obtain ⟨u', v₀', hp', hA⟩ := h
      rw [hp] at hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
      exact hA
    G.evalIchg4At hA hF ≫ eqToHom (G.evalSteps_comp_congr _ _ (Ichg4.apply_eq hp).symm _ _ _ _)
  | none => absurd h (by rintro ⟨u', v₀', hp', -⟩; rw [hp] at hp'; cases hp')

end Steps

end Gens3S

end Diagram.Internal.Eval
