module

public import Diagram.Internal.Eval.GStepsWhisk

/-!
# Diagram.Internal.Eval.MergeWhisk — the cone part of a merge cospan whiskered by 1-cells
(PLAN §7.1 K1, `n = 4`)

A merge cospan of a 4-generator's source steps, applied in context, is the shifted cospan
`(m.shift J k, m'.shift J' k)` on heights whose block below the cone is `U' W₁ V'` with
`|U'| = k`. Its cone part (`Gens3S.mergeMid`: the sort of the forward cone, its 3-cells, the
inverse sort of the backward cone) is the cone part of `(m, m')` on `W₁` in the context of `U'`
and `V'`, up to transports (`Gens3S.mergeMid_whisk`).

* `EqConj.inv`, `EqConj.of_eq_comp`, `EqConj.eqToHom_pre`: equality up to transports, for inverses
  and one-sided transports.
* `Gens2S.ctx₃Iso`: `ctx₃` of an invertible 3-cell.
* `Gens3S.mergeMid_whisk`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-- Inverses of isomorphisms equal up to transports are equal up to transports. -/
theorem EqConj.inv {C : Type*} [Category C] {X Y X' Y' : C} (e : X ≅ Y) (e' : X' ≅ Y')
    (h : EqConj e.hom e'.hom) : EqConj e.inv e'.inv := by
  obtain ⟨p, q, hh⟩ := h
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hh
  obtain rfl : e = e' := Iso.ext hh
  exact EqConj.refl _

/-- A morphism equal to another followed by a transport. -/
theorem EqConj.of_eq_comp {C : Type*} [Category C] {X Y Y' : C} {f : X ⟶ Y} {g : X ⟶ Y'}
    {q : Y' = Y} (h : f = g ≫ eqToHom q) : EqConj f g := ⟨rfl, q, by simp [h]⟩

/-- A transport before a morphism. -/
theorem EqConj.eqToHom_pre {C : Type*} [Category C] {W X Y X' Y' : C} (p : W = X) (f : X ⟶ Y)
    (g : X' ⟶ Y') (h : EqConj f g) : EqConj (eqToHom p ≫ f) g := by
  obtain ⟨p', q, rfl⟩ := h
  exact ⟨p.trans p', q, by simp⟩

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B) {a b x y : Nat} {w s U V Z F : Word} {E₁ E₂ : List Event}
  (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
  (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
  (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)

/-- `ctx₃` of an invertible 3-cell. -/
def ctx₃Iso {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (e : φ ≅ ψ) :
    G.ctx hE₁ hU hV hs hZ hW hE₂ hF φ ≅ G.ctx hE₁ hU hV hs hZ hW hE₂ hF ψ where
  hom := G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF e.hom
  inv := G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF e.inv
  hom_inv_id := by rw [← ctx₃_comp, e.hom_inv_id, ctx₃_id]
  inv_hom_id := by rw [← ctx₃_comp, e.inv_hom_id, ctx₃_id]

end Gens2S

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B)

/-- **The cone part of a shifted merge cospan is the cone part in context.** -/
theorem mergeMid_whisk {a b x y : Nat} {U' V' w wb : Word} {hs hsb : List (List Event)}
    {m m' : MergeG} (hU' : wEnd P a U' = some x) (hV' : wEnd P y V' = some b) (J J' : Nat)
    (h : MCospOK P x y w hs m m')
    (hb : MCospOK P a b wb hsb (m.shift J U'.length) (m'.shift J' U'.length))
    (hoff : m.OffsOK P) (hoff' : m'.OffsOK P)
    (hW : seqApply P wb (flat (hsb.take (m.shift J U'.length).j)) =
      U' ++ seqApply P w (flat (hs.take m.j)) ++ V')
    (hZ : wEnd P x (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) = some y)
    (hFB : seqApply P (seqApply P wb (flat (hsb.take (m.shift J U'.length).j)))
      (flat ((hsb.drop (m.shift J U'.length).j).take (m.shift J U'.length).n)) =
      U' ++ seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) ++ V') :
    EqConj (G.mergeMid hb)
      (G.toGens2S.ctx₃ (E₁ := []) (E₂ := []) (Gens2S.nilOK (seqOK.src_end P hb.okX)) hU' hV'
        (seqOK.src_end P h.okX) hZ (Gens2S.nilApply hW) (Gens2S.nilOK (wEnd_append₃ P hU' hZ hV'))
        (Gens2S.nilApply hFB.symm) (G.mergeMid h)) := by
  have hsrc := MergeG.src_shift P hoff J U'.length
  rw [h.src, hb.src] at hsrc
  have hflat : flat ((hsb.drop (m.shift J U'.length).j).take (m.shift J U'.length).n) =
      shiftEvs U'.length (flat ((hs.drop m.j).take m.n)) := by
    simp only [Option.map_some, Option.some.injEq] at hsrc
    rw [hsrc, flat_shiftH]
  have hsrc' := MergeG.src_shift P hoff' J' U'.length
  have hflat' : flat (((m'.shift J' U'.length).src P).getD []) =
      shiftEvs U'.length (flat ((m'.src P).getD [])) := by
    rw [hsrc', h.src'_eq]
    simp only [Option.map_some, Option.getD_some, flat_shiftH]
  have ws := Gens2S.GSteps.Whisk.sortIso hU' hV' G (w := seqApply P w (flat (hs.take m.j)))
    (wb := seqApply P wb (flat (hsb.take (m.shift J U'.length).j))) J h.src hb.src h.sorts
    hb.sorts hoff
  have ws' := Gens2S.GSteps.Whisk.sortIso hU' hV' G (w := seqApply P w (flat (hs.take m.j)))
    (wb := seqApply P wb (flat (hsb.take (m.shift J U'.length).j))) J' h.src'_eq hb.src'_eq
    h.sorts' hb.sorts' hoff'
  have e₁ := ws hW hflat (MergeG.canon_shift P _ _ _) h.okX hb.okX rfl rfl hFB.symm hZ
  have e₃ := ws' hW hflat' (MergeG.canon_shift P _ _ _) h.okX' hb.okX' (G.mid_tgt h)
    (G.mid_tgt hb) hFB.symm hZ
  have e₃' := EqConj.inv _ (G.toGens2S.ctx₃Iso (E₁ := []) (E₂ := [])
    (Gens2S.nilOK (seqOK.src_end P hb.okX)) hU' hV' (seqOK.src_end P h.okX) hZ (Gens2S.nilApply hW)
    (Gens2S.nilOK (wEnd_append₃ P hU' hZ hV')) (Gens2S.nilApply hFB.symm) _) e₃
  let sS := G.sortIso (a := x) (b := y) (seqApply P w (flat (hs.take m.j))) h.src h.sorts
  let sB := G.sortIso (a := a) (b := b) (seqApply P wb (flat (hsb.take (m.shift J U'.length).j)))
    hb.src hb.sorts
  have hcells := MergeG.cells_shift P J U'.length m
  obtain ⟨p₂, q₂, c₂⟩ := G.evalSeq3_whisker (Epre := []) (Epost := [])
    (Gens2S.nilOK (seqOK.src_end P hb.okX)) (Gens2S.nilApply hW) hU' hV' (seqOK.src_end P h.okX) hZ
    (Gens2S.nilOK (wEnd_append₃ P hU' hZ hV')) (Gens2S.nilApply hFB.symm)
    (sS.ok h.okX) h.cells ((sS.tgt h.okX).trans rfl)
    (by rw [MergeG.canon_shift]; simp) (sB.ok hb.okX) (hcells ▸ hb.cells)
    ((sB.tgt hb.okX).trans rfl)
  have e₂c := G.evalSeq3_congrL (sB.ok hb.okX) ((sB.tgt hb.okX).trans rfl) hcells hb.cells
    (hcells ▸ hb.cells)
  have e₂ := (EqConj.of_eq_comp e₂c).trans ⟨p₂, q₂, c₂⟩
  unfold mergeMid
  dsimp only
  rw [Gens2S.ctx₃_comp, Gens2S.ctx₃_comp, Gens2S.ctx₃_comp, Gens2S.ctx₃_eqToHom]
  exact e₁.comp (e₂.comp ((EqConj.eqToHom_pre _ _ _ e₃').trans
    (EqConj.eqToHom_pre _ _ _ (EqConj.refl _)).symm))

end Gens3S

end Diagram.Internal.Eval
