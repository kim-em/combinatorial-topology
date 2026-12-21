module

public import Diagram.Theory.Normalize.Relative.Lawful

/-!
# Mutually inverse pairs in a lawful level

`InvPair L f g`: `f` and `g` are valid, composable both ways, and mutually inverse.
These are the isomorphisms of HRV, and (with degeneracy components) the units of the
normaliser.  The lemmas are the groupoid algebra used throughout: identities,
composites, symmetry, cancellation, and factoring through an isomorphism.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

/-- `f` and `g` are mutually inverse valid maps. -/
structure InvPair (L : Level) (f g : L.Mor) : Prop where
  okf : L.MorOK f
  okg : L.MorOK g
  tf : L.tgt f = L.src g
  tg : L.tgt g = L.src f
  fg : L.comp f g = L.id (L.src f)
  gf : L.comp g f = L.id (L.src g)

namespace InvPair

variable (hL : Lawful L)
include hL

omit hL in
theorem symm {f g : L.Mor} (h : InvPair L f g) : InvPair L g f :=
  ⟨h.okg, h.okf, h.tg, h.tf, h.gf, h.fg⟩

theorem id (a : L.Obj) (ha : L.ObjOK a) : InvPair L (L.id a) (L.id a) where
  okf := hL.id_ok a ha
  okg := hL.id_ok a ha
  tf := by rw [hL.tgt_id, hL.src_id]
  tg := by rw [hL.tgt_id, hL.src_id]
  fg := by rw [hL.id_id a ha, hL.src_id]
  gf := by rw [hL.id_id a ha, hL.src_id]

/-- `x ≫ f ≫ g = x`. -/
theorem cancel {f g x : L.Mor} (h : InvPair L f g) (hx : L.MorOK x) (hxt : L.tgt x = L.src f) :
    L.comp (L.comp x f) g = x := by
  rw [hL.assoc _ _ _ hx h.okf h.okg hxt h.tf, h.fg, ← hxt, hL.comp_id _ hx]

theorem comp {f f' g g' : L.Mor} (hf : InvPair L f f') (hg : InvPair L g g') (h : L.tgt f = L.src g) :
    InvPair L (L.comp f g) (L.comp g' f') where
  okf := hL.comp_ok _ _ hf.okf hg.okf h
  okg := hL.comp_ok _ _ hg.okg hf.okg (by rw [hg.tg, ← h, hf.tf])
  tf := by rw [hL.tgt_comp _ _ h, hL.src_comp _ _ (by rw [hg.tg, ← h, hf.tf]), hg.tf]
  tg := by rw [hL.tgt_comp _ _ (by rw [hg.tg, ← h, hf.tf]), hf.tg, hL.src_comp _ _ h]
  fg := by
    have e1 : L.tgt g' = L.src f' := by rw [hg.tg, ← h, hf.tf]
    rw [← hL.assoc _ _ _ (hL.comp_ok _ _ hf.okf hg.okf h) hg.okg hf.okg
      (by rw [hL.tgt_comp _ _ h, hg.tf]) e1, cancel hL hg hf.okf h, hf.fg, hL.src_comp _ _ h]
  gf := by
    have e1 : L.tgt g' = L.src f' := by rw [hg.tg, ← h, hf.tf]
    rw [← hL.assoc _ _ _ (hL.comp_ok _ _ hg.okg hf.okg e1) hf.okf hg.okf
      (by rw [hL.tgt_comp _ _ e1, hf.tg]) h, cancel hL hf.symm hg.okg e1, hg.gf, hL.src_comp _ _ e1]

/-- Isomorphisms are monic. -/
theorem mono {d d' g₁ g₂ : L.Mor} (h : InvPair L d d') (h₁ : L.MorOK g₁) (h₂ : L.MorOK g₂)
    (e₁ : L.tgt g₁ = L.src d) (e₂ : L.tgt g₂ = L.src d) (e : L.comp g₁ d = L.comp g₂ d) : g₁ = g₂ := by
  rw [← cancel hL h h₁ e₁, ← cancel hL h h₂ e₂, e]

/-- Two-out-of-three: if `g ≫ d` and `d` are isomorphisms, so is `g`. -/
theorem of_comp {g d d' k : L.Mor} (hd : InvPair L d d') (hgd : InvPair L (L.comp g d) k)
    (hg : L.MorOK g) (h : L.tgt g = L.src d) : InvPair L g (L.comp d k) := by
  have hsg : L.src (L.comp g d) = L.src g := hL.src_comp _ _ h
  have htk : L.tgt d = L.src k := by rw [← hL.tgt_comp _ _ h, hgd.tf]
  have okdk := hL.comp_ok _ _ hd.okf hgd.okg htk
  have ekg : L.comp k g = d' := by
    have e : L.comp (L.comp k g) d = L.comp d' d := by
      rw [hL.assoc _ _ _ hgd.okg hg hd.okf (by rw [hgd.tg, hsg]) h, hgd.gf, hd.gf, ← htk, hd.tf]
    exact mono hL hd (hL.comp_ok _ _ hgd.okg hg (by rw [hgd.tg, hsg]))
      hd.okg (by rw [hL.tgt_comp _ _ (by rw [hgd.tg, hsg]), h]) hd.tg e
  refine ⟨hg, okdk, by rw [h, hL.src_comp _ _ htk], ?_, ?_, ?_⟩
  · rw [hL.tgt_comp _ _ htk, hgd.tg, hsg]
  · rw [← hL.assoc _ _ _ hg hd.okf hgd.okg h htk, hgd.fg, hsg]
  · rw [hL.assoc _ _ _ hd.okf hgd.okg hg htk (by rw [hgd.tg, hsg]), ekg, hd.fg, hL.src_comp _ _ htk]

/-- Every valid map into the target of an isomorphism factors through it. -/
theorem factors {u u' f : L.Mor} (h : InvPair L u u') (hf : L.MorOK f) (hft : L.tgt f = L.tgt u) :
    L.MorOK (L.comp f u') ∧ L.tgt (L.comp f u') = L.src u ∧ L.comp (L.comp f u') u = f := by
  have e : L.tgt f = L.src u' := by rw [hft, h.tf]
  refine ⟨hL.comp_ok _ _ hf h.okg e, by rw [hL.tgt_comp _ _ e, h.tg], ?_⟩
  rw [hL.assoc _ _ _ hf h.okg h.okf e h.tg, h.gf, ← e, hL.comp_id _ hf]

/-- Conjugating a commutative square by isomorphisms: from `a ≫ b = c ≫ d` with
`b`, `c` invertible, `c⁻¹ ≫ a = d ≫ b⁻¹`. -/
theorem conj {a b b' c c' d : L.Mor} (hb : InvPair L b b') (hc : InvPair L c c') (oka : L.MorOK a)
    (okd : L.MorOK d) (h1 : L.tgt a = L.src b) (h2 : L.tgt c = L.src d) (e : L.comp a b = L.comp c d) :
    L.comp c' a = L.comp d b' := by
  have hsa : L.src a = L.tgt c' := by rw [← hL.src_comp _ _ h1, e, hL.src_comp _ _ h2, hc.tg]
  have okc'a := hL.comp_ok _ _ hc.okg oka hsa.symm
  have htd : L.tgt d = L.src b' := by rw [← hL.tgt_comp _ _ h2, ← e, hL.tgt_comp _ _ h1, hb.tf]
  calc L.comp c' a = L.comp (L.comp (L.comp c' a) b) b' :=
        (cancel hL hb okc'a (by rw [hL.tgt_comp _ _ hsa.symm, h1])).symm
    _ = L.comp (L.comp c' (L.comp c d)) b' := by rw [hL.assoc _ _ _ hc.okg oka hb.okf hsa.symm h1, e]
    _ = L.comp d b' := by
        rw [← hL.assoc _ _ _ hc.okg hc.okf okd hc.tg h2, hc.gf, ← hc.tf, h2, hL.id_comp _ okd]

end InvPair

end Diagram.Theory.Normalize.Relative
