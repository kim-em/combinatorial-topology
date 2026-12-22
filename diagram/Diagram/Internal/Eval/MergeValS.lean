module

public import Diagram.Internal.Eval.GSortS
public import Diagram.Internal.Eval.Resolve3H

/-!
# Diagram.Internal.Eval.MergeValS — the values of cospan steps in a Gray-enriched
sesquicategory (PLAN §7.1 K1, `n = 4`)

The values of `Eval.MergeVal`, `Eval.MergeSeg` and `Eval.Resolve3H` in a `GraySesquiI`. The
merge cones, their typing (`MCospOK`, `MStep.OK`, `Steps3OK`) and the reading of 3-diagrams as
cospan steps are those of dimension 3; only the values change. A merge cospan has the value

  flat (src m) → canon m → canon' m = canon m' ← flat (src m')

the sort of the forward cone (`Gens2S.sortSteps`, composites of the interchanger `ι`), its
3-cells as 3-events (`Gens3S.evalSeq3`), and the inverse of the sort of the backward cone, in the
context of the heights below and above the cone.

* `Gens2S.ctx_split`, `Gens2S.inCtx`: a 3-cell in an event context, whiskered in the hom Gray
  category by the values of the events before and after it.
* `Gens3S.sortIso`, `Gens3S.mergeMid`, `Gens3S.mergeVal`: the value of a merge cospan.
* `Gens3S.segsVal`, `Gens3S.mstepVal`: the value of a cospan step, the composite of its
  segments, from the top down.
* `Gens3S.evalSteps`, `Gens3S.evalCell3H`, `Gens3S.evalCell3H_unique`: the value of a list of
  steps, and of a checked 3-cell resolved into steps; it depends only on the cell.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui GraySesquiI
open scoped Bicategory

universe w₄ w₃ w₂ v u

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

section Ctx

variable {a b : Nat} {w W₁ W₂ F : Word} {E₁ X X' E₂ : List Event}
  (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁) (hX : seqOK P a b W₁ X)
  (hW₂ : seqApply P W₁ X = W₂) (h₂ : seqOK P a b W₂ E₂) (hF : seqApply P W₂ E₂ = F)

theorem ctx_split : G.evalSeqTo a b w F (E₁ ++ (X ++ E₂)) (Gens2G.ctx_ok h₁ hW₁ hX hW₂ h₂)
      (Gens2G.ctx_tgt hW₁ hW₂ hF) =
    G.evalSeqTo a b w W₁ E₁ h₁ hW₁ ≫ G.evalSeqTo a b W₁ W₂ X hX hW₂ ≫
      G.evalSeqTo a b W₂ F E₂ h₂ hF := by
  rw [G.evalSeqTo_append' _ _ h₁ hW₁ ((seqOK_append P).mpr ⟨hX, hW₂ ▸ h₂⟩)
    (by rw [seqApply_append, hW₂, hF]), G.evalSeqTo_append' _ _ hX hW₂ h₂ hF]

/-- **A 3-cell in an event context**: a 3-cell between the values of `X` and `X'`, after the
events `E₁` and before the events `E₂`, whiskered by their values in the hom Gray category. -/
def inCtx (hX' : seqOK P a b W₁ X') (hW₂' : seqApply P W₁ X' = W₂)
    (Θ : G.evalSeqTo a b W₁ W₂ X hX hW₂ ⟶ G.evalSeqTo a b W₁ W₂ X' hX' hW₂') :
    G.evalSeqTo a b w F (E₁ ++ (X ++ E₂)) (Gens2G.ctx_ok h₁ hW₁ hX hW₂ h₂)
        (Gens2G.ctx_tgt hW₁ hW₂ hF) ⟶
      G.evalSeqTo a b w F (E₁ ++ (X' ++ E₂)) (Gens2G.ctx_ok h₁ hW₁ hX' hW₂' h₂)
        (Gens2G.ctx_tgt hW₁ hW₂' hF) :=
  eqToHom (G.ctx_split h₁ hW₁ hX hW₂ h₂ hF) ≫
    G.evalSeqTo a b w W₁ E₁ h₁ hW₁ ⊲ (Θ ⊳ G.evalSeqTo a b W₂ F E₂ h₂ hF) ≫
    eqToHom (G.ctx_split h₁ hW₁ hX' hW₂' h₂ hF).symm

end Ctx

end Gens2S

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B)

/-! ## Merge cospans -/

/-- **The sort of a merge cone** as a reordering: from its flat source order to its canonical
order. -/
noncomputable def sortIso {a b : Nat} (w : Word) {m : MergeG} {src : List (List Event)}
    (hsrc : m.src P = some src) (hm : m.Sorts P) :
    G.toGens2S.GSteps a b w (flat src) (m.canon P) :=
  (Gens2S.GSteps.ofEq (m.srcK_fst P hsrc).symm).trans
    ((Gens2S.sortSteps (G := G.toGens2S) (m.srcK P) w hm.1).trans (Gens2S.GSteps.ofEq hm.2))

variable {a b : Nat} {w F : Word} {hs : List (List Event)} {m m' : MergeG}

include G in
/-- The canonical word between the two legs: the word after the cone. -/
theorem mid_tgt (h : MCospOK P a b w hs m m') :
    seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((m'.src P).getD [])) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) := by
  have s := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src
    h.sorts
  have s' := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src'_eq
    h.sorts'
  rw [← s'.tgt h.okX', ← h.apply, h.cells.apply_tgt, s.tgt h.okX]

/-- The value of the cone part of a merge cospan, on the word below the cone. -/
noncomputable def mergeMid (h : MCospOK P a b w hs m m') :
    G.evalSeqTo a b (seqApply P w (flat (hs.take m.j))) _ (flat ((hs.drop m.j).take m.n))
        h.okX rfl ⟶
      G.evalSeqTo a b (seqApply P w (flat (hs.take m.j))) _ (flat ((m'.src P).getD []))
        h.okX' (G.mid_tgt h) :=
  have s := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src
    h.sorts
  have s' := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src'_eq
    h.sorts'
  (s.iso h.okX rfl).hom ≫
    G.evalSeq3 (m.canon P) (s.ok h.okX) ((s.tgt h.okX).trans rfl) (m.cells P) h.cells ≫
    eqToHom (G.evalSeqTo_congr h.apply _ (s'.ok h.okX') _
      ((s'.tgt h.okX').trans (G.mid_tgt h))) ≫
    (s'.iso h.okX' (G.mid_tgt h)).inv

/-- **The value of a merge cospan**: the sort of the forward cone, its 3-cells, and the inverse
of the sort of the backward cone, in the context of the heights below and above. -/
noncomputable def mergeVal (h : MCospOK P a b w hs m m') (hF : seqApply P w (flat hs) = F) :
    G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (mNext P m m' hs)) h.next (h.tgt.trans hF) :=
  have hF₂ : seqApply P (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) (flat (hs.drop (m.j + m.n))) = F := by
    rw [← hF, (MCospOK.flat_split (hs := hs) (m := m)), seqApply_append, seqApply_append]
  eqToHom (G.evalSeqTo_congr (MCospOK.flat_split (hs := hs) (m := m)) _
      (Gens2G.ctx_ok h.ok₁ rfl h.okX rfl h.ok₂) _ (Gens2G.ctx_tgt rfl rfl hF₂)) ≫
    G.inCtx h.ok₁ rfl h.okX rfl h.ok₂ hF₂ h.okX' (G.mid_tgt h) (G.mergeMid h) ≫
    eqToHom (G.evalSeqTo_congr
      (MCospOK.flat_next (P := P) (hs := hs) (m := m) (m' := m')).symm _ _ _ _)

/-! ## Cospan steps -/

/-- The value of typed segments: the vertical composite of their values, in order. -/
noncomputable def segsVal : (hs : List (List Event)) → (L : List (MergeG × MergeG)) →
    (h : SegsOK P a b w hs L) → (hF : seqApply P w (flat hs) = F) →
    (G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (segsNext P hs L)) h.next_ok (h.next_tgt.trans hF))
  | _, [], _, _ => 𝟙 _
  | hs, (m, m') :: r, h, hF =>
    G.mergeVal h.1 hF ≫ segsVal (mNext P m m' hs) r h.2 (h.1.tgt.trans hF)

/-- **The value of a cospan step**: the values of its segments, from the top down. -/
noncomputable def mstepVal (s : MStep) (h : s.OK P a b w hs)
    (hF : seqApply P w (flat hs) = F) :
    G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (s.next P hs)) h.next_ok (h.next_tgt.trans hF) :=
  G.segsVal hs s.segs h hF

/-- The value of a typed list of steps: the vertical composite of their values. -/
noncomputable def evalSteps : (hs : List (List Event)) → (hE : seqOK P a b w (flat hs)) →
    (hF : seqApply P w (flat hs) = F) → (L : List MStep) → (h : Steps3OK P a b w hs L) →
    (G.evalSeqTo a b w F (flat hs) hE hF ⟶
      G.evalSeqTo a b w F (flat (steps3Apply P hs L)) (h.apply_ok hE) (h.apply_tgt.trans hF))
  | _, _, _, [], _ => 𝟙 _
  | hs, _, hF, s :: L, h =>
    G.mstepVal s h.1.1 hF ≫
      evalSteps (s.next P hs) h.1.1.next_ok (h.1.1.next_tgt.trans hF) L h.2

/-- **The value of a checked 3-cell resolved into steps**, in a Gray-enriched sesquicategory
with the interchanger: a 3-cell between the values of the canonical event lists of its source
and target. -/
noncomputable def evalCell3H {s t : Diag 2} {c : Cell P 3 s t} (r : Resolution3H c) :
    G.evalSeqTo _ _ _ _ (flat r.hs) r.okE rfl ⟶
      G.evalSeqTo _ _ _ _ (flat (steps3Apply P r.hs r.L)) (r.ok.apply_ok r.okE)
        r.ok.apply_tgt :=
  G.evalSteps r.hs r.okE rfl r.L r.ok

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell3H_unique (hT : Tagged P) {s t : Diag 2} {c : Cell P 3 s t}
    (r r' : Resolution3H c) : HEq (G.evalCell3H r) (G.evalCell3H r') := by
  rw [Resolution3H.ext_tagged hT r r']

end Gens3S

end Diagram.Internal.Eval
