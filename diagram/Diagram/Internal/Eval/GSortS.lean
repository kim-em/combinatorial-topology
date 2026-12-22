module

public import Diagram.Internal.Eval.IchgS
public import Diagram.Internal.Eval.GSort
public import Diagram.Internal.Eval.Ctr

/-!
# Diagram.Internal.Eval.GSortS — reorderings and contractions in a Gray-enriched
sesquicategory (PLAN §7.1 K1, `n = 4`)

The values of `Eval.GSort` and `Eval.Ctr` in a `GraySesquiI`: reordering the events of a list is
an invertible 3-cell, a composite of interchangers `ι` of 2-cells along a 0-cell
(`Gens2S.ichgIn`). The keyed insertion sort and its validity conditions (`insK`, `sortK`,
`InsOK`, `SortOK`) are those of `Eval.GSort`; only the values change.

* `Gens2S.evalSeqTo_append'`: the value of a concatenation, through any intermediate word.
* `Gens2S.GSteps`: a reordering of `es` into `es'` on `w` (typing is kept, the final word does
  not change, and an invertible 3-cell between the values). `refl`, `trans`, `ofEq`, `vac`,
  `pre`, `cons`, `app`, and `swap` (two consecutive disjoint events, `ichgIn`).
* `Gens2S.swapK`, `Gens2S.insSteps`, `Gens2S.sortSteps`: **the sort as a reordering**, under
  `SortOK`.
* `Gens2S.ctrIso`: the value of a contraction of two one-event heights (`Ctr`), the interchanger
  in context if the left event comes first, and an identity otherwise.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui GraySesquiI
open scoped Bicategory

universe w₄ w₃ w₂ v u

variable {P : CheckedPres}

namespace Gens2S

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] (G : Gens2S P B)

/-- A concatenation of events, through any intermediate word. -/
theorem evalSeqTo_append' {a b : Nat} {w W₁ F : Word} {A C : List Event}
    (h : seqOK P a b w (A ++ C)) (hF : seqApply P w (A ++ C) = F) (hA : seqOK P a b w A)
    (hW₁ : seqApply P w A = W₁) (hC : seqOK P a b W₁ C) (hF₁ : seqApply P W₁ C = F) :
    G.evalSeqTo a b w F (A ++ C) h hF =
      G.evalSeqTo a b w W₁ A hA hW₁ ≫ G.evalSeqTo a b W₁ F C hC hF₁ := by
  subst hW₁ hF₁
  unfold evalSeqTo
  rw [G.evalSeq_append w A C h]
  simp

/-! ## Reorderings -/

/-- **A reordering** of `es` into `es'` on `w`: if `es` is typed, so is `es'`, with the same
final word, and an invertible 3-cell between their values. -/
structure GSteps (a b : Nat) (w : Word) (es es' : List Event) where
  ok : seqOK P a b w es → seqOK P a b w es'
  tgt : seqOK P a b w es → seqApply P w es' = seqApply P w es
  iso : (h : seqOK P a b w es) → {F : Word} → (hF : seqApply P w es = F) →
    (G.evalSeqTo a b w F es h hF ≅ G.evalSeqTo a b w F es' (ok h) ((tgt h).trans hF))

variable {G}

namespace GSteps

variable {a b : Nat}

/-- The identity reordering. -/
def refl (w : Word) (es : List Event) : G.GSteps a b w es es :=
  ⟨id, fun _ => rfl, fun _ _ _ => Iso.refl _⟩

/-- Reorderings compose. -/
def trans {w : Word} {es es' es'' : List Event} (s : G.GSteps a b w es es')
    (s' : G.GSteps a b w es' es'') : G.GSteps a b w es es'' :=
  ⟨fun h => s'.ok (s.ok h), fun h => (s'.tgt (s.ok h)).trans (s.tgt h),
    fun h _ hF => s.iso h hF ≪≫ s'.iso (s.ok h) ((s.tgt h).trans hF)⟩

/-- Equal lists. -/
def ofEq {w : Word} {es es' : List Event} (e : es = es') : G.GSteps a b w es es' :=
  e ▸ refl w es

/-- A reordering of an untyped list. -/
def vac {w : Word} {es : List Event} (es' : List Event) (hn : ¬ seqOK P a b w es) :
    G.GSteps a b w es es' :=
  ⟨fun h => absurd h hn, fun h => absurd h hn, fun h => absurd h hn⟩

/-- A reordering after a list of events `A`: whiskered in the hom Gray category by its
value. -/
def pre {w : Word} (A : List Event) {es es' : List Event}
    (s : G.GSteps a b (seqApply P w A) es es') : G.GSteps a b w (A ++ es) (A ++ es') :=
  ⟨fun h => (seqOK_append P).mpr ⟨((seqOK_append P).mp h).1, s.ok ((seqOK_append P).mp h).2⟩,
    fun h => by rw [seqApply_append, seqApply_append, s.tgt ((seqOK_append P).mp h).2],
    fun h F hF =>
      eqToIso (G.evalSeqTo_append' h hF ((seqOK_append P).mp h).1 rfl
          ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        grayWLIso (G.evalSeqTo a b w _ A ((seqOK_append P).mp h).1 rfl)
          (s.iso ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        eqToIso (G.evalSeqTo_append' _ _ ((seqOK_append P).mp h).1 rfl
          (s.ok ((seqOK_append P).mp h).2) _).symm⟩

/-- A reordering after one event. -/
def cons {w : Word} (x : Event) {es es' : List Event}
    (s : G.GSteps a b (evApply P w x) es es') : G.GSteps a b w (x :: es) (x :: es') :=
  pre (w := w) [x] s

/-- A reordering before a list of events `R`: whiskered in the hom Gray category by its
value. -/
def app {w : Word} {es es' : List Event} (s : G.GSteps a b w es es') (R : List Event) :
    G.GSteps a b w (es ++ R) (es' ++ R) :=
  ⟨fun h => (seqOK_append P).mpr ⟨s.ok ((seqOK_append P).mp h).1,
      (s.tgt ((seqOK_append P).mp h).1) ▸ ((seqOK_append P).mp h).2⟩,
    fun h => by rw [seqApply_append, seqApply_append, s.tgt ((seqOK_append P).mp h).1],
    fun h F hF =>
      eqToIso (G.evalSeqTo_append' h hF ((seqOK_append P).mp h).1 rfl
          ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        grayWRIso (s.iso ((seqOK_append P).mp h).1 rfl)
          (G.evalSeqTo a b _ F R ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        eqToIso (G.evalSeqTo_append' _ _ (s.ok ((seqOK_append P).mp h).1)
          (s.tgt ((seqOK_append P).mp h).1) ((seqOK_append P).mp h).2 _).symm⟩

end GSteps

/-! ## Swapping two events -/

section Swap

variable [GraySesquiI.{w₄, w₃, w₂, v} B]
  {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
  (hk : k₁ + t₁.cospans.length ≤ k₂) (rest : List Event)

/-- **Two consecutive disjoint events swapped**, the second lying right of the first's target
block: the interchanger `ι` in context. -/
noncomputable def GSteps.swap :
    G.GSteps a b w ((k₁, i₁) :: (k₂, i₂) :: rest)
      ((k₂ + s₁.cospans.length - t₁.cospans.length, i₂) :: (k₁, i₁) :: rest) :=
  ⟨Gens2G.swapE_ok hst₁ hst₂ hk rest, Gens2G.swapE_tgt hst₁ hst₂ hk rest, fun h _F hF =>
    have f := Gens2G.swapFive hst₁ hst₂ hk rest h
    have e₁ := Gens2G.swap_l₁ rest f
    have e₂ := Gens2G.swap_l₂ rest f
    eqToIso (G.evalSeqTo_congr e₁ _ (e₁ ▸ h) _ (e₁ ▸ hF)) ≪≫
      G.ichgIn hst₁ hst₂ f.1 (w := w) (E₁ := []) (e₁ ▸ h) (e₂ ▸ Gens2G.swapE_ok hst₁ hst₂ hk rest h)
        (e₁ ▸ hF) (e₂ ▸ (Gens2G.swapE_tgt hst₁ hst₂ hk rest h).trans hF) ≪≫
      eqToIso (G.evalSeqTo_congr e₂.symm _ _ _ _)⟩

end Swap

/-! ## The sort as a reordering -/

variable [GraySesquiI.{w₄, w₃, w₂, v} B] {a b : Nat}

/-- The two events of a swap with declared boundaries, or an untyped list. -/
noncomputable def swapK (w : Word) (x y : Event) (hk : x.1 + tgtLen P x.2 ≤ y.1)
    (rest : List Event) : G.GSteps a b w (x :: y :: rest) (unshift P x y :: x :: rest) :=
  match hst₁ : bd2 P .cell x.2, hst₂ : bd2 P .cell y.2 with
  | some (s₁, t₁), some (s₂, t₂) => by
    rcases x with ⟨k₁, i₁⟩
    rcases y with ⟨k₂, i₂⟩
    have e : unshift P (k₁, i₁) (k₂, i₂) =
        (k₂ + s₁.cospans.length - t₁.cospans.length, i₂) := by
      simp [unshift, srcLen_eq hst₁, tgtLen_eq hst₁]
    rw [e]
    exact GSteps.swap hst₁ hst₂ (by rw [tgtLen_eq hst₁] at hk; exact hk) rest
  | none, _ => GSteps.vac _ fun h => by
      obtain ⟨s, t, -, -, hst, -⟩ := h.1; rw [hst₁] at hst; cases hst
  | some _, none => GSteps.vac _ fun h => by
      obtain ⟨s, t, -, -, hst, -⟩ := h.2.1; rw [hst₂] at hst; cases hst

/-- **Insertion as a reordering.** -/
noncomputable def insSteps (x : KEv) : (L : List KEv) → (w : Word) → InsOK P x L →
    G.GSteps a b w ((x :: L).map Prod.fst) ((insK P x L).map Prod.fst)
  | [], w, _ => GSteps.refl w _
  | y :: L, w, h =>
    if hxy : y.2 ≤ x.2 then GSteps.ofEq (by simp [insK, hxy])
    else
      have h' : x.1.1 + tgtLen P x.1.2 ≤ y.1.1 ∧ InsOK P x L := h.resolve_left hxy
      (swapK w x.1 y.1 h'.1 (L.map Prod.fst)).trans
        ((GSteps.cons (unshift P x.1 y.1) (insSteps x L _ h'.2)).trans
          (GSteps.ofEq (by simp [insK, hxy])))

/-- **Insertion sort as a reordering**: under `SortOK`, every intermediate list is typed. -/
noncomputable def sortSteps : (L : List KEv) → (w : Word) → SortOK P L →
    G.GSteps a b w (L.map Prod.fst) ((sortK P L).map Prod.fst)
  | [], w, _ => GSteps.refl w _
  | x :: L, w, h =>
    (GSteps.cons x.1 (sortSteps L _ h.1)).trans (insSteps x (sortK P L) w h.2)

/-! ## Contractions -/

variable (G) {w F : Word} {hs : List (List Event)} {c : Ctr}

/-- The value of a contraction whose left event comes first, given the cut of the word. -/
def ctrIsoLf (h : c.OK P a b w hs) (hF : seqApply P w (flat hs) = F) (hlf : c.lf = true)
    {s₁ t₁ s₂ t₂ : Diag 1} (hst₁ : bd2 P .cell c.x.2 = some (s₁, t₁))
    (hst₂ : bd2 P .cell c.y.2 = some (s₂, t₂))
    (f : {f : Five P a b (seqApply P w (flat (hs.take c.j))) s₁ t₁ s₂ t₂ //
      c.x.1 = f.U.length ∧ (c.y' P).1 = f.U.length + t₁.cospans.length + f.M.length ∧
        c.y.1 = f.U.length + s₁.cospans.length + f.M.length}) :
    G.evalSeqTo a b w F (flat hs) h.1 hF ≅
      G.evalSeqTo a b w F (flat (c.apply hs)) h.apply_ok (h.apply_tgt.trans hF) :=
  have e₁ := Gens2G.ctr_flat₁ h hlf f.1 f.2
  have e₂ := Gens2G.ctr_flat₂ (hs := hs) f.1 f.2
  eqToIso (G.evalSeqTo_congr e₁ _ (e₁ ▸ h.1) _ (e₁ ▸ hF)) ≪≫
    G.ichgIn hst₁ hst₂ f.1 (e₁ ▸ h.1) (e₂ ▸ h.apply_ok) (e₁ ▸ hF)
      (e₂ ▸ h.apply_tgt.trans hF) ≪≫
    eqToIso (G.evalSeqTo_congr e₂.symm _ _ _ _)

/-- **The value of a contraction**: the invertible 3-cell from the value of the heights before
it to the value of the merged heights. If the left event comes first, it is the interchanger `ι`
in context; otherwise the event lists are equal and it is an identity. -/
noncomputable def ctrIso (h : c.OK P a b w hs) (hF : seqApply P w (flat hs) = F) :
    G.evalSeqTo a b w F (flat hs) h.1 hF ≅
      G.evalSeqTo a b w F (flat (c.apply hs)) h.apply_ok (h.apply_tgt.trans hF) :=
  if hlf : c.lf = true then
    match hst₁ : bd2 P .cell c.x.2, hst₂ : bd2 P .cell c.y.2 with
    | some (s₁, t₁), some (s₂, t₂) =>
      G.ctrIsoLf h hF hlf hst₁ hst₂ (Classical.choice (h.five hlf hst₁ hst₂))
    | none, _ => absurd h.bd₁ (by rw [hst₁]; simp)
    | some _, none => absurd h (by
        intro h
        obtain ⟨-, ⟨s₂, t₂, -, -, hst₂', -⟩, -⟩ := h.pair hlf
        exact absurd (hst₂.symm.trans hst₂') (by simp))
  else
    eqToIso (G.evalSeqTo_congr (by rw [h.flat_eq, Ctr.flat_src_rf hlf, Ctr.flat_apply]) _ _ _ _)

end Gens2S

end Diagram.Internal.Eval
