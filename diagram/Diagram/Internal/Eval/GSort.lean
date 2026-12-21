module

public import Diagram.Internal.Eval.GrayCoh
public import Diagram.Internal.Eval.Schedule

/-!
# Diagram.Internal.Eval.GSort — sorting event lists by interchangers (PLAN §7.1 K1)

In a Gray category, reordering the events of a list is not an equality but an invertible
3-cell, a composite of interchangers. This file builds one such composite for a fixed sorting
procedure, insertion sort on keys.

* `Gens2G.GSteps G a b w es es'`: a reordering of `es` into `es'` on `w`. If `es` is typed, so is
  `es'`, it ends at the same word, and the two values are related by an invertible 3-cell.
  `refl`, `trans`, `ofEq`, `cons` (after an event), `app` (before a list) and `swap` (two
  consecutive disjoint events, `ichgIn`).
* `KEv`: an event with a key. `insK` inserts an event into a list of decreasing keys: it moves
  past every event of larger key, each of which lies to its right. `InsOK` says each such event
  does lie right of the inserted event's target block (decidable). `sortK`, `SortOK`: insertion
  sort.
* `Gens2G.insSteps`, `Gens2G.sortSteps`: **the sort as a reordering.** Under `SortOK` (decided on
  the data), every intermediate list is typed, by `swap_ok`; this is the sort-typing lemma.

Events with equal keys keep their order (the sort is stable). The value of a merge cone
(`Eval.MergeVal`) sorts the flat source order by item, right to left.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

variable {P : CheckedPres}

/-! ## Keyed insertion sort -/

/-- An event with a key. -/
abbrev KEv := Event × Nat

section Sorting

variable (P)

/-- The event `y`, after the event `x` to its left has been undone. -/
def unshift (x : Event) (y : Event) : Event := (y.1 + srcLen P x.2 - tgtLen P x.2, y.2)

/-- Insert an event into a list of decreasing keys. It moves past every event of larger key. -/
def insK (x : KEv) : List KEv → List KEv
  | [] => [x]
  | y :: L => if y.2 ≤ x.2 then x :: y :: L else (unshift P x.1 y.1, y.2) :: insK x L

/-- Every event the inserted event moves past lies right of its target block. -/
def InsOK (x : KEv) : List KEv → Prop
  | [] => True
  | y :: L => y.2 ≤ x.2 ∨ (x.1.1 + tgtLen P x.1.2 ≤ y.1.1 ∧ InsOK x L)

instance (x : KEv) : (L : List KEv) → Decidable (InsOK P x L)
  | [] => isTrue trivial
  | _ :: L =>
    have := (instDecidableInsOK x L)
    inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- Insertion sort, by decreasing key. -/
def sortK : List KEv → List KEv
  | [] => []
  | x :: L => insK P x (sortK L)

/-- Every insertion of the sort is valid. -/
def SortOK : List KEv → Prop
  | [] => True
  | x :: L => SortOK L ∧ InsOK P x (sortK P L)

instance : (L : List KEv) → Decidable (SortOK P L)
  | [] => isTrue trivial
  | _ :: L =>
    have := (instDecidableSortOK L)
    inferInstanceAs (Decidable (_ ∧ _))

end Sorting

/-! ## Reorderings -/

namespace Gens2G

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens2G P B)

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

/-- A reordering after a list of events `A`. -/
def pre {w : Word} (A : List Event) {es es' : List Event}
    (s : G.GSteps a b (seqApply P w A) es es') : G.GSteps a b w (A ++ es) (A ++ es') :=
  ⟨fun h => (seqOK_append P).mpr ⟨((seqOK_append P).mp h).1, s.ok ((seqOK_append P).mp h).2⟩,
    fun h => by rw [seqApply_append, seqApply_append, s.tgt ((seqOK_append P).mp h).2],
    fun h F hF =>
      eqToIso (G.evalSeqTo_append' h hF ((seqOK_append P).mp h).1 rfl
          ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        Bicategory.whiskerLeftIso (G.evalSeqTo a b w _ A ((seqOK_append P).mp h).1 rfl)
          (s.iso ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        eqToIso (G.evalSeqTo_append' _ _ ((seqOK_append P).mp h).1 rfl
          (s.ok ((seqOK_append P).mp h).2) _).symm⟩

/-- A reordering after one event. -/
def cons {w : Word} (x : Event) {es es' : List Event}
    (s : G.GSteps a b (evApply P w x) es es') : G.GSteps a b w (x :: es) (x :: es') :=
  pre (w := w) [x] s

/-- A reordering before a list of events `R`. -/
def app {w : Word} {es es' : List Event} (s : G.GSteps a b w es es') (R : List Event) :
    G.GSteps a b w (es ++ R) (es' ++ R) :=
  ⟨fun h => (seqOK_append P).mpr ⟨s.ok ((seqOK_append P).mp h).1,
      (s.tgt ((seqOK_append P).mp h).1) ▸ ((seqOK_append P).mp h).2⟩,
    fun h => by rw [seqApply_append, seqApply_append, s.tgt ((seqOK_append P).mp h).1],
    fun h F hF =>
      eqToIso (G.evalSeqTo_append' h hF ((seqOK_append P).mp h).1 rfl
          ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        Bicategory.whiskerRightIso (s.iso ((seqOK_append P).mp h).1 rfl)
          (G.evalSeqTo a b _ F R ((seqOK_append P).mp h).2 (by rw [← hF, seqApply_append])) ≪≫
        eqToIso (G.evalSeqTo_append' _ _ (s.ok ((seqOK_append P).mp h).1)
          (s.tgt ((seqOK_append P).mp h).1) ((seqOK_append P).mp h).2 _).symm⟩

end GSteps

/-! ## Swapping two events -/

section Swap

variable {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
  (hk : k₁ + t₁.cospans.length ≤ k₂) (rest : List Event)

include hst₁ hst₂ hk in
theorem swapE_ok (h : seqOK P a b w ((k₁, i₁) :: (k₂, i₂) :: rest)) :
    seqOK P a b w ((k₂ + s₁.cospans.length - t₁.cospans.length, i₂) :: (k₁, i₁) :: rest) := by
  have h' : seqOK P a b w ([(k₁, i₁), (k₂, i₂)] ++ rest) := h
  have hp := ((seqOK_append P).mp h').1
  have hk₃ : k₂ + s₁.cospans.length - t₁.cospans.length + t₁.cospans.length =
      k₂ + s₁.cospans.length := by omega
  have ht := swap_tgt hst₁ hst₂ hk hk₃ hp
  have hq := swap_ok hst₁ hst₂ hk hk₃ hp
  exact (seqOK_append P).mpr ⟨hq, ht ▸ ((seqOK_append P).mp h').2⟩

include hst₁ hst₂ hk in
theorem swapE_tgt (h : seqOK P a b w ((k₁, i₁) :: (k₂, i₂) :: rest)) :
    seqApply P w ((k₂ + s₁.cospans.length - t₁.cospans.length, i₂) :: (k₁, i₁) :: rest) =
      seqApply P w ((k₁, i₁) :: (k₂, i₂) :: rest) := by
  have h' : seqOK P a b w ([(k₁, i₁), (k₂, i₂)] ++ rest) := h
  have hk₃ : k₂ + s₁.cospans.length - t₁.cospans.length + t₁.cospans.length =
      k₂ + s₁.cospans.length := by omega
  have ht := swap_tgt hst₁ hst₂ hk hk₃ ((seqOK_append P).mp h').1
  change seqApply P w ([_, _] ++ rest) = seqApply P w ([_, _] ++ rest)
  rw [seqApply_append, seqApply_append, ht]

/-- The cut of the word around two consecutive disjoint events. -/
noncomputable def swapFive (h : seqOK P a b w ((k₁, i₁) :: (k₂, i₂) :: rest)) :
    {f : Five P a b w s₁ t₁ s₂ t₂ //
      k₁ = f.U.length ∧ k₂ = f.U.length + t₁.cospans.length + f.M.length} :=
  have h' : seqOK P a b w ([(k₁, i₁), (k₂, i₂)] ++ rest) := h
  let e := five_of_swap hst₁ hst₂ hk ((seqOK_append P).mp h').1
  ⟨Classical.choose e, Classical.choose_spec e⟩

theorem swap_l₁ (f : {f : Five P a b w s₁ t₁ s₂ t₂ //
      k₁ = f.U.length ∧ k₂ = f.U.length + t₁.cospans.length + f.M.length}) :
    (k₁, i₁) :: (k₂, i₂) :: rest = [] ++ ([(f.1.U.length, i₁),
      (f.1.U.length + t₁.cospans.length + f.1.M.length, i₂)] ++ rest) := by
  rcases f with ⟨f, h1, h2⟩; subst h1 h2; rfl

theorem swap_l₂ (f : {f : Five P a b w s₁ t₁ s₂ t₂ //
      k₁ = f.U.length ∧ k₂ = f.U.length + t₁.cospans.length + f.M.length}) :
    (k₂ + s₁.cospans.length - t₁.cospans.length, i₂) :: (k₁, i₁) :: rest = [] ++
      ([(f.1.U.length + s₁.cospans.length + f.1.M.length, i₂), (f.1.U.length, i₁)] ++ rest) := by
  rcases f with ⟨f, h1, h2⟩
  subst h1 h2
  have e : f.U.length + t₁.cospans.length + f.M.length + s₁.cospans.length -
      t₁.cospans.length = f.U.length + s₁.cospans.length + f.M.length := by omega
  simp only [e, List.nil_append, List.cons_append]

/-- **Two consecutive disjoint events swapped**, the second lying right of the first's target
block: the interchanger in context. -/
noncomputable def GSteps.swap :
    G.GSteps a b w ((k₁, i₁) :: (k₂, i₂) :: rest)
      ((k₂ + s₁.cospans.length - t₁.cospans.length, i₂) :: (k₁, i₁) :: rest) :=
  ⟨swapE_ok hst₁ hst₂ hk rest, swapE_tgt hst₁ hst₂ hk rest, fun h _F hF =>
    have f := swapFive hst₁ hst₂ hk rest h
    have e₁ := swap_l₁ rest f
    have e₂ := swap_l₂ rest f
    eqToIso (G.evalSeqTo_congr e₁ _ (e₁ ▸ h) _ (e₁ ▸ hF)) ≪≫
      G.ichgIn hst₁ hst₂ f.1 (w := w) (E₁ := []) (e₁ ▸ h) (e₂ ▸ swapE_ok hst₁ hst₂ hk rest h)
        (e₁ ▸ hF) (e₂ ▸ (swapE_tgt hst₁ hst₂ hk rest h).trans hF) ≪≫
      eqToIso (G.evalSeqTo_congr e₂.symm _ _ _ _)⟩

end Swap

/-! ## The sort as a reordering -/

variable {a b : Nat}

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

end Gens2G

end Diagram.Internal.Eval
