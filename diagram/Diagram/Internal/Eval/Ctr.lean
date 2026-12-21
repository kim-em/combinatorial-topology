module

public import Diagram.Internal.Eval.Ichg

/-!
# Diagram.Internal.Eval.Ctr — contractions of two events into one height (PLAN §7.1 K1)

In homotopy.io an interchanger is not a generator. A *contraction* takes two consecutive heights
of a 2-diagram, each with one event, to one height with both events side by side. An
*expansion* is the reverse. An interchanger is a contraction followed by an expansion.

A height with several events is evaluated in its canonical order, right to left (`flat`). A
contraction gets the value that reorders its two events into that order:

* `Ctr`: a contraction at height position `j` of the events `x` (left) and `y` (right), offsets
  in the source word of the merged height. If `lf`, the left event comes first, and the right
  one sits at its offset after the left one (`Ctr.y'`). Otherwise the right event comes first.
* `Ctr.OK`, `Ctr.apply`: the heights `[x]`, `[y']` (or `[y]`, `[x]`) at position `j` merge into
  the height `[x, y]`. `Ctr.OK.apply_ok`, `Ctr.OK.apply_tgt`: the merged heights are typed and
  end at the same word.
* `Ctr.body`, `Ctr.code`: the code of a contraction, a single cone of a 3-diagram over the two
  heights, with the witnesses that insert each event into the other's singular slice. This is
  the form homotopy.io's contraction produces (`Tests/Internal/EvalCtr.lean` compares it with
  K4's `contractBase`).
* `Gens2G.ctrIso`: the value of a contraction, an invertible 3-cell. If the left event comes
  first it is the interchanger (`Gens2G.ichgIn`); otherwise the event list does not change and
  the value is an identity.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

theorem flat_append (hs hs' : List (List Event)) : flat (hs ++ hs') = flat hs ++ flat hs' := by
  simp [flat]

/-- A contraction of the one-event heights at positions `j` and `j + 1` into one height. -/
structure Ctr where
  /-- The position of the first of the two heights. -/
  j : Nat
  /-- The left event, at its offset in the source word of the merged height. -/
  x : Event
  /-- The right event, at its offset in the source word of the merged height. -/
  y : Event
  /-- Whether the left event comes first. -/
  lf : Bool
  deriving DecidableEq, Repr

namespace Ctr

variable (P : CheckedPres) (c : Ctr)

/-- The right event, after the left one. -/
def y' : Event := (c.y.1 + tgtLen P c.x.2 - srcLen P c.x.2, c.y.2)

/-- The two heights before the contraction. -/
def src : List (List Event) := if c.lf then [[c.x], [c.y' P]] else [[c.y], [c.x]]

/-- The merged height. -/
def tgt : List Event := [c.x, c.y]

/-- The heights after the contraction. -/
def apply (hs : List (List Event)) : List (List Event) :=
  hs.take c.j ++ c.tgt :: hs.drop (c.j + 2)

/-- Is the contraction typed on the heights `hs` on `w`? The heights are typed, the two at `j`
are the source of the contraction, and the source blocks of `x` and `y` are disjoint. -/
def OK (a b : Nat) (w : Word) (hs : List (List Event)) : Prop :=
  seqOK P a b w (flat hs) ∧ (hs.drop c.j).take 2 = c.src P ∧ c.x.1 + srcLen P c.x.2 ≤ c.y.1

instance (a b : Nat) (w : Word) (hs : List (List Event)) : Decidable (c.OK P a b w hs) := by
  unfold OK; infer_instance

/-! ## Codes -/

/-- The forward cone of an event at offset `k`. -/
def fwdAt (e : Event) (k : Nat) : List (Cone Rew0) :=
  match atom2 P e.2 with
  | some a => (show List (Cone Rew0) from Rew.shift 1 [k] a.fwd)
  | none => []

/-- The backward cone of an event at offset `k`. -/
def bwdAt (e : Event) (k : Nat) : List (Cone Rew0) :=
  match atom2 P e.2 with
  | some a => (show List (Cone Rew0) from Rew.shift 1 [k] a.bwd)
  | none => []

/-- The singular witnesses: each source height's singular slice maps to the merged one by
inserting the other event. -/
def sing : List (Rew 1) :=
  if c.lf then
    [Rew.mk (fwdAt P c.y (c.y.1 + 1 - srcLen P c.x.2)), Rew.mk (bwdAt P c.x c.x.1)]
  else
    [Rew.mk (fwdAt P c.x c.x.1), Rew.mk (bwdAt P c.y (c.y.1 + 1 - srcLen P c.x.2))]

/-- The regular witness between the two source heights: one event done, the other not. -/
def mid : Rew 1 :=
  if c.lf then Rew.mk (bwdAt P c.x c.x.1 ++ fwdAt P c.y (c.y' P).1)
  else Rew.mk (fwdAt P c.x c.x.1 ++ bwdAt P c.y c.y.1)

/-- The cone body of a contraction. -/
def body : Option (ConeBody (Rew 1)) :=
  match heightsCode P (c.src P), heightCode P c.tgt with
  | some s, some t => some { source := s, target := t, sing := c.sing P, reg := [t.fwd, c.mid P, t.bwd] }
  | _, _ => none

/-- The code of a contraction: its cone at position `j`. -/
def code : Option (Rew 2) := (c.body P).map fun b => Rew.mk [⟨c.j, b⟩]

/-! ## Typing -/

/-- Two consecutive disjoint events, between event lists, can be swapped. -/
theorem _root_.Diagram.Internal.Eval.swap_in {P : CheckedPres} {a b : Nat} {w : Word}
    {E₁ E₂ : List Event} {k₁ i₁ k₂ i₂ k₃ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : k₁ + t₁.cospans.length ≤ k₂) (hk₃ : k₃ + t₁.cospans.length = k₂ + s₁.cospans.length)
    (h : seqOK P a b w (E₁ ++ ([(k₁, i₁), (k₂, i₂)] ++ E₂))) :
    seqOK P a b w (E₁ ++ ([(k₃, i₂), (k₁, i₁)] ++ E₂)) ∧
      seqApply P w (E₁ ++ ([(k₃, i₂), (k₁, i₁)] ++ E₂)) =
        seqApply P w (E₁ ++ ([(k₁, i₁), (k₂, i₂)] ++ E₂)) := by
  obtain ⟨hA, hB⟩ := (seqOK_append P).mp h
  obtain ⟨hp, hC⟩ := (seqOK_append P).mp hB
  have ht := swap_tgt hst₁ hst₂ hk hk₃ hp
  refine ⟨(seqOK_append P).mpr ⟨hA, (seqOK_append P).mpr ⟨swap_ok hst₁ hst₂ hk hk₃ hp, ?_⟩⟩, ?_⟩
  · rw [← ht]; exact hC
  · simp only [seqApply_append]; rw [ht]

variable {P c} {a b : Nat} {w : Word} {hs : List (List Event)}

theorem src_length : (c.src P).length = 2 := by unfold src; split <;> rfl

theorem flat_src_lf (hlf : c.lf = true) : flat (c.src P) = [c.x, c.y' P] := by
  simp [src, hlf]

theorem flat_src_rf (hlf : ¬c.lf = true) : flat (c.src P) = [c.y, c.x] := by
  simp [src, hlf]

theorem flat_apply (hs : List (List Event)) :
    flat (c.apply hs) = flat (hs.take c.j) ++ ([c.y, c.x] ++ flat (hs.drop (c.j + 2))) := by
  simp [apply, tgt, flat_append]

variable (h : c.OK P a b w hs)
include h

theorem OK.split : hs = hs.take c.j ++ (c.src P ++ hs.drop (c.j + 2)) := by
  conv_lhs => rw [← List.take_append_drop c.j hs, ← List.take_append_drop 2 (hs.drop c.j)]
  rw [h.2.1, List.drop_drop, Nat.add_comm]

theorem OK.flat_eq : flat hs = flat (hs.take c.j) ++ (flat (c.src P) ++ flat (hs.drop (c.j + 2))) := by
  conv_lhs => rw [h.split]
  simp [flat_append]

/-- The data of a contraction whose left event comes first: the declared boundaries, and the
pair of events typed on the word between. -/
theorem OK.pair (hlf : c.lf = true) :
    seqOK P a b (seqApply P w (flat (hs.take c.j))) [c.x, c.y' P] := by
  have h1 := h.1
  rw [h.flat_eq, flat_src_lf hlf] at h1
  exact ((seqOK_append P).mp ((seqOK_append P).mp h1).2).1

theorem OK.bd₁ : ∃ s t, bd2 P .cell c.x.2 = some (s, t) := by
  have h1 := h.1
  rw [h.flat_eq] at h1
  have h2 := ((seqOK_append P).mp ((seqOK_append P).mp h1).2).1
  unfold src at h2
  split at h2
  · obtain ⟨s, t, -, -, hst, -⟩ := h2.1; exact ⟨s, t, hst⟩
  · obtain ⟨s, t, -, -, hst, -⟩ := h2.2.1; exact ⟨s, t, hst⟩

theorem OK.y'_eq {s₁ t₁ : Diag 1} (hst₁ : bd2 P .cell c.x.2 = some (s₁, t₁)) :
    (c.y' P).1 + s₁.cospans.length = c.y.1 + t₁.cospans.length ∧
      c.x.1 + t₁.cospans.length ≤ (c.y' P).1 := by
  have h3 := h.2.2
  simp only [y', srcLen_eq hst₁, tgtLen_eq hst₁] at h3 ⊢
  omega

/-- The merged heights are typed. -/
theorem OK.apply_ok : seqOK P a b w (flat (c.apply hs)) := by
  rw [flat_apply]
  by_cases hlf : c.lf = true
  · obtain ⟨s₁, t₁, hst₁⟩ := h.bd₁
    obtain ⟨-, ⟨s₂, t₂, -, -, hst₂, -⟩, -⟩ := h.pair hlf
    obtain ⟨e₁, e₂⟩ := h.y'_eq hst₁
    have h1 := h.1
    rw [h.flat_eq, flat_src_lf hlf] at h1
    exact (swap_in hst₁ hst₂ e₂ e₁.symm h1).1
  · have h1 := h.1
    rw [h.flat_eq, flat_src_rf hlf] at h1
    exact h1

/-- The merged heights end at the same word. -/
theorem OK.apply_tgt : seqApply P w (flat (c.apply hs)) = seqApply P w (flat hs) := by
  rw [flat_apply, h.flat_eq]
  by_cases hlf : c.lf = true
  · obtain ⟨s₁, t₁, hst₁⟩ := h.bd₁
    obtain ⟨-, ⟨s₂, t₂, -, -, hst₂, -⟩, -⟩ := h.pair hlf
    obtain ⟨e₁, e₂⟩ := h.y'_eq hst₁
    have h1 := h.1
    rw [h.flat_eq, flat_src_lf hlf] at h1
    rw [flat_src_lf hlf]
    exact (swap_in hst₁ hst₂ e₂ e₁.symm h1).2
  · rw [flat_src_rf hlf]

/-- A contraction whose left event comes first cuts the word between into five parts. -/
theorem OK.five (hlf : c.lf = true) {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell c.x.2 = some (s₁, t₁)) (hst₂ : bd2 P .cell c.y.2 = some (s₂, t₂)) :
    Nonempty {f : Five P a b (seqApply P w (flat (hs.take c.j))) s₁ t₁ s₂ t₂ //
      c.x.1 = f.U.length ∧ (c.y' P).1 = f.U.length + t₁.cospans.length + f.M.length ∧
        c.y.1 = f.U.length + s₁.cospans.length + f.M.length} := by
  obtain ⟨e₁, e₂⟩ := h.y'_eq hst₁
  have hp := h.pair hlf
  rw [show c.y' P = ((c.y' P).1, c.y.2) from rfl, show c.x = (c.x.1, c.x.2) from rfl] at hp
  obtain ⟨f, hk₁, hk₂⟩ := five_of_swap hst₁ hst₂ e₂ hp
  exact ⟨⟨f, hk₁, hk₂, by omega⟩⟩

end Ctr

/-! ## Values -/

namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens2G P B) {a b : Nat} {w F : Word} {hs : List (List Event)} {c : Ctr}

theorem ctr_flat₁ {s₁ t₁ s₂ t₂ : Diag 1} (h : c.OK P a b w hs) (hlf : c.lf = true)
    (f : Five P a b (seqApply P w (flat (hs.take c.j))) s₁ t₁ s₂ t₂)
    (hf : c.x.1 = f.U.length ∧ (c.y' P).1 = f.U.length + t₁.cospans.length + f.M.length ∧
        c.y.1 = f.U.length + s₁.cospans.length + f.M.length) :
    flat hs = flat (hs.take c.j) ++ ([(f.U.length, c.x.2),
      (f.U.length + t₁.cospans.length + f.M.length, c.y.2)] ++ flat (hs.drop (c.j + 2))) := by
  have hx : c.x = (f.U.length, c.x.2) := Prod.ext hf.1 rfl
  have hy : c.y' P = (f.U.length + t₁.cospans.length + f.M.length, c.y.2) := Prod.ext hf.2.1 rfl
  rw [h.flat_eq, Ctr.flat_src_lf hlf, ← hx, ← hy]

theorem ctr_flat₂ {s₁ t₁ s₂ t₂ : Diag 1}
    (f : Five P a b (seqApply P w (flat (hs.take c.j))) s₁ t₁ s₂ t₂)
    (hf : c.x.1 = f.U.length ∧ (c.y' P).1 = f.U.length + t₁.cospans.length + f.M.length ∧
        c.y.1 = f.U.length + s₁.cospans.length + f.M.length) :
    flat (c.apply hs) = flat (hs.take c.j) ++ ([(f.U.length + s₁.cospans.length + f.M.length,
      c.y.2), (f.U.length, c.x.2)] ++ flat (hs.drop (c.j + 2))) := by
  have hx : c.x = (f.U.length, c.x.2) := Prod.ext hf.1 rfl
  have hy : c.y = (f.U.length + s₁.cospans.length + f.M.length, c.y.2) := Prod.ext hf.2.2 rfl
  rw [Ctr.flat_apply, ← hx, ← hy]

/-- The value of a contraction whose left event comes first, given the cut of the word. -/
def ctrIsoLf (h : c.OK P a b w hs) (hF : seqApply P w (flat hs) = F) (hlf : c.lf = true)
    {s₁ t₁ s₂ t₂ : Diag 1} (hst₁ : bd2 P .cell c.x.2 = some (s₁, t₁))
    (hst₂ : bd2 P .cell c.y.2 = some (s₂, t₂))
    (f : {f : Five P a b (seqApply P w (flat (hs.take c.j))) s₁ t₁ s₂ t₂ //
      c.x.1 = f.U.length ∧ (c.y' P).1 = f.U.length + t₁.cospans.length + f.M.length ∧
        c.y.1 = f.U.length + s₁.cospans.length + f.M.length}) :
    G.evalSeqTo a b w F (flat hs) h.1 hF ≅
      G.evalSeqTo a b w F (flat (c.apply hs)) h.apply_ok (h.apply_tgt.trans hF) :=
  have e₁ := ctr_flat₁ h hlf f.1 f.2
  have e₂ := ctr_flat₂ (hs := hs) f.1 f.2
  eqToIso (G.evalSeqTo_congr e₁ _ (e₁ ▸ h.1) _ (e₁ ▸ hF)) ≪≫
    G.ichgIn hst₁ hst₂ f.1 (e₁ ▸ h.1) (e₂ ▸ h.apply_ok) (e₁ ▸ hF)
      (e₂ ▸ h.apply_tgt.trans hF) ≪≫
    eqToIso (G.evalSeqTo_congr e₂.symm _ _ _ _)

/-- **The value of a contraction**: the invertible 3-cell from the value of the heights before
it to the value of the merged heights. If the left event comes first, it is the interchanger in
context; otherwise the event lists are equal and it is an identity. -/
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

end Gens2G

end Diagram.Internal.Eval
