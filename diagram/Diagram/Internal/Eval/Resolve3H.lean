module

public import Diagram.Internal.Eval.ReadMerge

/-!
# Diagram.Internal.Eval.Resolve3H — 3-diagrams as cospan steps (PLAN §7.1 K1)

Every cospan of a typed homotopy.io 3-diagram is a cospan step (`Eval.MergeSeg`): each leg is a
list of merge cones (`Eval.CtrG`), paired by singular height into segments. A 3-generator applied
in context is the step of one cone in each leg, each with one 3-cell. A contraction of two
heights is the step of one forward cone, kept by the backward leg. An interchanger is a
contraction followed by an expansion, in one cospan or in two.

The regular slices are lists of heights, not event lists. They are evaluated through their
canonical event order (`flat`).

* `MStep.Read`: each cone of the step is the reading of its own code (`Eval.ReadMerge`).
  `Step3OK`: the step is typed and read. `decodeStep` reads a cospan; it inverts `MStep.code`
  on read steps (`decodeStep_code`), with no hypothesis on the presentation.
* `resolve3H`, `resolve3H_sound`, `resolve3H_complete`: the steps of a 3-diagram.
* `Gens3.evalSteps`: the value of a list of steps, the composite of their values
  (`Gens3.mstepVal`).
* `Resolution3H`, `Cell.resolve3H?`, `Resolution3H.ext`, `evalCell3H`, `evalCell3H_unique`:
  resolution and evaluation of checked 3-cells. A checked 3-cell has at most one resolution, so
  its value depends only on its code.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

/-! ## Steps -/

section Steps

variable (P : CheckedPres)

/-- **Each cone of a step is the reading of its own code.** -/
def MStep.Read (s : MStep) : Prop :=
  s.fwd.mapM (fun m => (m.cone P).bind (readMergeG P false)) = some s.fwd ∧
    s.bwd.mapM (fun m => (m.cone P).bind (readMergeG P true)) = some s.bwd

instance (s : MStep) : Decidable (s.Read P) := by unfold MStep.Read; infer_instance

/-- Is the step typed on the heights `hs`, and read off its code? -/
def Step3OK (a b : Nat) (w : Word) (hs : List (List Event)) (s : MStep) : Prop :=
  s.OK P a b w hs ∧ s.Read P

instance (a b : Nat) (w : Word) (hs : List (List Event)) (s : MStep) :
    Decidable (Step3OK P a b w hs s) := by unfold Step3OK; infer_instance

/-- Is the list of steps typed from the heights `hs`? -/
def Steps3OK (a b : Nat) (w : Word) : List (List Event) → List MStep → Prop
  | _, [] => True
  | hs, s :: L => Step3OK P a b w hs s ∧ Steps3OK a b w (s.next P hs) L

instance (a b : Nat) (w : Word) : (hs : List (List Event)) → (L : List MStep) →
    Decidable (Steps3OK P a b w hs L)
  | _, [] => isTrue trivial
  | hs, s :: L =>
    have := (inferInstance : Decidable (Step3OK P a b w hs s))
    have := (instDecidableSteps3OK a b w (s.next P hs) L)
    inferInstanceAs (Decidable (_ ∧ _))

/-- The regular slice after a list of steps. -/
def steps3Apply : List (List Event) → List MStep → List (List Event)
  | hs, [] => hs
  | hs, s :: L => steps3Apply (s.next P hs) L

/-- The cospans of a list of steps. -/
def steps3Code (L : List MStep) : Option (List (Cospan (Rew 2))) := L.mapM (MStep.code P)

end Steps

/-! ## Typing -/

section Typing

variable {P : CheckedPres} {a b : Nat} {w : Word}

theorem Steps3OK.apply_ok : {hs : List (List Event)} → {L : List MStep} →
    seqOK P a b w (flat hs) → Steps3OK P a b w hs L → seqOK P a b w (flat (steps3Apply P hs L))
  | _, [], h, _ => h
  | hs, s :: L, _, h => Steps3OK.apply_ok (hs := s.next P hs) (L := L) h.1.1.next_ok h.2

theorem Steps3OK.apply_tgt : {hs : List (List Event)} → {L : List MStep} →
    Steps3OK P a b w hs L →
    seqApply P w (flat (steps3Apply P hs L)) = seqApply P w (flat hs)
  | _, [], _ => rfl
  | hs, s :: L, h => (Steps3OK.apply_tgt (hs := s.next P hs) (L := L) h.2).trans h.1.1.next_tgt

end Typing

/-! ## Values -/

namespace Gens3

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens3 P B) {a b : Nat} {w F : Word}

/-- The value of a typed list of steps: the vertical composite of their values. -/
noncomputable def evalSteps : (hs : List (List Event)) → (hE : seqOK P a b w (flat hs)) →
    (hF : seqApply P w (flat hs) = F) → (L : List MStep) → (h : Steps3OK P a b w hs L) →
    (G.evalSeqTo a b w F (flat hs) hE hF ⟶
      G.evalSeqTo a b w F (flat (steps3Apply P hs L)) (h.apply_ok hE) (h.apply_tgt.trans hF))
  | _, _, _, [], _ => 𝟙 _
  | hs, _, hF, s :: L, h =>
    G.mstepVal s h.1.1 hF ≫
      evalSteps (s.next P hs) h.1.1.next_ok (h.1.1.next_tgt.trans hF) L h.2

end Gens3

/-! ## Reading steps -/

section Read

variable (P : CheckedPres)

/-- Decode one cospan: read each cone of each leg, if the code of the step is exactly the
cospan. -/
def decodeStep (c : Cospan (Rew 2)) : Option MStep :=
  match (show List (Cone (Rew 1)) from c.fwd).mapM (readMergeG P false),
    (show List (Cone (Rew 1)) from c.bwd).mapM (readMergeG P true) with
  | some F, some B => if (MStep.mk F B).code P = some c then some ⟨F, B⟩ else none
  | _, _ => none

variable {P}

theorem decodeStep_sound {c : Cospan (Rew 2)} {s : MStep} (h : decodeStep P c = some s) :
    s.code P = some c := by
  unfold decodeStep at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact absurd h (by simp)

theorem mapM_bind {α β γ : Type} (f : α → Option β) (g : β → Option γ) : (l : List α) →
    l.mapM (fun x => (f x).bind g) = (l.mapM f).bind (·.mapM g)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, mapM_bind f g l]
    rcases f x with _ | y <;> rcases l.mapM f with _ | r <;> simp [List.mapM_cons]

theorem MStep.code_eq {P : CheckedPres} {s : MStep} {c : Cospan (Rew 2)} (h : s.code P = some c) :
    s.fwd.mapM (·.cone P) = some (show List (Cone (Rew 1)) from c.fwd) ∧
      s.bwd.mapM (·.cone P) = some (show List (Cone (Rew 1)) from c.bwd) := by
  unfold MStep.code at h
  split at h
  · rename_i F B hF hB
    obtain rfl := Option.some.inj h
    exact ⟨hF, hB⟩
  · exact absurd h (by simp)

/-- **A read step is read off its code.** -/
theorem decodeStep_code {s : MStep} (h : s.Read P) {c : Cospan (Rew 2)}
    (hc : s.code P = some c) : decodeStep P c = some s := by
  obtain ⟨hF, hB⟩ := MStep.code_eq hc
  have rF := h.1
  have rB := h.2
  rw [mapM_bind, hF] at rF
  rw [mapM_bind, hB] at rB
  have rF' : (show List (Cone (Rew 1)) from c.fwd).mapM (readMergeG P false) = some s.fwd := rF
  have rB' : (show List (Cone (Rew 1)) from c.bwd).mapM (readMergeG P true) = some s.bwd := rB
  unfold decodeStep
  rw [rF', rB']
  simp [hc]

end Read

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Resolve the cospans of a 3-diagram, from the heights `hs` on the word `w`, into typed steps,
one per cospan. -/
def resolve3H (a b : Nat) (w : Word) : List (List Event) → List (Cospan (Rew 2)) →
    Option (List MStep)
  | hs, [] => if seqOK P a b w (flat hs) then some [] else none
  | hs, c :: cs =>
    match decodeStep P c with
    | some s => if Step3OK P a b w hs s then (resolve3H a b w (s.next P hs) cs).map (s :: ·) else none
    | none => none

theorem steps3Code_cons {s : MStep} {L : List MStep} {cs : List (Cospan (Rew 2))}
    (h : steps3Code P (s :: L) = some cs) :
    ∃ c r, s.code P = some c ∧ steps3Code P L = some r ∧ cs = c :: r := by
  simp only [steps3Code, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases he : s.code P with _ | c <;> rw [he] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hr : List.mapM (MStep.code P) L with _ | r <;> rw [hr] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, hr, h.symm⟩

/-- Resolution is sound: the steps are typed and form the code. -/
theorem resolve3H_sound {a b : Nat} {w : Word} : {hs : List (List Event)} →
    {cs : List (Cospan (Rew 2))} → {L : List MStep} → resolve3H P a b w hs cs = some L →
    seqOK P a b w (flat hs) ∧ Steps3OK P a b w hs L ∧ steps3Code P L = some cs
  | hs, [], L, h => by
    simp only [resolve3H] at h
    split_ifs at h with hE
    obtain rfl := Option.some.inj h
    exact ⟨hE, trivial, rfl⟩
  | hs, c :: cs, L, h => by
    simp only [resolve3H] at h
    split at h
    · rename_i s hs'
      split_ifs at h with hok
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h2, h3⟩ := resolve3H_sound hL'
      refine ⟨hok.1.ok, ⟨hok, h2⟩, ?_⟩
      simp only [steps3Code, List.mapM_cons, decodeStep_sound hs']
      simp only [steps3Code] at h3
      simp [h3]
    · exact absurd h (by simp)

variable {P}

/-- Resolution is complete. -/
theorem resolve3H_complete {a b : Nat} {w : Word} :
    {hs : List (List Event)} → {L : List MStep} → {cs : List (Cospan (Rew 2))} →
    seqOK P a b w (flat hs) → Steps3OK P a b w hs L → steps3Code P L = some cs →
    resolve3H P a b w hs cs = some L
  | hs, [], cs, hE, _, hc => by
    simp only [steps3Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolve3H, hE, ↓reduceIte]
  | hs, s :: L, cs, _, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := steps3Code_cons P hc
    simp only [resolve3H, decodeStep_code h.1.2 he, h.1, ↓reduceIte]
    rw [resolve3H_complete h.1.1.next_ok h.2 hr]
    rfl

/-- Typed step lists from the same heights with the same code are equal. -/
theorem steps3Code_inj {a b : Nat} {w : Word} :
    {hs : List (List Event)} → {L L' : List MStep} → {cs : List (Cospan (Rew 2))} →
    seqOK P a b w (flat hs) → Steps3OK P a b w hs L → Steps3OK P a b w hs L' →
    steps3Code P L = some cs → steps3Code P L' = some cs → L = L' := by
  intro hs L L' cs hE h h' hc hc'
  have := (resolve3H_complete hE h hc).symm.trans (resolve3H_complete hE h' hc')
  exact Option.some.inj this

end Resolve

/-! ## Evaluation of checked 3-cells -/

section Cell3

variable {P : CheckedPres}

/-- A resolution of a checked 3-cell `s ⇛ t` into steps: the heights of `s`, and typed steps
forming the cell's code, ending at heights that form `t`. -/
structure Resolution3H {s t : Diag 2} (c : Cell P 3 s t) where
  /-- The end point of the source word. -/
  b : Nat
  /-- The heights of the source 2-diagram. -/
  hs : List (List Event)
  okE : seqOK P s.src.src.gen.id b s.src.cospans (flat hs)
  codeE : heightsCode P hs = some s.cospans
  /-- The steps, one per cospan. -/
  L : List MStep
  ok : Steps3OK P s.src.src.gen.id b s.src.cospans hs L
  code : steps3Code P L = some c.code.cospans
  tgt : heightsCode P (steps3Apply P hs L) = some t.cospans

/-- Find a resolution of a checked 3-cell into steps. -/
def Cell.resolve3H? {s t : Diag 2} (c : Cell P 3 s t) : Option (Resolution3H c) :=
  match wEnd P s.src.src.gen.id s.src.cospans with
  | some b =>
    match hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans with
    | some hs =>
      match hr : resolve3H P s.src.src.gen.id b s.src.cospans hs c.code.cospans with
      | some L =>
        if ht : heightsCode P (steps3Apply P hs L) = some t.cospans then
          some ⟨b, hs, (resolveH_sound P hE).1, (resolveH_sound P hE).2, L,
            (resolve3H_sound P hr).2.1, (resolve3H_sound P hr).2.2, ht⟩
        else none
      | none => none
    | none => none
  | none => none

/-- On a tagged presentation, a checked 3-cell has at most one resolution into steps. -/
theorem Resolution3H.ext_tagged (hT : Tagged P) {s t : Diag 2}
    {c : Cell P 3 s t} (r r' : Resolution3H c) : r = r' := by
  rcases r with ⟨b, hs, okE, codeE, L, ok, code, tgt⟩
  rcases r' with ⟨b', hs', okE', codeE', L', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P okE).symm.trans (seqOK.src_end P okE'))
  subst hb
  obtain rfl := heightsCode_inj hT codeE codeE'
  obtain rfl := steps3Code_inj okE ok ok' code code'
  rfl

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B)

/-- The value of a checked 3-cell resolved into steps: a 3-cell between the values of the
canonical event lists of its source and target. -/
noncomputable def evalCell3H {s t : Diag 2} {c : Cell P 3 s t} (r : Resolution3H c) :
    G.evalSeqTo _ _ _ _ (flat r.hs) r.okE rfl ⟶
      G.evalSeqTo _ _ _ _ (flat (steps3Apply P r.hs r.L)) (r.ok.apply_ok r.okE)
        r.ok.apply_tgt :=
  G.evalSteps r.hs r.okE rfl r.L r.ok

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell3H_unique (hT : Tagged P) {s t : Diag 2} {c : Cell P 3 s t}
    (r r' : Resolution3H c) : HEq (evalCell3H G r) (evalCell3H G r') := by
  rw [Resolution3H.ext_tagged hT r r']

end Cell3

end Diagram.Internal.Eval
