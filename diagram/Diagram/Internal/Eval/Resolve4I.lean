module

public import Diagram.Internal.Eval.Ichg4Val
public import Diagram.Internal.Eval.Resolve4H

/-!
# Diagram.Internal.Eval.Resolve4I — 4-diagrams with 4-events and interchangers of steps
(PLAN §7.1 K1, `n = 4`)

A cospan of a 4-diagram whose 3-slices are lists of steps is a 4-event (`Eval.Resolve4H`) or an
interchanger of two steps (`Eval.Ichg4`): the two kinds of 4-steps.

* `Step4`: a 4-event or an interchanger. `Step4.OK`, `Step4.apply`, `Step4.code`, and their lists
  `seqS4OK`, `seqS4Apply`, `seqS4Code`.
* `step4Cands`: the readings of a cospan to try, a 4-event read off it and the interchangers at
  the index of its single forward cone.
* `resolve4I`, `resolve4I_sound`, `resolve4I_complete`: the 4-steps of the cospans of a
  4-diagram, ending at a given list of cospans. The reader backtracks over the readings of each
  cospan. It is sound, and complete on presentations tagged in dimension 4: if some typed list of
  4-steps has the cospans as its code and ends at the target, the reader finds one.
* `Gens4H.evalStep4`, `Gens4H.evalSeqS4`: the value of a 4-step (`Gens4H.evalEv4H` for 4-events,
  `Gens3S.evalIchg4` for interchangers), and of a list of them.
* `Resolution4I`, `Cell.resolve4I?`, `Cell.resolve4I?_isSome`, `evalCell4I`: resolution and
  evaluation of checked 4-cells. On a presentation tagged in dimensions 2 and 4, a checked 4-cell
  with a resolution is resolved by `resolve4I?`.

**Support boundary.** A cospan can have more than one typed reading, so a checked 4-cell can have
more than one resolution into 4-steps. That their values agree is a coherence property of the
interchangers and is not proved.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## 4-steps -/

/-- **A 4-step**: a 4-event or an interchanger of two steps. -/
inductive Step4 where
  /-- A 4-event. -/
  | ev (e : Ev4)
  /-- An interchanger of two steps. -/
  | ichg (i : Ichg4)
  deriving DecidableEq, Repr

section Steps

variable (P : CheckedPres)

/-- Is the 4-step typed on the list of steps `L` from `H`? -/
def Step4.OK (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) : Step4 → Prop
  | .ev e => ev4HOK P a b w H L e
  | .ichg i => Ichg4OK P a b w H L i

instance (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) :
    (s : Step4) → Decidable (s.OK P a b w H L)
  | .ev e => inferInstanceAs (Decidable (ev4HOK P a b w H L e))
  | .ichg i => inferInstanceAs (Decidable (Ichg4OK P a b w H L i))

/-- The steps after a 4-step. -/
def Step4.apply (H : List (List Event)) (L : List MStep) : Step4 → List MStep
  | .ev e => ev4HApply P L e
  | .ichg i => i.apply P H L

/-- The cospan of a 4-step. -/
def Step4.code (H : List (List Event)) (L : List MStep) : Step4 → Option (Cospan (Rew 3))
  | .ev e => ev4Code P e
  | .ichg i => i.code P H L

/-- Is the list of 4-steps typed from the list of steps `L`? -/
def seqS4OK (a b : Nat) (w : Word) (H : List (List Event)) : List MStep → List Step4 → Prop
  | _, [] => True
  | L, s :: M => s.OK P a b w H L ∧ seqS4OK a b w H (s.apply P H L) M

/-- The steps after a list of 4-steps. -/
def seqS4Apply (H : List (List Event)) : List MStep → List Step4 → List MStep
  | L, [] => L
  | L, s :: M => seqS4Apply H (s.apply P H L) M

/-- The cospans of a list of 4-steps. -/
def seqS4Code (H : List (List Event)) : List MStep → List Step4 → Option (List (Cospan (Rew 3)))
  | _, [] => some []
  | L, s :: M => do
    let c ← s.code P H L
    let cs ← seqS4Code H (s.apply P H L) M
    pure (c :: cs)

variable {P} {a b : Nat} {w : Word} {H : List (List Event)}

theorem Step4.OK.ok {L : List MStep} : {s : Step4} → s.OK P a b w H L → Steps3OK P a b w H L
  | .ev _, h => ev4HOK.ok h
  | .ichg _, h => Ichg4OK.ok h

theorem Step4.OK.apply_ok {L : List MStep} : {s : Step4} → s.OK P a b w H L →
    Steps3OK P a b w H (s.apply P H L)
  | .ev _, h => ev4HOK.apply_ok h
  | .ichg _, h => Ichg4OK.apply_ok h

theorem Step4.OK.apply_tgt {L : List MStep} : {s : Step4} → s.OK P a b w H L →
    steps3Apply P H (s.apply P H L) = steps3Apply P H L
  | .ev _, h => ev4HOK.apply_tgt h
  | .ichg _, h => Ichg4OK.apply_tgt h

theorem seqS4OK.apply_ok : {L : List MStep} → {M : List Step4} → Steps3OK P a b w H L →
    seqS4OK P a b w H L M → Steps3OK P a b w H (seqS4Apply P H L M)
  | _, [], hL, _ => hL
  | L, s :: M, _, h => seqS4OK.apply_ok (L := s.apply P H L) (M := M) h.1.apply_ok h.2

theorem seqS4OK.apply_tgt : {L : List MStep} → {M : List Step4} → seqS4OK P a b w H L M →
    steps3Apply P H (seqS4Apply P H L M) = steps3Apply P H L
  | _, [], _ => rfl
  | _, _ :: _, h => (seqS4OK.apply_tgt h.2).trans h.1.apply_tgt

theorem seqS4Code_cons {L : List MStep} {s : Step4} {M : List Step4}
    {cs : List (Cospan (Rew 3))} (h : seqS4Code P H L (s :: M) = some cs) :
    ∃ c r, s.code P H L = some c ∧ seqS4Code P H (s.apply P H L) M = some r ∧ cs = c :: r := by
  simp only [seqS4Code, Option.bind_eq_bind, Option.pure_def] at h
  rcases hc : s.code P H L with _ | c <;> rw [hc] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
  rcases hr : seqS4Code P H (s.apply P H L) M with _ | r <;> rw [hr] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, rfl, h.symm⟩

end Steps

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- The readings of a cospan to try: the 4-event read off it, and the interchangers at the index
of its single forward cone. -/
def step4Cands (c : Cospan (Rew 3)) : List Step4 :=
  (match readEv4 c with
    | some e => [Step4.ev e]
    | none => []) ++
  (match (show List (Cone (Rew 2)) from c.fwd) with
    | [cone] => [.ichg ⟨cone.index, true⟩, .ichg ⟨cone.index, false⟩]
    | _ => [])

/-- Resolve the cospans of a 4-diagram, starting from the list of steps `L` from the heights `H`
on the word `w`, into typed 4-steps, one per cospan, ending at a list of steps with the cospans
`cT`. Each cospan is tried in each of its readings (`step4Cands`). -/
def resolve4I (a b : Nat) (w : Word) (H : List (List Event)) (cT : List (Cospan (Rew 2))) :
    List MStep → List (Cospan (Rew 3)) → Option (List Step4)
  | L, [] =>
    if seqOK P a b w (flat H) ∧ Steps3OK P a b w H L ∧ steps3Code P L = some cT then some []
    else none
  | L, c :: cs =>
    (step4Cands c).findSome? fun s =>
      if s.OK P a b w H L ∧ s.code P H L = some c then
        (resolve4I a b w H cT (s.apply P H L) cs).map (s :: ·)
      else none

/-- Resolution is sound: the 4-steps are typed, form the code, and end at the target. -/
theorem resolve4I_sound {a b : Nat} {w : Word} {H : List (List Event)}
    {cT : List (Cospan (Rew 2))} : {L : List MStep} → {cs : List (Cospan (Rew 3))} →
    {M : List Step4} → resolve4I P a b w H cT L cs = some M →
    seqOK P a b w (flat H) ∧ Steps3OK P a b w H L ∧ seqS4OK P a b w H L M ∧
      seqS4Code P H L M = some cs ∧ steps3Code P (seqS4Apply P H L M) = some cT
  | L, [], M, h => by
    simp only [resolve4I] at h
    split_ifs at h with hE
    obtain rfl := Option.some.inj h
    exact ⟨hE.1, hE.2.1, trivial, rfl, hE.2.2⟩
  | L, c :: cs, M, h => by
    simp only [resolve4I] at h
    obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hs with hok
    obtain ⟨M', hM', rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hE, -, h2, h3, h4⟩ := resolve4I_sound hM'
    refine ⟨hE, hok.1.ok, ⟨hok.1, h2⟩, ?_, h4⟩
    simp only [seqS4Code, hok.2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- A typed 4-step is among the readings of its cospan (tagged case). -/
theorem mem_step4Cands (hT : Tagged4 P) {H : List (List Event)} {L : List MStep} {s : Step4}
    {c : Cospan (Rew 3)} (h : s.code P H L = some c) : s ∈ step4Cands c := by
  unfold step4Cands
  cases s with
  | ev e =>
    have he : readEv4 c = some e := readEv4_ev4Code hT h
    simp [he]
  | ichg i =>
    obtain ⟨bF, hb⟩ := Ichg4.code_fwd h
    refine List.mem_append_right _ ?_
    split
    · rename_i cone hc
      rw [hb] at hc
      obtain rfl := (List.cons.inj hc).1
      rcases i with ⟨p, _ | _⟩ <;> simp
    · rename_i hc
      exact absurd hb (hc _)

/-- Resolution is complete on a tagged presentation: if a typed list of 4-steps has the cospans as
its code and ends at the target, a resolution is found. -/
theorem resolve4I_complete (hT : Tagged4 P) {a b : Nat} {w : Word} {H : List (List Event)}
    {cT : List (Cospan (Rew 2))} (hE : seqOK P a b w (flat H)) : {L : List MStep} →
    {M : List Step4} → {cs : List (Cospan (Rew 3))} → Steps3OK P a b w H L →
    seqS4OK P a b w H L M → seqS4Code P H L M = some cs →
    steps3Code P (seqS4Apply P H L M) = some cT → ∃ M', resolve4I P a b w H cT L cs = some M'
  | L, [], cs, hL, _, hc, ht => by
    simp only [seqS4Code, Option.some.injEq] at hc
    simp only [seqS4Apply] at ht
    subst hc
    exact ⟨[], by simp [resolve4I, hE, hL, ht]⟩
  | L, s :: M, cs, _, h, hc, ht => by
    obtain ⟨c, r, hsc, hr, rfl⟩ := seqS4Code_cons hc
    obtain ⟨M', hM'⟩ := resolve4I_complete hT hE h.1.apply_ok h.2 hr ht
    simp only [resolve4I]
    have hsome : ((step4Cands c).findSome? fun s =>
        if s.OK P a b w H L ∧ s.code P H L = some c then
          (resolve4I P a b w H cT (s.apply P H L) r).map (s :: ·)
        else none).isSome := by
      rw [List.findSome?_isSome_iff]
      refine ⟨s, mem_step4Cands P hT hsc, ?_⟩
      simp [h.1, hsc, hM']
    exact Option.isSome_iff_exists.mp hsome

end Resolve

/-! ## Values -/

namespace Gens4H

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H P B) {a b : Nat} {w F : Word}
  {H : List (List Event)}

/-- **The value of a typed 4-step**: its 4-event's generator in context, or the interchanger of
its two steps. -/
noncomputable def evalStep4 (hE : seqOK P a b w (flat H)) {L : List MStep} :
    (s : Step4) → (h : s.OK P a b w H L) → (hF : seqApply P w (flat H) = F) →
    (G.evalSteps H hE hF L h.ok ⟶ G.evalSteps H hE hF (s.apply P H L) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.apply_tgt) (h.apply_ok.apply_ok hE)
        (h.ok.apply_ok hE) (h.apply_ok.apply_tgt.trans hF) (h.ok.apply_tgt.trans hF)))
  | .ev _, h, hF => G.evalEv4H hE h hF
  | .ichg _, h, hF => G.toGens3S.evalIchg4 hE h hF

/-- The value of a typed list of 4-steps: the vertical composite of their values. -/
noncomputable def evalSeqS4 (hE : seqOK P a b w (flat H)) (hF : seqApply P w (flat H) = F) :
    (L : List MStep) → (hL : Steps3OK P a b w H L) → (M : List Step4) →
    (h : seqS4OK P a b w H L M) →
    (G.evalSteps H hE hF L hL ⟶
      G.evalSteps H hE hF (seqS4Apply P H L M) (seqS4OK.apply_ok hL h) ≫
        eqToHom (G.evalSeqTo_congr (congrArg flat (seqS4OK.apply_tgt h))
          ((seqS4OK.apply_ok hL h).apply_ok hE) (hL.apply_ok hE)
          ((seqS4OK.apply_ok hL h).apply_tgt.trans hF) (hL.apply_tgt.trans hF)))
  | _, _, [], _ => eqToHom (comp_eqToHom_self _ _)
  | L, _, s :: M, h =>
    G.evalStep4 hE s h.1 hF ≫
      (evalSeqS4 hE hF (s.apply P H L) h.1.apply_ok M h.2 ▷ eqToHom _) ≫
      eqToHom (comp_eqToHom_eqToHom _ _ _ _)

end Gens4H

/-! ## Evaluation of checked 4-cells -/

section Cell4

variable {P : CheckedPres}

/-- A resolution of a checked 4-cell `S ⇛ T` whose 3-slices are lists of steps into 4-steps:
the heights of the source 2-diagram of `S`, the steps of `S`, and typed 4-steps forming the code,
ending at the steps of `T`. -/
structure Resolution4I {S T : Diag 3} (c : Cell P 4 S T) where
  /-- The end point of the source word. -/
  b : Nat
  /-- The heights of the source 2-diagram. -/
  hs : List (List Event)
  okE : seqOK P S.src.src.src.gen.id b S.src.src.cospans (flat hs)
  codeE : heightsCode P hs = some S.src.cospans
  /-- The steps of the source 3-diagram. -/
  L : List MStep
  okL : Steps3OK P S.src.src.src.gen.id b S.src.src.cospans hs L
  codeL : steps3Code P L = some S.cospans
  /-- The 4-steps, one per singular height. -/
  M : List Step4
  ok : seqS4OK P S.src.src.src.gen.id b S.src.src.cospans hs L M
  code : seqS4Code P hs L M = some c.code.cospans
  tgt : steps3Code P (seqS4Apply P hs L M) = some T.cospans

/-- Find a resolution of a checked 4-cell into 4-steps. -/
def Cell.resolve4I? {S T : Diag 3} (c : Cell P 4 S T) : Option (Resolution4I c) :=
  match wEnd P S.src.src.src.gen.id S.src.src.cospans with
  | some b =>
    match hE : resolveH P S.src.src.src.gen.id b S.src.src.cospans S.src.cospans with
    | some hs =>
      match hL : resolve3H P S.src.src.src.gen.id b S.src.src.cospans hs S.cospans with
      | some L =>
        match hr : resolve4I P S.src.src.src.gen.id b S.src.src.cospans hs T.cospans L
            c.code.cospans with
        | some M =>
          some ⟨b, hs, (resolveH_sound P hE).1, (resolveH_sound P hE).2, L,
            (resolve3H_sound P hL).2.1, (resolve3H_sound P hL).2.2, M,
            (resolve4I_sound P hr).2.2.1, (resolve4I_sound P hr).2.2.2.1,
            (resolve4I_sound P hr).2.2.2.2⟩
        | none => none
      | none => none
    | none => none
  | none => none

/-- **Resolution is complete** on a tagged presentation: if a checked 4-cell has a resolution
into 4-steps, `resolve4I?` finds one. -/
theorem Cell.resolve4I?_isSome (hT : Tagged P) (hT4 : Tagged4 P) {S T : Diag 3}
    {c : Cell P 4 S T} (r : Resolution4I c) : (Cell.resolve4I? c).isSome := by
  have hb : wEnd P S.src.src.src.gen.id S.src.src.cospans = some r.b := seqOK.src_end P r.okE
  have hE := resolveH_complete hT r.okE r.codeE
  have hL := resolve3H_complete r.okE r.okL r.codeL
  obtain ⟨M', hr⟩ := resolve4I_complete P hT4 r.okE r.okL r.ok r.code r.tgt
  unfold Cell.resolve4I?
  split
  · rename_i b' hb'
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    split
    · rename_i hs' hE'
      rw [hE] at hE'
      obtain rfl := Option.some.inj hE'
      split
      · rename_i L' hL'
        rw [hL] at hL'
        obtain rfl := Option.some.inj hL'
        split
        · rfl
        · rename_i hr'
          rw [hr] at hr'
          exact absurd hr' (by simp)
      · rename_i hL'
        rw [hL] at hL'
        exact absurd hL' (by simp)
    · rename_i hE'
      rw [hE] at hE'
      exact absurd hE' (by simp)
  · rename_i hb'
    rw [hb] at hb'
    exact absurd hb' (by simp)

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H P B)

/-- The value of a checked 4-cell resolved into 4-steps: a 4-cell between the values of the lists
of steps of its source and target. -/
noncomputable def evalCell4I {S T : Diag 3} {c : Cell P 4 S T} (r : Resolution4I c) :
    G.evalSteps r.hs r.okE rfl r.L r.okL ⟶
      G.evalSteps r.hs r.okE rfl (seqS4Apply P r.hs r.L r.M) (seqS4OK.apply_ok r.okL r.ok) ≫
        eqToHom (G.evalSeqTo_congr (congrArg flat (seqS4OK.apply_tgt r.ok))
          ((seqS4OK.apply_ok r.okL r.ok).apply_ok r.okE) (r.okL.apply_ok r.okE)
          ((seqS4OK.apply_ok r.okL r.ok).apply_tgt.trans rfl) (r.okL.apply_tgt.trans rfl)) :=
  G.evalSeqS4 r.okE rfl r.L r.okL r.M r.ok

end Cell4

end Diagram.Internal.Eval
