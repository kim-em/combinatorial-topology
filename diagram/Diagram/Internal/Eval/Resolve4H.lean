module

public import Diagram.Internal.Eval.Model4H
public import Diagram.Internal.Eval.Resolve4

/-!
# Diagram.Internal.Eval.Resolve4H — reading 4-diagrams whose 3-slices are lists of steps
(PLAN §7.1 K1, `n = 4`)

A 4-diagram whose 3-slices are lists of cospan steps is read as a list of 4-events, one per
cospan, as `Eval.Resolve4` reads one whose 3-slices are lists of 3-events. A cospan is decoded as
there (`decodeEv4`: the 4-event read off its single forward cone, if its code is the cospan); only
the typing changes (`ev4HOK`).

* `resolve4H`, `resolve4H_sound`, `resolve4H_complete`: the 4-events of the cospans of a
  4-diagram, starting from a list of steps. They are typed and form the code, and in the tagged
  case every typed list of 4-events is found from its code.
* `Resolution4H`, `Cell.resolve4H?`, `Resolution4H.ext_tagged`, `Cell.resolve4H?_eq`,
  `evalCell4H`, `evalCell4H_unique`: resolution and evaluation of checked 4-cells in a `Gens4H`.
  The source 2-diagram is resolved into heights, the source 3-diagram into steps (`resolve3H`)
  and the cell into 4-events. On a presentation tagged in dimensions 2 and 4 a checked 4-cell has
  at most one resolution, `resolve4H?` finds it, and its value depends only on its code.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe w₄ w₃ w₂ v u

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Resolve the cospans of a 4-diagram, starting from the list of steps `L` from the heights `H`
on the word `w`, into typed 4-events, one per cospan. -/
def resolve4H (a b : Nat) (w : Word) (H : List (List Event)) :
    List MStep → List (Cospan (Rew 3)) → Option (List Ev4)
  | L, [] => if seqOK P a b w (flat H) ∧ Steps3OK P a b w H L then some [] else none
  | L, c :: cs =>
    match decodeEv4 P c with
    | some e =>
      if ev4HOK P a b w H L e then (resolve4H a b w H (ev4HApply P L e) cs).map (e :: ·)
      else none
    | none => none

/-- Resolution is sound: the 4-events are typed and form the code. -/
theorem resolve4H_sound {a b : Nat} {w : Word} {H : List (List Event)} : {L : List MStep} →
    {cs : List (Cospan (Rew 3))} → {M : List Ev4} → resolve4H P a b w H L cs = some M →
    seqOK P a b w (flat H) ∧ Steps3OK P a b w H L ∧ seq4HOK P a b w H L M ∧
      seq4Code P M = some cs
  | L, [], M, h => by
    simp only [resolve4H] at h
    split_ifs at h with hE
    obtain rfl := Option.some.inj h
    exact ⟨hE.1, hE.2, trivial, rfl⟩
  | L, c :: cs, M, h => by
    simp only [resolve4H] at h
    split at h
    · rename_i e he
      split_ifs at h with hok
      obtain ⟨M', hM', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hE, -, h2, h3⟩ := resolve4H_sound hM'
      refine ⟨hE, hok.ok, ⟨hok, h2⟩, ?_⟩
      simp only [seq4Code, List.mapM_cons, decodeEv4_sound P he]
      simp only [seq4Code] at h3
      simp [h3]
    · exact absurd h (by simp)

/-- Resolution is complete on a tagged presentation: a typed list of 4-events is found from its
code. -/
theorem resolve4H_complete (hT : Tagged4 P) {a b : Nat} {w : Word} {H : List (List Event)}
    (hE : seqOK P a b w (flat H)) : {L : List MStep} → {M : List Ev4} →
    {cs : List (Cospan (Rew 3))} → Steps3OK P a b w H L → seq4HOK P a b w H L M →
    seq4Code P M = some cs → resolve4H P a b w H L cs = some M
  | L, [], cs, hL, _, hc => by
    simp only [seq4Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolve4H, hE, hL, and_self, ↓reduceIte]
  | L, e :: M, cs, _, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := seq4Code_cons hc
    have hd : decodeEv4 P c = some e := by
      simp [decodeEv4, readEv4_ev4Code hT he, he]
    simp only [resolve4H, hd, h.1, ↓reduceIte]
    rw [resolve4H_complete hT hE h.1.apply_ok h.2 hr]
    rfl

end Resolve

/-! ## Evaluation of checked 4-cells -/

section Cell4

variable {P : CheckedPres}

/-- A resolution of a checked 4-cell `S ⇛ T` whose 3-slices are lists of steps: the heights of
the source 2-diagram of `S`, the steps of `S`, and typed 4-events forming the code, ending at the
steps of `T`. -/
structure Resolution4H {S T : Diag 3} (c : Cell P 4 S T) where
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
  /-- The 4-events, one per singular height. -/
  M : List Ev4
  ok : seq4HOK P S.src.src.src.gen.id b S.src.src.cospans hs L M
  code : seq4Code P M = some c.code.cospans
  tgt : steps3Code P (seq4HApply P L M) = some T.cospans

/-- Find a resolution of a checked 4-cell whose 3-slices are lists of steps. -/
def Cell.resolve4H? {S T : Diag 3} (c : Cell P 4 S T) : Option (Resolution4H c) :=
  match wEnd P S.src.src.src.gen.id S.src.src.cospans with
  | some b =>
    match hE : resolveH P S.src.src.src.gen.id b S.src.src.cospans S.src.cospans with
    | some hs =>
      match hL : resolve3H P S.src.src.src.gen.id b S.src.src.cospans hs S.cospans with
      | some L =>
        match hr : resolve4H P S.src.src.src.gen.id b S.src.src.cospans hs L c.code.cospans with
        | some M =>
          if ht : steps3Code P (seq4HApply P L M) = some T.cospans then
            some ⟨b, hs, (resolveH_sound P hE).1, (resolveH_sound P hE).2, L,
              (resolve3H_sound P hL).2.1, (resolve3H_sound P hL).2.2, M,
              (resolve4H_sound P hr).2.2.1, (resolve4H_sound P hr).2.2.2, ht⟩
          else none
        | none => none
      | none => none
    | none => none
  | none => none

/-- On a presentation tagged in dimensions 2 and 4, a checked 4-cell has at most one resolution
into steps and 4-events. -/
theorem Resolution4H.ext_tagged (hT : Tagged P) (hT4 : Tagged4 P) {S T : Diag 3}
    {c : Cell P 4 S T} (r r' : Resolution4H c) : r = r' := by
  rcases r with ⟨b, hs, okE, codeE, L, okL, codeL, M, ok, code, tgt⟩
  rcases r' with ⟨b', hs', okE', codeE', L', okL', codeL', M', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P okE).symm.trans (seqOK.src_end P okE'))
  subst hb
  obtain rfl := heightsCode_inj hT codeE codeE'
  obtain rfl := steps3Code_inj okE okL okL' codeL codeL'
  obtain rfl := seq4Code_inj hT4 code code'
  rfl

/-- **Resolution is complete** on a tagged presentation: if a checked 4-cell has a resolution,
`resolve4H?` finds it. -/
theorem Cell.resolve4H?_eq (hT : Tagged P) (hT4 : Tagged4 P) {S T : Diag 3}
    {c : Cell P 4 S T} (r : Resolution4H c) : Cell.resolve4H? c = some r := by
  have hb : wEnd P S.src.src.src.gen.id S.src.src.cospans = some r.b := seqOK.src_end P r.okE
  have hE := resolveH_complete hT r.okE r.codeE
  have hL := resolve3H_complete r.okE r.okL r.codeL
  have hr := resolve4H_complete P hT4 r.okE r.okL r.ok r.code
  unfold Cell.resolve4H?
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
        · rename_i M' hr'
          rw [hr] at hr'
          obtain rfl := Option.some.inj hr'
          simp only [r.tgt, ↓reduceDIte]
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

/-- The value of a resolved checked 4-cell: a 4-cell between the values of the lists of steps
of its source and target. -/
noncomputable def evalCell4H {S T : Diag 3} {c : Cell P 4 S T} (r : Resolution4H c) :
    G.evalSteps r.hs r.okE rfl r.L r.okL ⟶
      G.evalSteps r.hs r.okE rfl (seq4HApply P r.L r.M) (seq4HOK.apply_ok r.okL r.ok) ≫
        eqToHom (G.evalSeqTo_congr (congrArg flat (seq4HOK.apply_tgt r.ok))
          ((seq4HOK.apply_ok r.okL r.ok).apply_ok r.okE) (r.okL.apply_ok r.okE)
          ((seq4HOK.apply_ok r.okL r.ok).apply_tgt.trans rfl) (r.okL.apply_tgt.trans rfl)) :=
  G.evalSeq4H r.okE rfl r.L r.okL r.M r.ok

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell4H_unique (hT : Tagged P) (hT4 : Tagged4 P) {S T : Diag 3}
    {c : Cell P 4 S T} (r r' : Resolution4H c) : HEq (evalCell4H G r) (evalCell4H G r') := by
  rw [Resolution4H.ext_tagged hT hT4 r r']

end Cell4

end Diagram.Internal.Eval
