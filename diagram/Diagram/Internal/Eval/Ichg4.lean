module

public import Diagram.Internal.Eval.Resolve4H

/-!
# Diagram.Internal.Eval.Ichg4 — interchangers of steps in 4-diagrams (PLAN §7.1 K1, `n = 4`)

A 4-diagram whose 3-slices are lists of cospan steps (`Eval.Model4H`) has two kinds of
cospans: 4-events (`Eval.Resolve4H`), and interchangers of two consecutive steps of a 3-slice.
An interchanger is a contraction of the two steps into one step (the forward cone of the
4-cospan), followed by the expansion of that step into the two steps in the other order (its
backward cone), as a contraction of two events into one height is in dimension 3 (`Eval.Ctr`).

The two steps act on disjoint windows of heights, one below the other. The lower step `u` acts
on the bottom `c = u.top` heights `Lo` of the heights `Hp` before it, and the upper step on the
rest `Hi`, as the step `v₀` on `Hi` shifted up past the heights below it.

* `MStep.top`, `MStep.lower`, `MStep.singLen`: the top of the source window of a step, a step
  shifted down by `k` heights, and the number of singular heights of a step.
* `Ichg4 = (p, lf)`: the interchanger of the steps at positions `p` and `p + 1`; if `lf`, the
  lower one comes first. `Ichg4.parts` reads `u` and `v₀` off the list of steps.
* `ichgOrd₁` (lower first: `u`, then `v₀` shifted past the heights after `u`) and `ichgOrd₂`
  (upper first: `v₀` shifted past `Lo`, then `u`): the two orders.
* `Ichg4.At`, `Ichg4OK`: the interchanger is typed (decidable). `Ichg4.apply`: the steps after
  it, the other order.
* `ichgMerged`: the step of the singular 3-slice, both steps at once. `ichgBody`: the
  contraction cone of either order into it. `Ichg4.code`: the 4-cospan.
* `decodeIchg4`, `decodeIchg4_sound`, `decodeIchg4_complete`: reading an interchanger off a
  4-cospan.

**Support boundary.** The typing of `u` on `Lo`, of `v₀` on `Hi`, of both orders, and
`MStep.ShiftOK` of `u` and `v₀` are checked, not derived. Steps whose windows overlap (a step
through an interchanger, a 3-cell beside a passive event) are not interchangers here.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-! ## Windows of steps -/

/-- A merge cone shifted down by `k` heights. -/
def MergeG.lower (k : Nat) (m : MergeG) : MergeG := { m with j := m.j - k }

/-- A cospan step shifted down by `k` heights. -/
def MStep.lower (k : Nat) (s : MStep) : MStep :=
  ⟨s.fwd.map (MergeG.lower k), s.bwd.map (MergeG.lower k)⟩

/-- The top of the source window of a step: the end of its highest forward cone. -/
def MStep.top (s : MStep) : Nat := (s.fwd.map fun m => m.j + m.n).foldr max 0

/-- The number of singular heights of a step whose source has `len` heights: each forward cone
merges its source heights into one. -/
def MStep.singLen (s : MStep) (len : Nat) : Nat := len + s.fwd.length - (s.fwd.map (·.n)).sum

/-! ## Interchangers -/

/-- **An interchanger** of the steps at positions `p` and `p + 1` of a list of steps. If `lf`,
the lower step comes first. -/
structure Ichg4 where
  /-- The position of the first of the two steps. -/
  p : Nat
  /-- Whether the lower step comes first. -/
  lf : Bool
  deriving DecidableEq, Repr

section Ichg

variable (P : CheckedPres)

/-- Lower first: `u` on the bottom `u.top` heights of `hs`, then `v₀` shifted past the heights
after `u`. -/
def ichgOrd₁ (hs : List (List Event)) (u v₀ : MStep) : List MStep :=
  [u, v₀.shift (u.next P (hs.take u.top)).length 0]

/-- Upper first: `v₀` shifted past the bottom `u.top` heights, then `u`. -/
def ichgOrd₂ (u v₀ : MStep) : List MStep := [v₀.shift u.top 0, u]

/-- The heights before the step at position `p`. -/
abbrev hAt (H : List (List Event)) (L : List MStep) (p : Nat) : List (List Event) :=
  steps3Apply P H (L.take p)

/-- The lower step `u` and the upper step `v₀` (shifted down to its window) of an
interchanger. -/
def Ichg4.parts (H : List (List Event)) (L : List MStep) (i : Ichg4) : Option (MStep × MStep) :=
  match L[i.p]?, L[i.p + 1]? with
  | some s₁, some s₂ =>
    if i.lf then
      some (s₁, s₂.lower (s₁.next P ((hAt P H L i.p).take s₁.top)).length)
    else some (s₂, s₁.lower s₂.top)
  | _, _ => none

/-- The source order of the interchanger. -/
def ichgSrc (lf : Bool) (hs : List (List Event)) (u v₀ : MStep) : List MStep :=
  if lf then ichgOrd₁ P hs u v₀ else ichgOrd₂ u v₀

/-- The target order of the interchanger. -/
def ichgTgt (lf : Bool) (hs : List (List Event)) (u v₀ : MStep) : List MStep :=
  if lf then ichgOrd₂ u v₀ else ichgOrd₁ P hs u v₀

/-- **Is the interchanger typed**, with lower step `u` and upper step `v₀`? The list of steps is
typed from `H`, its steps from `p` are the source order, `u` is typed on the bottom `u.top`
heights `Lo` before it and `v₀` on the rest `Hi` (on the word after `Lo`), both can be shifted,
and the target order is typed. -/
def Ichg4.At (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (i : Ichg4)
    (u v₀ : MStep) : Prop :=
  seqOK P a b w (flat H) ∧ Steps3OK P a b w H L ∧ i.p + 2 ≤ L.length ∧
    u.top ≤ (hAt P H L i.p).length ∧
    (L.drop i.p).take 2 = ichgSrc P i.lf (hAt P H L i.p) u v₀ ∧
    u.ShiftOK P ∧ v₀.ShiftOK P ∧
    Step3OK P a b w ((hAt P H L i.p).take u.top) u ∧
    Step3OK P a b (seqApply P w (flat ((hAt P H L i.p).take u.top)))
      ((hAt P H L i.p).drop u.top) v₀ ∧
    Steps3OK P a b w (hAt P H L i.p) (ichgTgt P i.lf (hAt P H L i.p) u v₀)

instance (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (i : Ichg4)
    (u v₀ : MStep) : Decidable (Ichg4.At P a b w H L i u v₀) := by
  unfold Ichg4.At; infer_instance

/-- Is the interchanger typed on the list of steps `L` from `H`? -/
def Ichg4OK (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (i : Ichg4) :
    Prop :=
  ∃ u v₀, i.parts P H L = some (u, v₀) ∧ i.At P a b w H L u v₀

instance (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (i : Ichg4) :
    Decidable (Ichg4OK P a b w H L i) :=
  match hp : i.parts P H L with
  | some (u, v₀) =>
    if h : i.At P a b w H L u v₀ then isTrue ⟨u, v₀, hp, h⟩
    else isFalse (by
      rintro ⟨u', v₀', hp', h'⟩
      rw [hp] at hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
      exact h h')
  | none => isFalse (by rintro ⟨u', v₀', hp', -⟩; rw [hp] at hp'; cases hp')

/-- The list of steps after the interchanger: the target order in place of the source order. -/
def Ichg4.apply (H : List (List Event)) (L : List MStep) (i : Ichg4) : List MStep :=
  match i.parts P H L with
  | some (u, v₀) => L.take i.p ++ (ichgTgt P i.lf (hAt P H L i.p) u v₀ ++ L.drop (i.p + 2))
  | none => L

/-! ## Codes -/

/-- The codes of a list of merge cones. -/
def conesCode (ms : List MergeG) : Option (List (Cone (Rew 1))) := ms.mapM (·.cone P)

/-- The step of the singular 3-slice of an interchanger: the cones of `u` below those of `v₀`,
shifted past `Lo` in the forward leg and past the heights after `u` in the backward leg. -/
def ichgMerged (hs : List (List Event)) (u v₀ : MStep) : MStep :=
  ⟨u.fwd ++ v₀.fwd.map (MergeG.shift u.top 0),
    u.bwd ++ v₀.bwd.map (MergeG.shift (u.next P (hs.take u.top)).length 0)⟩

/-- The target, regular and singular witnesses of the contraction cone of either order of the
two steps into the merged step. Each source step's singular slice maps to the merged one by the
other step's leg; the regular slice between the two steps maps to it by the backward leg of the
first and the forward leg of the second. -/
def ichgWit (lf : Bool) (hs : List (List Event)) (u v₀ : MStep) :
    Option (Cospan (Rew 2) × List (Rew 2) × List (Rew 2)) :=
  let c := u.top
  let c' := (u.next P (hs.take c)).length
  let n := u.singLen c
  match (ichgMerged P hs u v₀).code P, conesCode P u.fwd, conesCode P u.bwd,
    conesCode P (v₀.fwd.map (MergeG.shift c' 0)), conesCode P (v₀.fwd.map (MergeG.shift n 0)),
    conesCode P (v₀.bwd.map (MergeG.shift c 0)), conesCode P (v₀.bwd.map (MergeG.shift n 0)) with
  | some t, some uF, some uB, some vF, some vFn, some vB, some vBn =>
    if lf then some (t, [t.fwd, Rew.mk (uB ++ vF), t.bwd], [Rew.mk vFn, Rew.mk uB])
    else some (t, [t.fwd, Rew.mk (uF ++ vB), t.bwd], [Rew.mk uF, Rew.mk vBn])
  | _, _, _, _, _, _, _ => none

/-- **The contraction cone** of either order of the two steps into the merged step. -/
def ichgBody (lf : Bool) (hs : List (List Event)) (u v₀ : MStep) :
    Option (ConeBody (Rew 2)) :=
  ((ichgSrc P lf hs u v₀).mapM (MStep.code P)).bind fun src =>
    (ichgWit P lf hs u v₀).map fun r => ⟨src, r.1, r.2.1, r.2.2⟩

theorem ichgBody_source {lf : Bool} {hs : List (List Event)} {u v₀ : MStep}
    {b : ConeBody (Rew 2)} (h : ichgBody P lf hs u v₀ = some b) :
    (ichgSrc P lf hs u v₀).mapM (MStep.code P) = some b.source := by
  unfold ichgBody at h
  obtain ⟨src, hsrc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hsrc

/-- **The code of an interchanger**: the contraction cone of the source order, and that of the
target order as the backward cone, at position `p`. -/
def Ichg4.code (H : List (List Event)) (L : List MStep) (i : Ichg4) : Option (Cospan (Rew 3)) :=
  match i.parts P H L with
  | some (u, v₀) =>
    match ichgBody P i.lf (hAt P H L i.p) u v₀, ichgBody P (!i.lf) (hAt P H L i.p) u v₀ with
    | some bF, some bB => some ⟨Rew.mk [⟨i.p, bF⟩], Rew.mk [⟨i.p, bB⟩]⟩
    | _, _ => none
  | none => none

/-! ## Reading -/

/-- **Read an interchanger** off a 4-cospan, on the list of steps `L` from `H`: the position is
the index of its single forward cone; the lower-first reading is tried first. The result is kept
only if it is typed and its code is the cospan. -/
def decodeIchg4 (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep)
    (c : Cospan (Rew 3)) : Option Ichg4 :=
  match (show List (Cone (Rew 2)) from c.fwd) with
  | [cone] =>
    if Ichg4OK P a b w H L ⟨cone.index, true⟩ ∧ (Ichg4.mk cone.index true).code P H L = some c
    then some ⟨cone.index, true⟩
    else if Ichg4OK P a b w H L ⟨cone.index, false⟩ ∧
        (Ichg4.mk cone.index false).code P H L = some c then some ⟨cone.index, false⟩
    else none
  | _ => none

variable {P}

/-- Reading is sound: the interchanger is typed and has the cospan as its code. -/
theorem decodeIchg4_sound {a b : Nat} {w : Word} {H : List (List Event)} {L : List MStep}
    {c : Cospan (Rew 3)} {i : Ichg4} (h : decodeIchg4 P a b w H L c = some i) :
    Ichg4OK P a b w H L i ∧ i.code P H L = some c := by
  unfold decodeIchg4 at h
  split at h
  · split_ifs at h with h₁ h₂
    · obtain rfl := Option.some.inj h; exact h₁
    · obtain rfl := Option.some.inj h; exact h₂
  · exact absurd h (by simp)

theorem Ichg4.code_fwd {H : List (List Event)} {L : List MStep} {i : Ichg4}
    {c : Cospan (Rew 3)} (h : i.code P H L = some c) :
    ∃ b, (show List (Cone (Rew 2)) from c.fwd) = [⟨i.p, b⟩] := by
  unfold Ichg4.code at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h; exact ⟨_, rfl⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The target order of a typed interchanger is read off the backward cone of its code. -/
theorem Ichg4.code_bwd {a b : Nat} {w : Word} {H : List (List Event)} {L : List MStep}
    {i : Ichg4} {c : Cospan (Rew 3)} (hi : Ichg4OK P a b w H L i) (h : i.code P H L = some c) :
    ∃ u v₀ bB, i.parts P H L = some (u, v₀) ∧
      (show List (Cone (Rew 2)) from c.bwd) = [⟨i.p, bB⟩] ∧
      (ichgTgt P i.lf (hAt P H L i.p) u v₀).mapM (MStep.code P) = some bB.source := by
  obtain ⟨u, v₀, hp, -⟩ := hi
  simp only [Ichg4.code, hp] at h
  split at h
  · rename_i bF bB _ hB
    obtain rfl := Option.some.inj h
    refine ⟨u, v₀, bB, hp, rfl, ?_⟩
    have hs : ichgSrc P (!i.lf) (hAt P H L i.p) u v₀ = ichgTgt P i.lf (hAt P H L i.p) u v₀ := by
      cases i.lf <;> rfl
    rw [← hs]
    exact ichgBody_source P hB
  · exact absurd h (by simp)

/-- The steps of a typed list are read off their codes. -/
theorem Steps3OK.read {a b : Nat} {w : Word} : {hs : List (List Event)} → {L : List MStep} →
    Steps3OK P a b w hs L → ∀ s ∈ L, s.Read P
  | _, [], _, _, hs => absurd hs (by simp)
  | _, t :: L, h, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1.2
    · exact Steps3OK.read h.2 s hs

/-- Read steps with the same codes are equal. -/
theorem mapM_code_inj : {L₁ L₂ : List MStep} → (∀ s ∈ L₁, s.Read P) → (∀ s ∈ L₂, s.Read P) →
    {cs : List (Cospan (Rew 2))} → L₁.mapM (MStep.code P) = some cs →
    L₂.mapM (MStep.code P) = some cs → L₁ = L₂
  | [], [], _, _, _, _, _ => rfl
  | [], s :: L₂, _, _, cs, h₁, h₂ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h₁
    subst h₁
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₂
    obtain ⟨_, _, _, _, h⟩ := h₂
    cases h
  | s :: L₁, [], _, _, cs, h₁, h₂ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h₂
    subst h₂
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁
    obtain ⟨_, _, _, _, h⟩ := h₁
    cases h
  | s₁ :: L₁, s₂ :: L₂, r₁, r₂, cs, h₁, h₂ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁ h₂
    obtain ⟨c₁, hc₁, cs₁, hcs₁, rfl⟩ := h₁
    obtain ⟨c₂, hc₂, cs₂, hcs₂, he⟩ := h₂
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    have e₁ := decodeStep_code (r₁ s₁ List.mem_cons_self) hc₁
    have e₂ := decodeStep_code (r₂ s₂ List.mem_cons_self) hc₂
    rw [e₁] at e₂
    obtain rfl := Option.some.inj e₂
    rw [mapM_code_inj (fun t ht => r₁ t (List.mem_cons_of_mem _ ht))
      (fun t ht => r₂ t (List.mem_cons_of_mem _ ht)) hcs₁ hcs₂]

theorem Ichg4.apply_eq {H : List (List Event)} {L : List MStep} {i : Ichg4} {u v₀ : MStep}
    (hp : i.parts P H L = some (u, v₀)) :
    i.apply P H L = L.take i.p ++ (ichgTgt P i.lf (hAt P H L i.p) u v₀ ++ L.drop (i.p + 2)) := by
  unfold Ichg4.apply; rw [hp]

/-- Two typed interchangers at the same position with the same code have the same result. -/
theorem Ichg4.apply_code {a b : Nat} {w : Word} {H : List (List Event)} {L : List MStep}
    {i i' : Ichg4} (hp : i.p = i'.p) (hi : Ichg4OK P a b w H L i) (hi' : Ichg4OK P a b w H L i')
    {c : Cospan (Rew 3)} (h : i.code P H L = some c) (h' : i'.code P H L = some c) :
    i.apply P H L = i'.apply P H L := by
  obtain ⟨u, v₀, bB, hq, hc, hs⟩ := Ichg4.code_bwd hi h
  obtain ⟨u', v₀', bB', hq', hc', hs'⟩ := Ichg4.code_bwd hi' h'
  rw [hc, hp] at hc'
  obtain rfl := (Cone.mk.inj (List.cons.inj hc').1).2
  obtain ⟨u₁, v₁, hq₁, hA⟩ := hi
  obtain ⟨u₁', v₁', hq₁', hA'⟩ := hi'
  rw [hq] at hq₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq₁)
  rw [hq'] at hq₁'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq₁')
  have ht := mapM_code_inj (Steps3OK.read hA.2.2.2.2.2.2.2.2.2)
    (hp ▸ Steps3OK.read hA'.2.2.2.2.2.2.2.2.2) hs (hp ▸ hs')
  rw [Ichg4.apply_eq hq, Ichg4.apply_eq hq', ht, hp]

/-- **Reading is complete**: a typed interchanger whose code is the cospan is read, as an
interchanger at the same position with the same result. -/
theorem decodeIchg4_complete {a b : Nat} {w : Word} {H : List (List Event)} {L : List MStep}
    {c : Cospan (Rew 3)} {i : Ichg4} (hi : Ichg4OK P a b w H L i) (h : i.code P H L = some c) :
    ∃ i', decodeIchg4 P a b w H L c = some i' ∧ i'.p = i.p ∧ i'.apply P H L = i.apply P H L := by
  obtain ⟨bF, hF⟩ := Ichg4.code_fwd h
  have hd : decodeIchg4 P a b w H L c =
      if Ichg4OK P a b w H L ⟨i.p, true⟩ ∧ (Ichg4.mk i.p true).code P H L = some c
      then some ⟨i.p, true⟩
      else if Ichg4OK P a b w H L ⟨i.p, false⟩ ∧
          (Ichg4.mk i.p false).code P H L = some c then some ⟨i.p, false⟩
      else none := by
    unfold decodeIchg4; rw [hF]
  rw [hd]
  rcases i with ⟨p, _ | _⟩
  · split_ifs with h₁ h₂
    · exact ⟨_, rfl, rfl, Ichg4.apply_code rfl h₁.1 hi h₁.2 h⟩
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact absurd ⟨hi, h⟩ h₂
  · split_ifs with h₁
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact absurd ⟨hi, h⟩ h₁
    · exact absurd ⟨hi, h⟩ h₁

end Ichg

end Diagram.Internal.Eval
