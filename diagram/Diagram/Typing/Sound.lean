module

public import Diagram.Typing.Decode
public import Diagram.Internal.ConeMap
public import Mathlib.Tactic.Choose
public import Diagram.Core.Rules

/-!
# Diagram.Typing.Sound — decode soundness

Checked codes decode to valid dense diagrams over the label level.  The statement is proved
one level at a time for any level operations `o` and any label level `L`, given decoders
`dO`, `dM` for the level below:

* `ObjSound`: checked objects decode to valid objects;
* `MorSound`: checked rewrites decode to valid morphisms with the decoded endpoints.

`decZ_sound`: if the level below is `ObjSound` and `MorSound`, every checked diagram of the
next level decodes (`decZ`) to a valid zigzag (`Zigzag.OK`) with the decoded slices and legs.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

section Lift

variable {D R : Type} [Inhabited D] {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

variable (o L dO dM) in
/-- Checked objects decode to valid objects. -/
def ObjSound : Prop := ∀ a, o.checkD a = .ok () → ∃ X, dO a = some X ∧ L.ObjOK X

variable (o L dO dM) in
/-- Checked rewrites decode to valid morphisms between the decoded endpoints. -/
def MorSound : Prop :=
  ∀ a r b, o.checkD a = .ok () → o.checkR r a = .ok b →
    ∃ f, dM a r = some f ∧ L.MorOK f ∧ dO a = some (L.src f) ∧ dO b = some (L.tgt f)

/-- **Decode soundness for diagrams, one level.**  A checked diagram of the next level decodes
to a valid zigzag whose regular and singular objects are the decoded slices. -/
theorem decZ_sound (hf : FwdSound o) (hcod : CodOK o) (ho : ObjSound o L dO)
    (hm : MorSound o L dO dM) {d : DiagN D R} (hd : (succOps o).checkD d = .ok ()) :
    ∃ sl X, slicesAux o d.source d.cospans = .ok sl ∧ decZ o L dO dM d = some X ∧ X.OK ∧
      X.len = d.cospans.length ∧
      (∀ i : Fin (X.len + 1), dO (sl.getD (2 * i.val) default) = some (X.reg i)) ∧
      (∀ j : Fin X.len, dO (sl.getD (2 * j.val + 1) default) = some (X.sing j)) := by
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  obtain ⟨sl, hsl, hok⟩ := (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩
  have hsing_ok : ∀ j : Fin d.cospans.length, o.checkD (sl.getD (2 * j.val + 1) default) = .ok () :=
    fun j => hcod _ _ _ (hok.reg_ok j.val (by omega)) (hok.fwd_ok j.val j.isLt)
  have hreg : ∀ i : Fin (d.cospans.length + 1), ∃ X,
      dO (sl.getD (2 * i.val) default) = some X ∧ L.ObjOK X :=
    fun i => ho _ (hok.reg_ok i.val (by omega))
  have hsing : ∀ j : Fin d.cospans.length, ∃ X,
      dO (sl.getD (2 * j.val + 1) default) = some X ∧ L.ObjOK X :=
    fun j => ho _ (hsing_ok j)
  have hfwd : ∀ j : Fin d.cospans.length, ∃ f,
      dM (sl.getD (2 * j.val) default) d.cospans[j].fwd = some f ∧ L.MorOK f ∧
      dO (sl.getD (2 * j.val) default) = some (L.src f) ∧
      dO (sl.getD (2 * j.val + 1) default) = some (L.tgt f) :=
    fun j => hm _ _ _ (hok.reg_ok j.val (by omega)) (hok.fwd_ok j.val j.isLt)
  have hbwd : ∀ j : Fin d.cospans.length, ∃ f,
      dM (sl.getD (2 * (j.val + 1)) default) d.cospans[j].bwd = some f ∧ L.MorOK f ∧
      dO (sl.getD (2 * (j.val + 1)) default) = some (L.src f) ∧
      dO (sl.getD (2 * j.val + 1) default) = some (L.tgt f) :=
    fun j => hm _ _ _ (hok.reg_ok (j.val + 1) (by omega)) (hok.bwd_ok j.val j.isLt)
  choose regF hregF hregOK using hreg
  choose singF hsingF hsingOK using hsing
  choose fwdF hfwdF hfwdOK hfwdS hfwdT using hfwd
  choose bwdF hbwdF hbwdOK hbwdS hbwdT using hbwd
  refine ⟨sl, { len := d.cospans.length, reg := regF, sing := singF, fwd := fwdF, bwd := bwdF },
    hsl, ?_, ?_, rfl, hregF, hsingF⟩
  · unfold decZ
    rw [hsl]
    simp only [optFn_eq_some.mpr hregF, optFn_eq_some.mpr hsingF, optFn_eq_some.mpr hfwdF,
      optFn_eq_some.mpr hbwdF, bind, Option.bind, pure]
  · refine ⟨hregOK, hsingOK, hfwdOK, hbwdOK, ?_, ?_, ?_, ?_⟩
    · intro j
      have := (hfwdS j).symm.trans (hregF j.castSucc)
      exact Option.some.inj this
    · intro j
      exact Option.some.inj ((hfwdT j).symm.trans (hsingF j))
    · intro j
      exact Option.some.inj ((hbwdS j).symm.trans (hregF j.succ))
    · intro j
      exact Option.some.inj ((hbwdT j).symm.trans (hsingF j))

end Lift

/-! ## Level zero -/

variable (sig : Signature)

/-- A port typing `pg` agrees with K0's `checkLabel`. -/
def PortsAgree (pg : Gen → FrameLabel → Option Gen) : Prop :=
  ∀ s b fl, checkLabel sig s b (some fl) = .ok () → pg b fl = some s

theorem portsAgree_sigPortGen : PortsAgree sig (sigPortGen sig) := by
  intro s b fl h
  unfold checkLabel findGen at h
  unfold sigPortGen
  cases hfind : sig.find? b with
  | none => simp [hfind, raise, bind, Except.bind] at h
  | some e =>
    simp only [hfind, bind, Except.bind] at h
    simp only [Option.bind_some]
    cases hfr : e.framed
    · simp [hfr, raise] at h
    · simp only [hfr, Bool.not_true, Bool.false_eq_true, ite_false] at h
      split at h
      · simp [raise] at h
      split at h
      · simp [raise] at h
      split at h
      · simp [raise] at h
      split at h
      · simp [raise] at h
      cases c5 : e.ports.find? (·.1 == fl) with
      | none => simp [c5, raise] at h
      | some p =>
        obtain ⟨fl', g'⟩ := p
        simp only [c5] at h
        by_cases c6 : g' = s
        · simp [c6]
        · simp [c6, raise] at h

/-- Any port typing that agrees with K0's `checkLabel` gives the same ports as `sigPortGen`
on every port that checks. -/
theorem portsAgree_eq {pg : Gen → FrameLabel → Option Gen} (hp : PortsAgree sig pg)
    {s b : Gen} {fl : FrameLabel} (h : checkLabel sig s b (some fl) = .ok ()) :
    pg b fl = sigPortGen sig b fl := by
  rw [hp _ _ _ h, portsAgree_sigPortGen sig _ _ _ h]

theorem objSound0 : ObjSound (ops0 sig) (labLevel sig) (fun c => some c) :=
  fun a h => ⟨a, rfl, h⟩

theorem morSound0 :
    MorSound (ops0 sig) (labLevel sig) (fun c => some c) dec0M := by
  intro a r b ha h
  cases r with
  | id =>
    simp only [ops0, Except.ok.injEq] at h
    subst h
    refine ⟨(a, none, a), rfl, ?_, rfl, rfl⟩
    show (if a = a then none = none ∧ ptOK sig a else _)
    simp only [↓reduceIte, true_and]; exact ha
  | step x y l =>
    have hy : y = b := by
      simp only [ops0] at h
      by_cases h0 : x ≠ a
      · simp [h0, raise, bind, Except.bind] at h
      rcases h1 : findGen sig x.gen with e | _ <;> simp [h0, h1, bind, Except.bind] at h
      rcases h2 : findGen sig y.gen with e | _ <;> simp [h2] at h
      by_cases h3 : x.gen.dim < y.gen.dim <;> simp [h3, raise, pure, Except.pure] at h
      rcases h4 : checkLabel sig x.gen y.gen l with e | _ <;> simp [h4] at h
      exact h
    subst hy
    obtain ⟨hx, -, -, hdim, hl⟩ := checkR_step_iff.mp h
    subst hx
    refine ⟨(x, l, y), rfl, ?_, rfl, rfl⟩
    have hne : x ≠ y := fun e => by subst e; omega
    show (if x = y then _ else stepOK sig x l y)
    rw [if_neg hne]
    refine ⟨h, ?_⟩
    cases l with
    | none => trivial
    | some fl => exact portsAgree_sigPortGen sig _ _ _ hl

/-- **Decode soundness for 1-diagrams.** -/
theorem decD_sound_one {d : Diag 1}
    (hd : (ops sig 1).checkD d = .ok ()) :
    ∃ X, decD sig 1 d = some X ∧ (LL sig 1).ObjOK X := by
  let _ := instInhabitedDiag 0
  obtain ⟨sl, X, -, hX, hok, -⟩ :=
    decZ_sound (o := ops0 sig) (L := labLevel sig) (fwdSound_ops sig 0) (codOK_ops sig 0)
      (objSound0 sig) (morSound0 sig) hd
  exact ⟨X, hX, hok⟩

end Diagram.Typing
