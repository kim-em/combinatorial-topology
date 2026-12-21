module

public import Diagram.Typing.CheckCtx
public import Diagram.Typing.AttachUp

/-!
# Diagram.Typing.WhiskChecks — whiskering along the `m`-boundary preserves checks

At dimension `m + 1`, whiskering by `w` is composing with `w` (`ctxOK_left`, `ctxOK_right`);
above it, it is the lift of the level below (`CtxOK.succ`). So whiskering a checked code by a
checked `w` with the junction gives a checked code, in every dimension (`whiskChecks`), and
attaching at the target is typed iff both parts are, with no further hypothesis on checks
(`localTyped_attach'`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

theorem CtxOK.congr {D R : Type} {o : LevelOps D R} {φ φ' : D → D} {ρ ρ' : R → R}
    {Q Q' : D → Prop} (H : CtxOK o φ ρ Q) (hφ : ∀ x, φ x = φ' x) (hρ : ∀ r, ρ r = ρ' r)
    (hQ : ∀ x, Q x ↔ Q' x) : CtxOK o φ' ρ' Q' := by
  obtain rfl : φ = φ' := funext hφ
  obtain rfl : ρ = ρ' := funext hρ
  obtain rfl : Q = Q' := funext fun x => propext (hQ x)
  exact H

theorem shift_zero_cons (n : Nat) (es : List Nat) (r : Rew (n + 1)) :
    Rew.shift (n + 1) (0 :: es) r = liftR (Rew.shift n es) r := rfl

variable {sig : Signature} (m : Nat)

/-- **Left whiskering along the `m`-boundary is a context operation** at every level. -/
theorem ctxOK_LA {w : Diag (m + 1)} (hw : w.check sig = .ok ()) : ∀ n, m + 1 ≤ n →
    CtxOK (ops sig n) (whiskerLA m w n)
      (Rew.shift n (innerOffset w.cospans.length (n - m - 1))) (JLA m sig w n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    let _ := instInhabitedDiag m
    refine (ctxOK_left (o := ops sig m) (fwdSound_ops sig m) (w := w) hw).congr
      (fun x => (whiskerLA_base m w x).symm) (fun r => ?_) (fun x => ?_)
    · rw [show m + 1 - m - 1 = 0 by omega]
      exact (shift_one_eq m _ r).symm
    · refine Iff.symm ((JLA_base (sig := sig) m w x).trans ?_)
      rw [Diag.tgt_eq_walkEnd]
      rfl
  | succ n hn ih =>
    let _ := instInhabitedDiag n
    refine (ih.succ (fwdSound_ops sig n) (codOK_ops sig n)).congr
      (fun x => (whiskerLA_succ m w hn x).symm) (fun r => ?_) (fun x => (JLA_succ m w hn x).symm)
    obtain ⟨q, hq⟩ : ∃ q, n - m - 1 = q := ⟨_, rfl⟩
    rw [hq, show n + 1 - m - 1 = q + 1 by omega]
    rfl

/-- **Right whiskering along the `m`-boundary is a context operation** at every level. -/
theorem ctxOK_RA {w : Diag (m + 1)} (hw : w.check sig = .ok ()) : ∀ n, m + 1 ≤ n →
    CtxOK (ops sig n) (whiskerRA m w n) (fun r => r) (JRA m sig w n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    let _ := instInhabitedDiag m
    refine (ctxOK_right (o := ops sig m) (fwdSound_ops sig m) (bwd_cod_ops sig m).1 (w := w)
      hw).congr (fun x => (whiskerRA_base m w x).symm) (fun r => rfl) (fun x => ?_)
    refine Iff.symm ((JRA_base (sig := sig) m w x).trans ?_)
    rw [Diag.tgt_eq_walkEnd (n := m) x]
    rfl
  | succ n hn ih =>
    let _ := instInhabitedDiag n
    refine (ih.succ (fwdSound_ops sig n) (codOK_ops sig n)).congr
      (fun x => ?_) (fun r => liftR_id r) (fun x => (JRA_succ m w hn x).symm)
    rw [whiskerRA_succ m w hn x]
    show (⟨whiskerRA m w n x.source, x.cospans.map (cmap fun r => r)⟩ : DiagN (Diag n) (Rew n)) = _
    rw [map_cmap_id]
    rfl

/-- **Whiskering along the `m`-boundary preserves checks.** -/
theorem whiskChecks (P : CheckedPres) : WhiskChecks P := by
  intro m w hw N hN d hd
  exact ⟨fun hj => (ctxOK_LA m hw (N + 1) (by omega)).checkD d hd hj,
    fun hj => (ctxOK_RA m hw (N + 1) (by omega)).checkD d hd hj⟩

variable {P : CheckedPres}

/-- **Attaching at the target, in every dimension**: if `emb` embeds the source of a checked
one-cospan diagram `g` in the target of a checked `d`, attaching `g` along `emb` gives a typed
diagram iff `d` and `g` are typed. -/
theorem localTyped_attach' (hL : LabelLawful P.sig) (hN : ConesNondeg P)
    {n : Nat} {d g a : Diag (n + 1)} {emb : List Nat} (h : attachTarget d g emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {T : Diag n}
    (hT : d.tgt P.sig = .ok T) {es : List (List Nat)} (hes : embeddings P.sig n g.src T = .ok es)
    (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g :=
  localTyped_attach hL hN (whiskChecks P) h hd hg hT hes hm

end Diagram.Typing
