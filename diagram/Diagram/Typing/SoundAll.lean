module

public import Diagram.Typing.DecInj
public import Diagram.Theory.Normalize.Relative.Category

/-!
# Diagram.Typing.SoundAll — decode soundness in every dimension

`Sound o L dO dM` bundles what one level of decoding satisfies: a lawful label level,
decode soundness for diagrams and rewrites (`ObjSound`, `MorSound`), identities and composites
decode to identities and composites (`DecId`, `DecComp`), decoding is injective (`DecInjO`,
`DecInjM`), and the codes have checked identities, checked composites and associative
composition (`IdOK`, `CompOK`, `CompAssoc`).

* `compAssoc_of_dec`: associativity of code composition follows from the rest, through the
  decoding: both bracketings decode to the same composite in a lawful level, and decoding is
  injective.
* `Sound.succ`: `Sound` passes to the next level.
* `sound0`: level zero, for a lawful label table.
* `sound_ops`: every dimension, by induction; `decD_sound`, `decR_sound`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Theory.Normalize.Relative

section Assoc

variable {D R : Type} {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

/-- **Associativity of code composition, through decoding.** -/
theorem compAssoc_of_dec (hL : Lawful L) (hcod : CodOK o) (hm : MorSound o L dO dM)
    (hdc : DecComp o L dM) (hin : DecInjM o L dM) (hc : CompOK o) : CompAssoc o := by
  intro a f b g c k d fg gk ha hf hg hk hfg hgk
  have hb := hcod _ _ _ ha hf
  have hcc := hcod _ _ _ hb hg
  obtain ⟨fg', e1, hfgc⟩ := hc a f b g c ha hf hg
  rw [hfg] at e1; obtain rfl := Except.ok.inj e1
  obtain ⟨gk', e2, hgkc⟩ := hc b g c k d hb hg hk
  rw [hgk] at e2; obtain rfl := Except.ok.inj e2
  obtain ⟨x₁, hx₁, hx₁c⟩ := hc a fg c k d ha hfgc hk
  obtain ⟨x₂, hx₂, hx₂c⟩ := hc a f b gk d ha hf hgkc
  rw [hx₁, hx₂]
  obtain ⟨F, hF, hFok, hFs, hFt⟩ := hm a f b ha hf
  obtain ⟨G, hG, hGok, hGs, hGt⟩ := hm b g c hb hg
  obtain ⟨K, hK, hKok, hKs, -⟩ := hm c k d hcc hk
  have hFG := hdc a f b g c fg F G ha hf hg hfg hF hG
  have hGK := hdc b g c k d gk G K hb hg hk hgk hG hK
  have h₁ := hdc a fg c k d x₁ _ K ha hfgc hk hx₁ hFG hK
  have h₂ := hdc a f b gk d x₂ F _ ha hf hgkc hx₂ hF hGK
  have e₁ : L.tgt F = L.src G := some_inj_eq hFt hGs
  have e₂ : L.tgt G = L.src K := some_inj_eq hGt hKs
  rw [hL.assoc F G K hFok hGok hKok e₁ e₂] at h₁
  rw [hin a x₁ x₂ d d _ ha hx₁c hx₂c h₁ h₂]

end Assoc

/-! ## The bundle -/

section Bundle

variable {D R : Type} (o : LevelOps D R) (L : Level) (dO : D → Option L.Obj)
  (dM : D → R → Option L.Mor)

/-- Everything one level of decoding satisfies. -/
structure Sound : Prop where
  lawful : Lawful L
  obj : ObjSound o L dO
  mor : MorSound o L dO dM
  decId : DecId o L dO dM
  decComp : DecComp o L dM
  injO : DecInjO o L dO
  injM : DecInjM o L dM
  idOK : IdOK o
  compOK : CompOK o
  compAssoc : CompAssoc o

variable {o L dO dM}

/-- **`Sound` passes to the next level.** -/
theorem Sound.succ [Inhabited D] (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o)
    (h : Sound o L dO dM) : Sound (succOps o) L.zz (decZ o L dO dM) (decZM o L dO dM) :=
  have hm := morSound_succOps hf hb hcod h.lawful h.obj h.mor h.decId h.decComp
  have hdc := decComp_succOps hf hb hcod h.lawful h.obj h.mor h.decId h.decComp h.compOK
    h.compAssoc
  have him := decInjM_succOps hf hb hcod h.injO h.injM h.idOK
  have hc := compOK_succOps hf hb hcod h.compOK h.compAssoc
  { lawful := h.lawful.zz
    obj := objSound_succOps hf hcod h.obj h.mor
    mor := hm
    decId := decId_succOps hf hcod h.decId
    decComp := hdc
    injO := decInjO_succOps hf h.injO h.injM
    injM := him
    idOK := idOK_succOps hf
    compOK := hc
    compAssoc := compAssoc_of_dec h.lawful.zz (codOK_succOps hf hb) hm hdc him hc }

end Bundle

/-! ## Level zero -/

section Zero

variable {sig : Signature}

/-- Checked composites at level zero, for a lawful label table. -/
theorem compOK0 (hL : LabelLawful sig) : CompOK (ops0 sig) := by
  intro a f b g c ha hf hg
  cases f with
  | id =>
    simp only [ops0, Except.ok.injEq] at hf
    subst hf
    exact ⟨g, rfl, hg⟩
  | step x y l₁ =>
    obtain rfl := step_cod sig hf
    cases g with
    | id =>
      simp only [ops0, Except.ok.injEq] at hg
      subst hg
      exact ⟨_, rfl, hf⟩
    | step y' z l₂ =>
      obtain rfl := step_cod sig hg
      obtain ⟨rfl, ⟨ex, hex⟩, -, d₁, -⟩ := checkR_step_iff.mp hf
      obtain ⟨rfl, -, ⟨ez, hez⟩, d₂, -⟩ := checkR_step_iff.mp hg
      have hs : ∀ {u v : Cell0} {l : Option FrameLabel},
          (ops0 sig).checkD u = .ok () → (ops0 sig).checkR (.step u v l) u = .ok v →
            stepOK sig u l v := by
        intro u v l hu h
        obtain ⟨F, hF, hok, hs, ht⟩ := morSound0 sig u (.step u v l) v hu h
        simp only [dec0M, Option.some.injEq] at hF
        subst hF
        have hne : u ≠ v := by
          obtain ⟨-, -, -, hd, -⟩ := checkR_step_iff.mp h
          intro e; subst e; omega
        exact (morOK_step (f := (u, l, v)) hne).mp hok
      have hb := codOK_ops0 sig _ _ _ ha hf
      obtain ⟨l, hl, hcl, -⟩ := hL.closed _ _ _ _ _ (hs ha hf) (hs hb hg)
      refine ⟨.step x z l, ?_, ?_⟩
      · simp [ops0, hl]
      · exact checkR_step_iff.mpr ⟨rfl, ⟨ex, hex⟩, ⟨ez, hez⟩, by omega, hcl⟩

/-- **Level zero is sound**, for a lawful label table. -/
theorem sound0 (hL : LabelLawful sig) : Sound (ops0 sig) (labLevel sig) (fun c => some c) dec0M :=
  have hc := compOK0 hL
  { lawful := lawful_labLevel hL
    obj := objSound0 sig
    mor := morSound0 sig
    decId := decId0 sig
    decComp := decComp0 sig
    injO := decInjO0 sig
    injM := decInjM0 sig
    idOK := idOK0 sig
    compOK := hc
    compAssoc := compAssoc_of_dec (lawful_labLevel hL) (codOK_ops0 sig) (morSound0 sig)
      (decComp0 sig) (decInjM0 sig) hc }

end Zero

/-! ## Every dimension -/

variable {sig : Signature}

/-- **Decoding is sound in every dimension**, for a lawful label table. -/
theorem sound_ops (hL : LabelLawful sig) :
    ∀ n, Sound (ops sig n) (LL sig n) (dec sig n).1 (dec sig n).2
  | 0 => sound0 hL
  | n + 1 =>
    letI := instInhabitedDiag n
    (sound_ops hL n).succ (fwdSound_ops sig n) (bwd_cod_ops sig n).1 (codOK_ops sig n)

/-- **Decode soundness for diagrams, every dimension.**  A checked `n`-diagram decodes to a
valid object of `Zⁿ(labLevel sig)`. -/
theorem decD_sound (hL : LabelLawful sig) (n : Nat) {d : Diag n}
    (hd : (ops sig n).checkD d = .ok ()) : ∃ X, decD sig n d = some X ∧ (LL sig n).ObjOK X :=
  (sound_ops hL n).obj d hd

/-- **Decode soundness for rewrites, every dimension.**  A checked `n`-rewrite decodes to a
valid morphism of `Zⁿ(labLevel sig)` between the decoded endpoints. -/
theorem decR_sound (hL : LabelLawful sig) (n : Nat) {d e : Diag n} {r : Rew n}
    (hd : (ops sig n).checkD d = .ok ()) (hr : (ops sig n).checkR r d = .ok e) :
    ∃ F, decR sig n d r = some F ∧ (LL sig n).MorOK F ∧ decD sig n d = some ((LL sig n).src F) ∧
      decD sig n e = some ((LL sig n).tgt F) :=
  (sound_ops hL n).mor d r e hd hr

end Diagram.Typing
