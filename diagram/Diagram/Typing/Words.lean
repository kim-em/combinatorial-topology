module

public import Diagram.Typing.Rigid
public import Diagram.Typing.ConesNormal
public import Diagram.Typing.Boundary
public import Diagram.Typing.DecLift

/-!
# Diagram.Typing.Words — regular slices of typed 2-diagrams are words

In a checked, locally typed 1-diagram every cospan is a weak unit `⟨id, id⟩` or the unique
cospan of the atomic 1-cone of its generator (`word1`). The point at a singular height has the
one-cospan diagram as its restricted neighbourhood (`nbRes1_sing`). If that cospan is not a
weak unit, it is its own normal form (`nf_of_uf`), so it is the atomic cone itself
(`ConesNormal`). Regular slices of a checked typed 2-diagram are checked typed 1-diagrams
(`localTypedD_reg`), so the same holds for every cospan of every regular slice (`slice_word`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {P : CheckedPres}

/-! ## Level zero -/

theorem coneOf_dim {g : Gen} {k : Nat} {cg : Diag k} (h : coneOf P g = some ⟨k, cg⟩) :
    g.dim = k := by
  unfold coneOf at h
  split at h
  · split at h
    · rename_i c _ hc
      obtain rfl := Option.some.inj h
      exact hc.symm
    · cases h
  · cases h

/-- A checked 0-rewrite is the identity or a dimension-raising step. -/
theorem checkR0_cases {sig : Signature} {r : Rew0} {a b : Cell0}
    (h : (ops0 sig).checkR r a = .ok b) :
    (r = .id ∧ b = a) ∨ ∃ l, r = .step a b l ∧ a.gen.dim < b.gen.dim := by
  cases r with
  | id => left; exact ⟨rfl, (Except.ok.inj h).symm⟩
  | step a' b' l =>
    right
    simp only [ops0] at h
    by_cases h1 : a' = a
    · subst h1
      rcases h2 : findGen sig a'.gen with _ | _ <;>
        rcases h3 : findGen sig b'.gen with _ | _ <;>
        by_cases h4 : a'.gen.dim < b'.gen.dim <;>
        rcases h5 : checkLabel sig a'.gen b'.gen l with _ | _ <;>
        simp [h2, h3, h4, h5, bind, Except.bind, raise, pure, Except.pure] at h
      exact ⟨l, by rw [h], by rw [← h]; exact h4⟩
    · simp [h1, bind, Except.bind, raise] at h

/-- Checked 0-rewrites out of one cell with the same decoding are equal. -/
theorem dec0M_inj {sig : Signature} {r₁ r₂ : Rew0} {a b₁ b₂ : Cell0}
    (h₁ : (ops0 sig).checkR r₁ a = .ok b₁) (h₂ : (ops0 sig).checkR r₂ a = .ok b₂)
    (h : dec0M a r₁ = dec0M a r₂) : r₁ = r₂ := by
  rcases checkR0_cases h₁ with ⟨rfl, rfl⟩ | ⟨l₁, rfl, hd₁⟩ <;>
    rcases checkR0_cases h₂ with ⟨rfl, rfl⟩ | ⟨l₂, rfl, hd₂⟩ <;>
    simp only [dec0M, Option.some.injEq, Prod.mk.injEq] at h
  · rfl
  · obtain ⟨-, -, rfl⟩ := h; omega
  · obtain ⟨-, -, rfl⟩ := h; omega
  · obtain ⟨-, rfl, rfl⟩ := h; rfl

/-! ## Neighbourhoods in dimension one -/

/-- The one-cospan 1-diagram at singular height `t` of `R`. -/
def cospanZ (R : Zigzag (labLevel P.sig)) (t : Nat) (h : t < R.len) : Zigzag (labLevel P.sig) where
  len := 1
  reg := fun i => if i.val = 0 then R.reg ⟨t, by omega⟩ else R.reg ⟨t + 1, by omega⟩
  sing := fun _ => R.sing ⟨t, h⟩
  fwd := fun _ => R.fwd ⟨t, h⟩
  bwd := fun _ => R.bwd ⟨t, h⟩

theorem cospanZ_ok {R : Zigzag (labLevel P.sig)} (hR : R.OK) (t : Nat) (h : t < R.len) :
    (cospanZ R t h).OK where
  reg_ok i := by unfold cospanZ; dsimp only; split <;> exact hR.reg_ok _
  sing_ok _ := hR.sing_ok _
  fwd_ok _ := hR.fwd_ok _
  bwd_ok _ := hR.bwd_ok _
  fwd_src i := by
    match i with
    | ⟨0, _⟩ => exact hR.fwd_src ⟨t, h⟩
  fwd_tgt _ := hR.fwd_tgt _
  bwd_src i := by
    match i with
    | ⟨0, _⟩ => exact hR.bwd_src ⟨t, h⟩
  bwd_tgt _ := hR.bwd_tgt _

theorem nbRes1_sing (R : Zigzag (labLevel P.sig)) (t : Nat) (h : t < R.len) :
    nbRes P 1 R [.singular t] = some (cospanZ R t h) := by
  rw [nbRes_sing' (n := 0) R ⟨t, h⟩ []]
  rfl

theorem nbRes1_reg (R : Zigzag (labLevel P.sig)) (i : Nat) (h : i < R.len + 1) :
    nbRes P 1 R [.regular i] = some (Zigzag.identity (R.reg ⟨i, h⟩)) := by
  rw [nbRes_reg' (n := 0) R ⟨i, h⟩ []]
  rfl

theorem le1_sing (R : Zigzag (labLevel P.sig)) (t : Nat) (h : t < R.len) :
    (PtOps.iter (labLevel P.sig) 1).le R [.singular t] [.singular t] :=
  (le_sing_iff (P := P) (n := 0) R t []).mpr ⟨h, by simp [PtOps.iter, PtOps.base]⟩

theorem le1_reg (R : Zigzag (labLevel P.sig)) (i : Nat) (h : i < R.len + 1) :
    (PtOps.iter (labLevel P.sig) 1).le R [.regular i] [.regular i] :=
  (le_reg_iff (P := P) (n := 0) R i []).mpr ⟨h, by simp [PtOps.iter, PtOps.base]⟩

/-- A regular point of a typed 1-diagram is a positively oriented 0-cell. -/
theorem reg1_typed (hN : ConesNondeg P) {R : Zigzag (labLevel P.sig)}
    (hT : LocalTypedD P 1 R) (i : Nat) (h : i < R.len + 1) :
    (R.reg ⟨i, h⟩).ori = .pos ∧ (R.reg ⟨i, h⟩).gen.dim = 0 := by
  obtain ⟨c, hc, hpos, G, hG, N, hNr, hnf⟩ := (pointTypedD_iff P 1 R _).mp (hT _ (le1_reg R i h))
  simp only [labD, h, ↓reduceDIte, Option.some.injEq] at hc
  subst hc
  refine ⟨hpos, ?_⟩
  rw [nbRes1_reg R i h] at hNr
  obtain rfl := Option.some.inj hNr
  rcases refSide_succ_inv (m := 0) hG with ⟨G₁, hG₁, -⟩ | ⟨cg, hcg, hd⟩
  · unfold refSide at hG₁
    rcases hk : coneOf P (R.reg ⟨i, h⟩).gen with _ | ⟨k, cg⟩
    · rw [hk] at hG₁; cases hG₁
    rw [hk] at hG₁
    simp only [Option.bind_eq_bind, Option.bind_some] at hG₁
    rcases hd : decD P.sig k cg with _ | G₀
    · rw [hd] at hG₁; cases hG₁
    rw [hd, Option.bind_some] at hG₁
    by_cases hk0 : k = 0
    · subst hk0; exact coneOf_dim hk
    · simp [idTo, hk0] at hG₁
  · exfalso
    apply hN _ 0 cg G hcg hd (R.reg ⟨i, h⟩)
    rw [← hnf]
    exact nf_identity (sig := P.sig) 0 (R.reg ⟨i, h⟩)

/-- **The dense core.** At a singular height of a valid typed 1-diagram, the cospan is a weak
unit or decodes the atomic 1-cone of its (positively oriented) generator. -/
theorem word1D (hL : LabelLawful P.sig) (hC : ConesNormal P) {R : Zigzag (labLevel P.sig)}
    (hR : R.OK) (hT : LocalTypedD P 1 R) (t : Nat) (ht : t < R.len) :
    (R.sing ⟨t, ht⟩).ori = .pos ∧
    ((R.fwd ⟨t, ht⟩ = (labLevel P.sig).id (R.reg ⟨t, by omega⟩) ∧
        R.bwd ⟨t, ht⟩ = (labLevel P.sig).id (R.reg ⟨t + 1, by omega⟩)) ∨
      ∃ e, coneOf P (R.sing ⟨t, ht⟩).gen = some ⟨1, e⟩ ∧ decD P.sig 1 e = some (cospanZ R t ht)) := by
  obtain ⟨c, hc, hpos, G, hG, N, hNr, hnf⟩ := (pointTypedD_iff P 1 R _).mp (hT _ (le1_sing R t ht))
  simp only [labD, ht, ↓reduceDIte, Option.some.injEq] at hc
  subst hc
  refine ⟨hpos, ?_⟩
  rw [nbRes1_sing R t ht] at hNr
  obtain rfl := Option.some.inj hNr
  by_cases hu : R.fwd ⟨t, ht⟩ = (labLevel P.sig).id (R.reg ⟨t, by omega⟩) ∧
      R.bwd ⟨t, ht⟩ = (labLevel P.sig).id (R.reg ⟨t + 1, by omega⟩)
  · exact Or.inl hu
  right
  have huf : UF (labLevel P.sig) 1 (cospanZ R t ht) := by
    refine ⟨fun _ => trivial, fun _ => trivial, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact hu
  have hself := nf_of_uf hL 1 (cospanZ_ok hR t ht) huf
  rw [hself] at hnf
  rcases refSide_succ_inv (m := 0) hG with ⟨G₁, -, rfl⟩ | ⟨cg, hcg, hd⟩
  · exfalso
    have := congrArg Zigzag.len (hnf.trans (nf_identity 0 G₁))
    simp [cospanZ, Zigzag.identity] at this
  · obtain ⟨-, G', hd', hG'⟩ := hC _ _ _ hcg
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact ⟨cg, hcg, by rw [hd, hnf, hG']; rfl⟩

/-- A checked 0-rewrite decoding to an identity is the identity. -/
theorem dec0M_id {sig : Signature} {r : Rew0} {a b : Cell0} (h : (ops0 sig).checkR r a = .ok b)
    (hd : dec0M a r = some ((labLevel sig).id a)) : r = .id := by
  rcases checkR0_cases h with ⟨rfl, -⟩ | ⟨l, rfl, hdim⟩
  · rfl
  · simp only [dec0M, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨-, -, rfl⟩ := hd
    omega

/-- **Cospans of a checked typed 1-diagram are words**: a weak unit, or the unique cospan of
the atomic 1-cone of its generator, with positively oriented cells. -/
theorem word1 (hL : LabelLawful P.sig) (hN : ConesNondeg P) (hC : ConesNormal P) {r : DiagN Cell0 Rew0}
    (hr : Diag.check (n := 1) P.sig r = .ok ()) (ht : LocalTyped P 1 r) {c : Cospan Rew0}
    (hc : c ∈ r.cospans) :
    c = ⟨.id, .id⟩ ∨ ∃ x y g sp tp, c = ⟨.step x g sp, .step y g tp⟩ ∧ x.ori = .pos ∧
      y.ori = .pos ∧ g.ori = .pos ∧ ∃ e, coneOf P g.gen = some ⟨1, e⟩ ∧
        DiagN.cospans (D := Cell0) (R := Rew0) e = [c] := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨R, hRd, hRok⟩ := decD_sound hL 1 hr
  have hT := (localTyped_iff_D P 1 hRd).mp ht
  obtain ⟨sl, hsl, hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops P.sig 0)
    (L := LL P.sig 0) (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2)
    (d := r) hRd
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 0) (fwdSound_ops P.sig 0) hr
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨t, htl, rfl⟩ := List.getElem_of_mem hc
  have ht' : t < R.len := hk ▸ htl
  have eR : ∀ i (hi : i < R.len + 1), sl.getD (2 * i) default = R.reg ⟨i, hi⟩ := fun i hi =>
    Option.some.inj (hreg ⟨i, hi⟩)
  have eS : sl.getD (2 * t + 1) default = R.sing ⟨t, ht'⟩ := Option.some.inj (hsing ⟨t, ht'⟩)
  have hF : dec0M (R.reg ⟨t, by omega⟩) r.cospans[t].fwd =
      some (R.fwd ⟨t, ht'⟩) := by rw [← eR]; exact hfwd ⟨t, ht'⟩
  have hB : dec0M (R.reg ⟨t + 1, by omega⟩) r.cospans[t].bwd =
      some (R.bwd ⟨t, ht'⟩) := by rw [← eR]; exact hbwd ⟨t, ht'⟩
  have cF := hok.fwd_ok t htl
  have cB := hok.bwd_ok t htl
  rw [eR t (by omega), eS] at cF
  rw [eR (t + 1) (by omega), eS] at cB
  change (ops0 P.sig).checkR _ _ = _ at cF cB
  obtain ⟨hpos, hcase⟩ := word1D hL hC hRok hT t ht'
  rcases hcase with ⟨hu1, hu2⟩ | ⟨e, he, hde⟩
  · left
    rw [hu1] at hF
    rw [hu2] at hB
    have e1 := dec0M_id cF hF
    have e2 := dec0M_id cB hB
    rw [show r.cospans[t] = ⟨r.cospans[t].fwd, r.cospans[t].bwd⟩ from rfl]
    simp only [Cospan.mk.injEq]
    exact ⟨e1, e2⟩
  right
  obtain ⟨he1, -⟩ := hC _ _ _ he
  obtain ⟨sle, hsle, hke, hrege, -, hfwde, hbwde⟩ := decZ_some (o := ops P.sig 0)
    (L := LL P.sig 0) (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2)
    (d := e) hde
  obtain ⟨sle', hsle', hoke⟩ := checkD_slices (o := ops P.sig 0) (fwdSound_ops P.sig 0) he1
  rw [hsle] at hsle'
  obtain rfl := Except.ok.inj hsle'
  have hl1 : (DiagN.cospans (D := Cell0) (R := Rew0) e).length = 1 := hke.symm
  have e0 : sle.getD 0 default = R.reg ⟨t, by omega⟩ := Option.some.inj (hrege 0)
  have e2 : sle.getD 2 default = R.reg ⟨t + 1, by omega⟩ := Option.some.inj (hrege 1)
  have hl0 := hke.symm
  have cF' := hoke.fwd_ok 0 (by rw [hl0]; exact Nat.one_pos)
  have cB' := hoke.bwd_ok 0 (by rw [hl0]; exact Nat.one_pos)
  have hF' := hfwde ⟨0, by simp [cospanZ]⟩
  have hB' := hbwde ⟨0, by simp [cospanZ]⟩
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at cF' cB' hF' hB'
  rw [e0] at cF' hF'
  rw [e2] at cB' hB'
  change (ops0 P.sig).checkR _ _ = _ at cF' cB'
  have eqF := dec0M_inj cF cF' (hF.trans hF'.symm)
  have eqB := dec0M_inj cB cB' (hB.trans hB'.symm)
  have hcs : DiagN.cospans (D := Cell0) (R := Rew0) e = [r.cospans[t]] := by
    match hm : DiagN.cospans (D := Cell0) (R := Rew0) e, hl1 with
    | [c'], _ =>
      simp only [hm] at eqF eqB
      rw [List.cons.injEq]
      refine ⟨?_, rfl⟩
      obtain ⟨f', b'⟩ := c'
      exact (congrArg₂ Cospan.mk eqF eqB).symm
  have hg1 := coneOf_dim he
  have hx := reg1_typed hN hT t (by omega)
  have hy := reg1_typed hN hT (t + 1) (by omega)
  rcases checkR0_cases cF with ⟨hf0, hfe⟩ | ⟨sp, hsp, -⟩
  · exfalso; rw [← hfe] at hx; omega
  rcases checkR0_cases cB with ⟨hb0, hbe⟩ | ⟨tp, htp, -⟩
  · exfalso; rw [← hbe] at hy; omega
  refine ⟨_, _, _, sp, tp, ?_, hx.1, hy.1, hpos, e, he, hcs⟩
  rw [← hsp, ← htp]
  rfl

/-- **Regular slices of a checked typed 2-diagram are words**: every cospan of every regular
slice is a weak unit, or the unique cospan of the atomic 1-cone of its generator, with
positively oriented cells. -/
theorem slice_word (hL : LabelLawful P.sig) (hN : ConesNondeg P) (hC : ConesNormal P)
    {d : Diag 2} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d) {sl : List (Diag 1)}
    (hsl : d.slices P.sig = .ok sl) {i : Nat} {r : Diag 1} (hr : sl[2 * i]? = some r)
    {c : Cospan Rew0} (hc : c ∈ (show DiagN Cell0 Rew0 from r).cospans) :
    c = ⟨.id, .id⟩ ∨ ∃ x y g sp tp, c = ⟨.step x g sp, .step y g tp⟩ ∧ x.ori = .pos ∧
      y.ori = .pos ∧ g.ori = .pos ∧ ∃ e, coneOf P g.gen = some ⟨1, e⟩ ∧
        (show DiagN Cell0 Rew0 from e).cospans = [c] := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  obtain ⟨D, hD, -⟩ := decD_sound hL 2 hd
  have hT := (localTyped_iff_D P 2 hD).mp ht
  obtain ⟨sl', hsl', hk, hreg, -⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
    (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from d)) hD
  change slicesAux (ops P.sig 1) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hlen := (slicesAux_spec hsl).1
  have hi2 : 2 * i < sl.length := by
    rcases h : sl[2 * i]? with _ | _
    · rw [h] at hr; cases hr
    · exact (List.getElem?_eq_some_iff.mp h).1
  have hk' : D.len = (show DiagN (Diag 1) (Rew 1) from d).cospans.length := hk
  have hi : i < D.len + 1 := by
    have : D.len = d.cospans.length := hk'
    omega
  have hget : sl.getD (2 * i) default = r := by
    rw [getD_eq_getElem hi2]
    exact Option.some.inj ((List.getElem?_eq_getElem hi2).symm.trans hr)
  have hdec : decD P.sig 1 r = some (D.reg ⟨i, hi⟩) := by rw [← hget]; exact hreg ⟨i, hi⟩
  have ht1 := (localTyped_iff_D P 1 hdec).mpr (localTypedD_reg hN hT ⟨i, hi⟩)
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  rw [hsl] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hrc := hok.reg_ok i (by rw [← hk]; omega)
  rw [hget] at hrc
  exact word1 hL hN hC hrc ht1 hc

end Diagram.Typing
