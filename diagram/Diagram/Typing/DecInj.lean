module

public import Diagram.Typing.DecComp

/-!
# Diagram.Typing.DecInj — decoding is injective on checked codes

* `DecInjO`, `DecInjM`: checked diagrams, and checked rewrites out of one diagram, with the
  same decoding are equal.
* `segs_unique`: the segments of a checked rewrite are determined by its singular map and its
  singular witnesses. A `keep` and a cone of width one with an identity witness would agree on
  both, but `checkCone` rejects identity cones; cone sources come from the domain, targets
  from the codomain, and regular witnesses are recomputed from the cone equations
  (`chain_reg_unique`).
* `decInjO_succOps`, `decInjM_succOps`: one level up.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Theory.Normalize.Relative

section Defs

variable {D R : Type} (o : LevelOps D R) (L : Level) (dO : D → Option L.Obj)
  (dM : D → R → Option L.Mor)

/-- Checked diagrams with the same decoding are equal. -/
def DecInjO : Prop :=
  ∀ a b X, o.checkD a = .ok () → o.checkD b = .ok () → dO a = some X → dO b = some X → a = b

/-- Checked rewrites out of one diagram with the same decoding are equal. -/
def DecInjM : Prop :=
  ∀ a r₁ r₂ b₁ b₂ F, o.checkD a = .ok () → o.checkR r₁ a = .ok b₁ → o.checkR r₂ a = .ok b₂ →
    dM a r₁ = some F → dM a r₂ = some F → r₁ = r₂

/-- The identity rewrite is checked. -/
def IdOK : Prop := ∀ a, o.checkD a = .ok () → o.checkR o.idR a = .ok a

end Defs

section Unique

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

theorem replicate_append_inj {t : Nat} : ∀ (a b : Nat) (A B : List Nat),
    (∀ x ∈ A, t < x) → (∀ x ∈ B, t < x) →
    List.replicate a t ++ A = List.replicate b t ++ B → a = b ∧ A = B
  | 0, 0, A, B, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, 0, A, B, _, hB, h => by
    simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
    have := hB t (by rw [← h]; simp)
    omega
  | 0, b + 1, A, B, hA, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
    have := hA t (by rw [h]; simp)
    omega
  | a + 1, b + 1, A, B, hA, hB, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e1, e2⟩ := replicate_append_inj a b A B hA hB h
    exact ⟨by omega, e2⟩

theorem segMap_gt {t x : Nat} {s : List (Seg R)} (h : x ∈ segMap (t + 1) s) : t < x := by
  have := (mem_segMap h).1; omega

/-- The regular witnesses of a chain are determined by its source, its singular witnesses
and its first regular witness. -/
theorem chain_reg_unique {sl : List D} {ts ts' : D} :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs rs' : List R}, Chain o sl ts q cs ss rs →
      Chain o sl ts' q cs ss rs' → rs.head? = rs'.head? → rs = rs' := by
  intro q cs ss rs rs' h1
  induction h1 generalizing rs' with
  | nil q ρ _ _ =>
    intro h2 hh
    cases h2 with
    | nil _ ρ' _ _ => simpa using hh
  | cons q c cs s ss ρ ρ' rest _ _ _ e1 e2 _ ih =>
    intro h2 _
    cases h2 with
    | cons _ _ _ _ _ σ σ' rest' _ _ _ f1 f2 h2' =>
      have a1 : ρ = σ := Except.ok.inj (e1.symm.trans f1)
      have a2 : ρ' = σ' := Except.ok.inj (e2.symm.trans f2)
      subst a1 a2
      have := ih h2' rfl
      simp only [List.cons.injEq] at this
      rw [this.2]

/-- A width-one cone whose source is its target and whose witness is the identity is an
identity cone, which `checkCone` rejects. -/
theorem not_keep_cone {sl : List D} {dcs : List (Cospan R)} {p : Nat} {b : ConeBody R}
    (hc : dcs[p]? = some b.target) (e2 : (dcs.drop p).take b.source.length = b.source)
    (e3 : checkCone o sl ⟨p, b⟩ = .ok ()) (hw : b.source.length = 1) (hs : b.sing = [o.idR]) :
    False := by
  obtain ⟨hid, -⟩ := checkCone_iff.mp e3
  have hsrc : b.source = [b.target] := by
    rw [← e2, hw]
    obtain ⟨hp, ep⟩ := Diagram.Internal.getElem_of_getElem? hc
    rw [List.drop_eq_getElem_cons hp, ep]; rfl
  simp [isIdentityBody, isIdBody, hsrc, hs] at hid

theorem checkCone_sing_length {sl : List D} {p : Nat} {b : ConeBody R}
    (e3 : checkCone o sl ⟨p, b⟩ = .ok ()) : b.sing.length = b.source.length := by
  obtain ⟨-, ts, -, -, -, -, ch⟩ := checkCone_iff.mp e3
  exact ch.lengths.1

/-- **The segments of a checked rewrite are determined** by its singular map and its
singular witnesses. -/
theorem segs_unique {sl : List D} {dcs : List (Cospan R)} {p : Nat} {fs₁ : List (Seg R)}
    {E₁ : List (Cospan R)} (h₁ : SegsOK o sl dcs p fs₁ E₁) :
    ∀ {fs₂ : List (Seg R)} {E₂ : List (Cospan R)}, SegsOK o sl dcs p fs₂ E₂ → E₁ = E₂ →
      ∀ t, segMap t fs₁ = segMap t fs₂ → flatSing o.idR fs₁ = flatSing o.idR fs₂ → fs₁ = fs₂ := by
  induction h₁ with
  | nil p =>
    intro fs₂ E₂ h₂ hE _ _ _
    cases h₂ with
    | nil => rfl
    | keep => simp at hE
    | cone => simp at hE
  | keep p c ss out hc _ ih =>
    intro fs₂ E₂ h₂ hE t hm hw
    cases h₂ with
    | nil => simp at hE
    | keep _ c₂ ss₂ out₂ hc₂ h₂' =>
      simp only [List.cons.injEq] at hE
      simp only [segMap, Seg.width, List.replicate_one, List.singleton_append, List.cons.injEq,
        true_and] at hm
      simp only [flatSing, Seg.sings, List.singleton_append, List.cons.injEq, true_and] at hw
      rw [ih h₂' hE.2 (t + 1) hm hw]
    | cone _ b ss₂ out₂ e1 e2 e3 h₂' =>
      simp only [List.cons.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      simp only [segMap, Seg.width] at hm
      obtain ⟨hw1, -⟩ := replicate_append_inj 1 _ _ _ (fun _ h => segMap_gt h)
        (fun _ h => segMap_gt h) hm
      have hl := checkCone_sing_length e3
      simp only [flatSing, Seg.sings] at hw
      have := (List.append_inj hw (by rw [hl, ← hw1]; rfl)).1
      exact (not_keep_cone hc e2 e3 hw1.symm this.symm).elim
  | cone p b ss out e1 e2 e3 _ ih =>
    intro fs₂ E₂ h₂ hE t hm hw
    cases h₂ with
    | nil => simp at hE
    | keep _ c₂ ss₂ out₂ hc₂ h₂' =>
      simp only [List.cons.injEq] at hE
      obtain ⟨hct, -⟩ := hE
      rw [← hct] at hc₂
      simp only [segMap, Seg.width] at hm
      obtain ⟨hw1, -⟩ := replicate_append_inj _ 1 _ _ (fun _ h => segMap_gt h)
        (fun _ h => segMap_gt h) hm
      have hl := checkCone_sing_length e3
      simp only [flatSing, Seg.sings] at hw
      have := (List.append_inj hw (by rw [hl, hw1]; rfl)).1
      exact (not_keep_cone hc₂ e2 e3 hw1 this).elim
    | cone _ b₂ ss₂ out₂ f1 f2 f3 h₂' =>
      simp only [List.cons.injEq] at hE
      obtain ⟨ht, hout⟩ := hE
      simp only [segMap, Seg.width] at hm
      obtain ⟨hwid, hm'⟩ := replicate_append_inj _ _ _ _ (fun _ h => segMap_gt h)
        (fun _ h => segMap_gt h) hm
      have hl := checkCone_sing_length e3
      have hl₂ := checkCone_sing_length f3
      simp only [flatSing, Seg.sings] at hw
      obtain ⟨hsing, hw'⟩ := List.append_inj hw (by rw [hl, hl₂, hwid])
      have hsrc : b.source = b₂.source := by rw [← e2, ← f2, hwid]
      obtain ⟨-, ts, -, -, hhd, -, ch⟩ := checkCone_iff.mp e3
      obtain ⟨-, ts₂, -, -, hhd₂, -, ch₂⟩ := checkCone_iff.mp f3
      simp only at ch ch₂ hhd hhd₂
      rw [hsrc, hsing] at ch
      have hreg := chain_reg_unique ch ch₂ (by rw [hhd, hhd₂, ht])
      have hb : b = b₂ := by
        obtain ⟨s₁, t₁, r₁, g₁⟩ := b
        obtain ⟨s₂, t₂, r₂, g₂⟩ := b₂
        simp only at hsrc ht hsing hreg
        subst hsrc ht hsing hreg
        rfl
      subst hb
      rw [ih h₂' hout (t + 1) hm' hw']

end Unique

/-! ## One level up -/

section Succ

variable {D R : Type} [Inhabited D] {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

omit [Inhabited D] in
theorem checkR_splice {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).checkR cones d = .ok d') : spliceFwd o 0 cones d.cospans = .ok d'.cospans := by
  change (do
    let sl ← slicesAux o d.source d.cospans
    let cs ← spliceFwd o 0 cones d.cospans
    checkCones o sl 0 cones
    pure { d with cospans := cs }) = Except.ok d' at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [hcs, ← h]

/-- The identity is checked one level up. -/
theorem idOK_succOps (hf : FwdSound o) : IdOK (succOps o) := by
  intro d hd
  obtain ⟨sl, hsl, -⟩ := sliceOK_of_checkD hf hd
  change (do
    let sl ← slicesAux o d.source d.cospans
    let cs ← spliceFwd o 0 [] d.cospans
    checkCones o sl 0 []
    pure { d with cospans := cs }) = Except.ok d
  simp [hsl, spliceFwd, checkCones, bind, Except.bind, pure, Except.pure]

/-- **Decoding of diagrams is injective, one level up.** -/
theorem decInjO_succOps (hf : FwdSound o) (hio : DecInjO o L dO) (him : DecInjM o L dM) :
    DecInjO (succOps o) L.zz (decZ o L dO dM) := by
  intro d₁ d₂ X h₁ h₂ e₁ e₂
  obtain ⟨sl₁, hsl₁, hk₁, hr₁, -, hf₁, hb₁⟩ := decZ_some e₁
  obtain ⟨sl₂, hsl₂, hk₂, hr₂, -, hf₂, hb₂⟩ := decZ_some e₂
  obtain ⟨sl₃, hsl₃, ok₁⟩ := sliceOK_of_checkD hf h₁
  rw [hsl₁] at hsl₃; obtain rfl := Except.ok.inj hsl₃
  obtain ⟨sl₄, hsl₄, ok₂⟩ := sliceOK_of_checkD hf h₂
  rw [hsl₂] at hsl₄; obtain rfl := Except.ok.inj hsl₄
  have hreg : ∀ i, i ≤ X.len → sl₁.getD (2 * i) default = sl₂.getD (2 * i) default :=
    fun i hi => hio _ _ _ (ok₁.reg_ok i (by omega)) (ok₂.reg_ok i (by omega))
      (hr₁ ⟨i, by omega⟩) (hr₂ ⟨i, by omega⟩)
  have hsrc : d₁.source = d₂.source := by
    rw [← slicesAux_head hsl₁, ← slicesAux_head hsl₂]; simpa using hreg 0 (Nat.zero_le _)
  have hcs : d₁.cospans = d₂.cospans := by
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have hi : i < X.len := by omega
    have r0 := hreg i (by omega)
    have r1 := hreg (i + 1) (by omega)
    have ef : d₁.cospans[i].fwd = d₂.cospans[i].fwd := by
      have a := hf₁ ⟨i, hi⟩
      have b := hf₂ ⟨i, hi⟩
      have c := ok₁.fwd_ok i h1
      simp only at a b
      rw [r0] at a c
      exact him _ _ _ _ _ _ (ok₂.reg_ok i (by omega)) c (ok₂.fwd_ok i h2) a b
    have eb : d₁.cospans[i].bwd = d₂.cospans[i].bwd := by
      have a := hb₁ ⟨i, hi⟩
      have b := hb₂ ⟨i, hi⟩
      have c := ok₁.bwd_ok i h1
      simp only at a b
      rw [r1] at a c
      exact him _ _ _ _ _ _ (ok₂.reg_ok (i + 1) (by omega)) c (ok₂.bwd_ok i h2) a b
    have key : ∀ c₁ c₂ : Cospan R, c₁.fwd = c₂.fwd → c₁.bwd = c₂.bwd → c₁ = c₂ := by
      rintro ⟨⟩ ⟨⟩ h1 h2; simp_all
    exact key _ _ ef eb
  obtain ⟨s₁, c₁⟩ := d₁
  obtain ⟨s₂, c₂⟩ := d₂
  simp only at hsrc hcs
  rw [hsrc, hcs]

theorem length_flatSing (idR : R) : ∀ (fs : List (Seg R)),
    (∀ s ∈ fs, (s.sings idR).length = s.width) → (flatSing idR fs).length = segsWidth fs
  | [], _ => rfl
  | s :: ss, hw => by
    simp only [flatSing, List.length_append, segsWidth, hw s (by simp),
      length_flatSing idR ss (fun s' h => hw s' (by simp [h]))]

/-- The singular witnesses of a checked rewrite are checked. -/
theorem flatSing_checked (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o) (hid : IdOK o)
    {sld sle : List D} {dcs ecs : List (Cospan R)} (hsd : SlSpec o sld dcs)
    (hse : SlSpec o sle ecs) (hok : SliceOK o sld dcs) {fs : List (Seg R)}
    (hF : SegsOK o sld dcs 0 fs ecs) (h0 : sle.getD 0 default = sld.getD 0 default)
    (hwf : segsWidth fs = dcs.length) :
    ∀ j, j < segsWidth fs → ∃ b,
      o.checkR ((flatSing o.idR fs).getD j o.idR) (sld.getD (2 * j + 1) default) = .ok b := by
  intro j hj
  obtain ⟨i, u, hi, hu, rfl⟩ := seg_block fs j hj
  rw [List.getD_eq_getElem?_getD, flatSing_at o.idR fs (segsOK_sings hF) i u hi hu]
  have hw := segsOK_wit hf hb hsd hse hF h0 i hi u hu
  cases hs : fs[i] with
  | keep =>
    obtain ⟨rfl, -⟩ := hw.1 hs
    exact ⟨_, hid _ (sliceOK_sing hcod hok (by omega))⟩
  | cone b =>
    obtain ⟨s, hs', hc⟩ := hw.2 b hs
    simp only [Seg.sings, hs', Option.getD_some]
    exact ⟨_, hc⟩

/-- **Decoding of rewrites is injective, one level up.** -/
theorem decInjM_succOps (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o)
    (hio : DecInjO o L dO) (him : DecInjM o L dM) (hid : IdOK o) :
    DecInjM (succOps o) L.zz (decZM o L dO dM) := by
  intro d r₁ r₂ e₁ e₂ F hd hc₁ hc₂ hF₁ hF₂
  obtain ⟨sl, fs₁, hsl, hfs₁, hS₁, he₁⟩ := checkR_segsOK hc₁
  obtain ⟨sl', fs₂, hsl', hfs₂, hS₂, he₂⟩ := checkR_segsOK hc₂
  rw [hsl] at hsl'; obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl₁, cs₁, bs₁, hsl₁, hsp₁, hbs₁, hX₁, hY₁, hm₁, -, hsc₁, -⟩ := decZM_some hF₁
  obtain ⟨sl₂, cs₂, bs₂, hsl₂, hsp₂, hbs₂, -, hY₂, hm₂, -, hsc₂, -⟩ := decZM_some hF₂
  rw [hsl] at hsl₁ hsl₂; obtain rfl := Except.ok.inj hsl₁; obtain rfl := Except.ok.inj hsl₂
  rw [checkR_splice hc₁] at hsp₁; obtain rfl := Except.ok.inj hsp₁
  rw [checkR_splice hc₂] at hsp₂; obtain rfl := Except.ok.inj hsp₂
  -- the codomains agree
  have hd₁ := codOK_succOps hf hb _ _ _ hd hc₁
  have hd₂ := codOK_succOps hf hb _ _ _ hd hc₂
  have hee : e₁ = e₂ := decInjO_succOps hf hio him _ _ _ hd₁ hd₂
    (by rw [he₁]; exact hY₁) (by rw [he₂]; exact hY₂)
  subst hee
  -- the singular maps agree
  obtain ⟨sl₃, hsl₃, hk, -, -, -, -⟩ := decZ_some hX₁
  rw [hsl] at hsl₃; obtain rfl := Except.ok.inj hsl₃
  have hw₁ := segsOf_width hfs₁
  have hw₂ := segsOf_width hfs₂
  have eb₁ : bs₁ = expandSegs o.idR d.cospans fs₁ := by
    simp only [sparseToDense, hfs₁, Option.map_some, Option.some.injEq] at hbs₁; exact hbs₁.symm
  have eb₂ : bs₂ = expandSegs o.idR d.cospans fs₂ := by
    simp only [sparseToDense, hfs₂, Option.map_some, Option.some.injEq] at hbs₂; exact hbs₂.symm
  have hbm₁ := (bodiesMap_expandSegs o.idR 0 d.cospans fs₁ (by omega)).1
  have hbm₂ := (bodiesMap_expandSegs o.idR 0 d.cospans fs₂ (by omega)).1
  have hmap : segMap 0 fs₁ = segMap 0 fs₂ := by
    apply List.ext_getElem? 
    intro n
    by_cases hn : n < F.dom.len
    · have a := hm₁ ⟨n, hn⟩
      have b := hm₂ ⟨n, hn⟩
      rw [eb₁, hbm₁] at a
      rw [eb₂, hbm₂] at b
      rw [a, b]
    · rw [List.getElem?_eq_none (by rw [length_segMap]; omega),
        List.getElem?_eq_none (by rw [length_segMap]; omega)]
  -- the singular witnesses agree
  obtain ⟨sle, hsle, -⟩ := sliceOK_of_checkD hf hd₁
  have hok' : SliceOK o sl d.cospans := by
    obtain ⟨sl₅, hsl₅, hok⟩ := sliceOK_of_checkD hf hd
    rw [hsl] at hsl₅; obtain rfl := Except.ok.inj hsl₅; exact hok
  have hes : e₁.source = d.source := by rw [he₁]
  have h0 : sle.getD 0 default = sl.getD 0 default := by
    rw [slicesAux_head hsl, slicesAux_head hsle, hes]
  have hsd := slicesAux_spec hsl
  have hse := slicesAux_spec hsle
  have hc₁' := flatSing_checked hf hb hcod hid hsd hse hok' hS₁ h0 (by omega)
  have hc₂' := flatSing_checked hf hb hcod hid hsd hse hok' hS₂ h0 (by omega)
  have hl₁ := length_flatSing o.idR fs₁ (segsOK_sings hS₁)
  have hl₂ := length_flatSing o.idR fs₂ (segsOK_sings hS₂)
  have hflat : flatSing o.idR fs₁ = flatSing o.idR fs₂ := by
    apply List.ext_getElem (by omega)
    intro n h1 h2
    have hn : n < F.dom.len := by omega
    have a := hsc₁ ⟨n, hn⟩
    have b := hsc₂ ⟨n, hn⟩
    rw [eb₁, flatMap_sing_expandSegs _ _ _ (by omega)] at a
    rw [eb₂, flatMap_sing_expandSegs _ _ _ (by omega)] at b
    simp only at a b
    obtain ⟨_, k₁⟩ := hc₁' n (by omega)
    obtain ⟨_, k₂⟩ := hc₂' n (by omega)
    have := him _ _ _ _ _ _ (sliceOK_sing hcod hok' (by omega)) k₁ k₂ a b
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this
  have hfs := segs_unique hS₁ hS₂ rfl 0 hmap hflat
  subst hfs
  rw [← conesOf_segsOf hfs₁, ← conesOf_segsOf hfs₂]

end Succ

/-! ## Level zero -/

section Zero

variable (sig : Signature)

theorem idOK0 : IdOK (ops0 sig) := fun _ _ => rfl

theorem decInjO0 : DecInjO (ops0 sig) (labLevel sig) (fun c => some c) := by
  intro a b X _ _ h₁ h₂
  simp only [Option.some.injEq] at h₁ h₂
  rw [h₁, h₂]

theorem decInjM0 : DecInjM (ops0 sig) (labLevel sig) dec0M := by
  intro a r₁ r₂ b₁ b₂ F _ hc₁ hc₂ h₁ h₂
  have hstep : ∀ {x y : Cell0} {l : Option FrameLabel} {b : Cell0},
      (ops0 sig).checkR (.step x y l) a = .ok b → x ≠ y := by
    intro x y l b h
    have hy := step_cod sig h
    subst hy
    obtain ⟨-, -, -, hdim, -⟩ := checkR_step_iff.mp h
    intro e; subst e; omega
  cases r₁ with
  | id =>
    cases r₂ with
    | id => rfl
    | step x y l =>
      have hne := hstep hc₂
      simp only [dec0M, Option.some.injEq] at h₁ h₂
      rw [← h₂] at h₁
      simp only [Prod.mk.injEq] at h₁
      exact absurd (h₁.1.symm.trans h₁.2.2) hne
  | step x y l =>
    cases r₂ with
    | id =>
      have hne := hstep hc₁
      simp only [dec0M, Option.some.injEq] at h₁ h₂
      rw [← h₂] at h₁
      simp only [Prod.mk.injEq] at h₁
      exact absurd (h₁.1.trans h₁.2.2.symm) hne
    | step x' y' l' =>
      simp only [dec0M, Option.some.injEq] at h₁ h₂
      rw [← h₂] at h₁
      simp only [Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl, rfl⟩ := h₁
      rfl

end Zero

end Diagram.Typing
