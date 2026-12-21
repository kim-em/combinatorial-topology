module

public import Diagram.Typing.ConeCode

/-!
# Diagram.Typing.ConeAtomic — cone recognition in typed 2-diagrams

For a checked, locally typed 2-diagram `d` without weak units in its slices, over a
presentation whose atomic cones are their own normal forms (`ConesNormal`) and not
degenerate (`ConesNondeg`): every cone `k` of a forward leg is the forward cone of the atomic
cone `a` of its generator, the backward leg has the matching cone `kb` at the same index, and
`a` is exactly the one-cospan diagram `⟨[k], [kb]⟩` over `k`'s source (`cone_atomic`).

The proof: the restricted neighbourhood of the point at `k`'s target is the one-cospan diagram
of the pullbacks of the two legs (`nbRes2_sing`). It is unit-free, so it is its own normal form
(`nf_of_uf`); so is the atomic cone, so the two are equal. Decoding is injective on checked
codes, so `a`'s legs are `[k]` and `[kb]` (`cone_win_code`). The forward and backward segments
of each cospan have their cones at the same positions (`segs_align`), so `kb` has index `q`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Cones of a segment list, by index -/

section Index

variable {R : Type}

/-- The number of cones in a segment list. -/
def nCones : List (Seg R) → Nat
  | [] => 0
  | .keep :: s => nCones s
  | .cone _ :: s => nCones s + 1

theorem conesOf_getElem? : ∀ (p : Nat) (fs : List (Seg R)) (q : Nat) (k : Cone R),
    (conesOf p fs)[q]? = some k ↔ ∃ t, ∃ ht : t < fs.length, fs[t] = .cone k.body ∧
      k.index = p + segStart fs t ∧ nCones (fs.take t) = q
  | p, [], q, k => by simp [conesOf]
  | p, .keep :: fs, q, k => by
    rw [show conesOf p (.keep :: fs) = conesOf (p + 1) fs from rfl, conesOf_getElem? (p + 1) fs q k]
    constructor
    · rintro ⟨t, ht, h1, h2, h3⟩
      refine ⟨t + 1, by simpa using ht, by simpa using h1, ?_, by simpa [nCones] using h3⟩
      simp only [segStart, List.take_succ_cons, segsWidth, Seg.width] at h2 ⊢
      omega
    · rintro ⟨t, ht, h1, h2, h3⟩
      cases t with
      | zero => simp at h1
      | succ t =>
        refine ⟨t, by simpa using ht, by simpa using h1, ?_, by simpa [nCones] using h3⟩
        simp only [segStart, List.take_succ_cons, segsWidth, Seg.width] at h2 ⊢
        omega
  | p, .cone b :: fs, q, k => by
    rw [show conesOf p (.cone b :: fs) = ⟨p, b⟩ :: conesOf (p + b.source.length) fs from rfl]
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, by simp, rfl, by simp [segStart, segsWidth], by simp [nCones]⟩
      · rintro ⟨t, ht, h1, h2, h3⟩
        cases t with
        | zero =>
          simp only [List.getElem_cons_zero, Seg.cone.injEq] at h1
          obtain ⟨i, bb⟩ := k
          simp only at h1 h2
          subst h1
          simp [segStart, segsWidth] at h2
          rw [h2]
        | succ t => simp [nCones] at h3
    | succ q =>
      rw [List.getElem?_cons_succ, conesOf_getElem? (p + b.source.length) fs q k]
      constructor
      · rintro ⟨t, ht, h1, h2, h3⟩
        refine ⟨t + 1, by simpa using ht, by simpa using h1, ?_, by simpa [nCones] using h3⟩
        simp only [segStart, List.take_succ_cons, segsWidth, Seg.width] at h2 ⊢
        omega
      · rintro ⟨t, ht, h1, h2, h3⟩
        cases t with
        | zero => simp [nCones] at h3
        | succ t =>
          refine ⟨t, by simpa using ht, by simpa using h1, ?_, by simpa [nCones] using h3⟩
          simp only [segStart, List.take_succ_cons, segsWidth, Seg.width] at h2 ⊢
          omega

/-- Two segment lists with cones at the same positions have the same number of cones before
each position. -/
theorem nCones_take_eq : ∀ (fs gs : List (Seg R)), fs.length = gs.length →
    (∀ t (h₁ : t < fs.length) (h₂ : t < gs.length), (fs[t] = .keep ↔ gs[t] = .keep)) →
    ∀ t, nCones (fs.take t) = nCones (gs.take t)
  | [], [], _, _, t => by simp [nCones]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | f :: fs, g :: gs, h, ha, t => by
    cases t with
    | zero => simp [nCones]
    | succ t =>
      have ih := nCones_take_eq fs gs (by simpa using h)
        (fun t h₁ h₂ => ha (t + 1) (by simpa using h₁) (by simpa using h₂)) t
      have h0 := ha 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      cases f <;> cases g <;> simp_all [nCones]

end Index

/-! ## Chains read only their own slices -/

section Chain

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

theorem chain_sing_ok {sl : List D} {ts : D} {q : Nat} {cs : List (Cospan R)} {ss rs : List R}
    (h : Chain o sl ts q cs ss rs) :
    ∀ u (hu : u < ss.length), o.checkR ss[u] (sl.getD (2 * (q + u) + 1) default) = .ok ts := by
  induction h with
  | nil => intro u hu; simp at hu
  | cons q c cs s ss ρ ρ' rest _ _ h3 _ _ _ ih =>
    intro u hu
    cases u with
    | zero => simpa using h3
    | succ u =>
      have := ih u (by simpa using hu)
      rw [show q + 1 + u = q + (u + 1) by omega] at this
      simpa using this

theorem chain_down {sl sl' : List D} {ts : D} {k : Nat}
    (hag : ∀ i, i < sl'.length → sl'.getD i default = sl.getD (i + 2 * k) default) :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs : List R}, Chain o sl ts (q + k) cs ss rs →
      2 * (q + cs.length) < sl'.length → Chain o sl' ts q cs ss rs := by
  intro q cs ss rs h hl
  generalize hq : q + k = q' at h
  induction h generalizing q with
  | nil q' ρ _ h2 =>
    subst hq
    refine .nil _ _ (by simpa using hl) ?_
    rw [hag _ (by simpa using hl), show 2 * q + 2 * k = 2 * (q + k) by omega]; exact h2
  | cons q' c cs s ss ρ ρ' rest _ h2 h3 h4 h5 _ ih =>
    subst hq
    simp only [List.length_cons] at hl
    have e0 : sl'.getD (2 * q) default = sl.getD (2 * (q + k)) default := by
      rw [hag _ (by omega)]; congr 1; omega
    have e1 : sl'.getD (2 * q + 1) default = sl.getD (2 * (q + k) + 1) default := by
      rw [hag _ (by omega)]; congr 1; omega
    have e2 : sl'.getD (2 * (q + 1)) default = sl.getD (2 * (q + k + 1)) default := by
      rw [hag _ (by omega)]; congr 1; omega
    refine .cons _ c cs s ss ρ ρ' rest (by omega) (by rw [e0]; exact h2) (by rw [e1]; exact h3)
      (by rw [e0]; exact h4) (by rw [e2]; exact h5) (ih (by omega) (by omega))

/-- A checked cone stays checked against the window of slices it reads. -/
theorem checkCone_down {sl sl' : List D} {k : Nat} {b : ConeBody R}
    (hag : ∀ i, i < sl'.length → sl'.getD i default = sl.getD (i + 2 * k) default)
    (hl : 2 * b.source.length < sl'.length) (h : checkCone o sl ⟨k, b⟩ = .ok ()) :
    checkCone o sl' ⟨0, b⟩ = .ok () := by
  obtain ⟨hid, ts, h1, h2, h3, h4, h5⟩ := checkCone_iff.mp h
  refine checkCone_iff.mpr ⟨hid, ts, ?_, ?_, h3, h4, chain_down hag (by simpa using h5) (by simpa using hl)⟩
  · show o.checkR _ (sl'.getD (2 * 0) default) = _
    rw [hag _ (by omega)]; simpa using h1
  · show o.checkR _ (sl'.getD (2 * (0 + b.source.length)) default) = _
    rw [hag _ (by omega)]
    simp only [Nat.zero_add]
    rw [show 2 * b.source.length + 2 * k = 2 * (k + b.source.length) by omega]
    exact h2

omit [Inhabited D] in
theorem spliceFwd_one (o : LevelOps D R) (b : ConeBody R) :
    spliceFwd o 0 [⟨0, b⟩] b.source = .ok [b.target] := by
  simp [spliceFwd]

end Chain

/-! ## One cone of a checked 1-rewrite, through its window -/

section Window

variable {sig : Signature}

/-- The regular object at a natural-number height, if any. -/
def regAt {L : Level} (Z : Zigzag L) (i : Nat) : Option L.Obj :=
  if h : i < Z.len + 1 then some (Z.reg ⟨i, h⟩) else none

/-- The forward leg at a natural-number height, if any. -/
def fwdAt {L : Level} (Z : Zigzag L) (i : Nat) : Option L.Mor :=
  if h : i < Z.len then some (Z.fwd ⟨i, h⟩) else none

/-- The backward leg at a natural-number height, if any. -/
def bwdAt {L : Level} (Z : Zigzag L) (i : Nat) : Option L.Mor :=
  if h : i < Z.len then some (Z.bwd ⟨i, h⟩) else none

/-- The first singular component of a map, if any. -/
def singC0 {L : Level} (F : ZMap L) : Option L.Mor :=
  if h : 0 < F.dom.len then some (F.singC ⟨0, h⟩) else none

/-- Two checked 1-codes whose decodings have the same cospan at two heights have the same
cospan code there. -/
theorem cospan_eq_dec {r₁ r₂ : DiagN Cell0 Rew0} (h₁ : Diag.check (n := 1) sig r₁ = .ok ())
    (h₂ : Diag.check (n := 1) sig r₂ = .ok ()) {R₁ R₂ : Zigzag (labLevel sig)}
    (hR₁ : decD sig 1 r₁ = some R₁) (hR₂ : decD sig 1 r₂ = some R₂) {i₁ i₂ : Nat}
    (e0 : regAt R₁ i₁ = regAt R₂ i₂) (e1 : regAt R₁ (i₁ + 1) = regAt R₂ (i₂ + 1))
    (ef : fwdAt R₁ i₁ = fwdAt R₂ i₂) (eb : bwdAt R₁ i₁ = bwdAt R₂ i₂) (hi₁ : i₁ < R₁.len)
    (hi₂ : i₂ < R₂.len) : r₁.cospans[i₁]? = r₂.cospans[i₂]? := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨sl₁, hsl₁, hk₁, hreg₁, -, hfwd₁, hbwd₁⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r₁) hR₁
  obtain ⟨sl₂, hsl₂, hk₂, hreg₂, -, hfwd₂, hbwd₂⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r₂) hR₂
  obtain ⟨sl₁', hsl₁', hok₁⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) h₁
  rw [hsl₁] at hsl₁'
  obtain rfl := Except.ok.inj hsl₁'
  obtain ⟨sl₂', hsl₂', hok₂⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) h₂
  rw [hsl₂] at hsl₂'
  obtain rfl := Except.ok.inj hsl₂'
  have l₁ : i₁ < r₁.cospans.length := hk₁ ▸ hi₁
  have l₂ : i₂ < r₂.cospans.length := hk₂ ▸ hi₂
  simp only [regAt, fwdAt, bwdAt, show i₁ < R₁.len + 1 by omega, show i₂ < R₂.len + 1 by omega,
    show i₁ + 1 < R₁.len + 1 by omega, show i₂ + 1 < R₂.len + 1 by omega, hi₁, hi₂, dite_true,
    Option.some.injEq] at e0 e1 ef eb
  have c₁ : sl₁.getD (2 * i₁) default = sl₂.getD (2 * i₂) default :=
    (Option.some.inj (hreg₁ ⟨i₁, by omega⟩)).trans (e0.trans (Option.some.inj (hreg₂ ⟨i₂, by omega⟩)).symm)
  have c₁' : sl₁.getD (2 * (i₁ + 1)) default = sl₂.getD (2 * (i₂ + 1)) default :=
    (Option.some.inj (hreg₁ ⟨i₁ + 1, by omega⟩)).trans
      (e1.trans (Option.some.inj (hreg₂ ⟨i₂ + 1, by omega⟩)).symm)
  have cF₁ := hok₁.fwd_ok i₁ l₁
  have cF₂ := hok₂.fwd_ok i₂ l₂
  have cB₁ := hok₁.bwd_ok i₁ l₁
  have cB₂ := hok₂.bwd_ok i₂ l₂
  have dF₁ := hfwd₁ ⟨i₁, hi₁⟩
  have dF₂ := hfwd₂ ⟨i₂, hi₂⟩
  have dB₁ := hbwd₁ ⟨i₁, hi₁⟩
  have dB₂ := hbwd₂ ⟨i₂, hi₂⟩
  simp only at dF₁ dF₂ dB₁ dB₂
  rw [c₁] at cF₁ dF₁
  rw [c₁'] at cB₁ dB₁
  change (ops0 sig).checkR _ _ = _ at cF₁ cF₂ cB₁ cB₂
  have eF := dec0M_inj cF₁ cF₂ (dF₁.trans (ef ▸ dF₂.symm))
  have eB := dec0M_inj cB₁ cB₂ (dB₁.trans (eb ▸ dB₂.symm))
  rw [List.getElem?_eq_getElem l₁, List.getElem?_eq_getElem l₂, Option.some.injEq]
  show (⟨r₁.cospans[i₁].fwd, r₁.cospans[i₁].bwd⟩ : Cospan Rew0) =
    ⟨r₂.cospans[i₂].fwd, r₂.cospans[i₂].bwd⟩
  exact congrArg₂ Cospan.mk eF eB

theorem regAt_winZ {X : Zigzag (labLevel sig)} {lo n : Nat} {hh : lo + n ≤ X.len} {i : Nat}
    (hi : i ≤ n) : regAt (winZ X lo n hh) i = regAt X (lo + i) := by
  unfold regAt winZ
  simp only [show i < n + 1 by omega, show lo + i < X.len + 1 by omega, dite_true]

theorem fwdAt_winZ {X : Zigzag (labLevel sig)} {lo n : Nat} {hh : lo + n ≤ X.len} {i : Nat}
    (hi : i < n) : fwdAt (winZ X lo n hh) i = fwdAt X (lo + i) := by
  unfold fwdAt winZ
  simp only [show i < n by omega, show lo + i < X.len by omega, dite_true]

theorem bwdAt_winZ {X : Zigzag (labLevel sig)} {lo n : Nat} {hh : lo + n ≤ X.len} {i : Nat}
    (hi : i < n) : bwdAt (winZ X lo n hh) i = bwdAt X (lo + i) := by
  unfold bwdAt winZ
  simp only [show i < n by omega, show lo + i < X.len by omega, dite_true]

/-- **The pullback of a decoded 1-rewrite at one of its cones is not an identity**: an
identity there would make the cone an identity body, which the checker rejects. -/
theorem cone_win_ne_id {r s : DiagN Cell0 Rew0} {cones : List (Cone Rew0)}
    (hr : Diag.check (n := 1) sig r = .ok ()) (hcR : (ops sig 1).checkR cones r = .ok s)
    {f : ZMap (labLevel sig)} (hf : decR sig 1 r cones = some f) {fs : List (Seg Rew0)}
    (hfs : segsOf 0 r.cospans.length cones = some fs) {t : Nat} {b : ConeBody Rew0}
    (ht : fs[t]? = some (.cone b)) {E' : Emb} {g : ZMap (labLevel sig)}
    (hp : pullbackZ (NbOps.base (labLevel sig)) f (.win t (t + 1) [.pt, .pt, .pt]) =
      some (E', g)) : g ≠ ZMap.id g.dom := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  intro hid
  have hs : Diag.check (n := 1) sig s = .ok () := codOK_ops sig 1 _ _ _ hr hcR
  obtain ⟨sl, fs', hsl, hfs', hseg, -, hdr, hds, hlen, -, hreg, -, hsc, -⟩ := decR1_facts hcR hf
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨hcone, hE, htake, hbound⟩ := (segsOK_at hseg t htl).2 b hft
  simp only [Nat.zero_add] at hcone htake hbound
  rw [hid] at hp
  generalize g.dom = X at hp
  obtain ⟨hlo, hhi, ⟨hh1, hX1⟩, ⟨hh2, hX2⟩, -, hS, -⟩ := pullbackZ_base hp
  change X = _ at hX1
  change X = _ at hX2
  have hst : (f.reg ⟨t, hlo⟩).val = segStart fs t := hreg t hlo
  have hst1 : (f.reg ⟨t + 1, hhi⟩).val = segStart fs t + b.source.length := by
    rw [hreg (t + 1) hhi, segStart_succ fs t htl, hft]; rfl
  have hX1len : X.len = 1 := by rw [hX2]; show t + 1 - t = 1; omega
  have hw : b.source.length = 1 := by
    have : X.len = (f.reg ⟨t + 1, hhi⟩).val - (f.reg ⟨t, hlo⟩).val := by rw [hX1]; rfl
    omega
  -- the source cospan is the target cospan
  have e0 : regAt f.dom (f.reg ⟨t, hlo⟩).val = regAt f.cod t := by
    have a := regAt_winZ (X := f.dom) (hh := hh1) (i := 0) (Nat.zero_le _)
    have b' := regAt_winZ (X := f.cod) (hh := hh2) (i := 0) (Nat.zero_le _)
    rw [← hX1, Nat.add_zero] at a
    rw [← hX2, Nat.add_zero] at b'
    rw [← a, ← b']
  have e1 : regAt f.dom ((f.reg ⟨t, hlo⟩).val + 1) = regAt f.cod (t + 1) := by
    have a := regAt_winZ (X := f.dom) (hh := hh1) (i := 1) (by omega)
    have b' := regAt_winZ (X := f.cod) (hh := hh2) (i := 1) (by omega)
    rw [← hX1] at a
    rw [← hX2] at b'
    rw [← a, ← b']
  have ef : fwdAt f.dom (f.reg ⟨t, hlo⟩).val = fwdAt f.cod t := by
    have a := fwdAt_winZ (X := f.dom) (hh := hh1) (i := 0) (by omega)
    have b' := fwdAt_winZ (X := f.cod) (hh := hh2) (i := 0) (by omega)
    rw [← hX1, Nat.add_zero] at a
    rw [← hX2, Nat.add_zero] at b'
    rw [← a, ← b']
  have eb : bwdAt f.dom (f.reg ⟨t, hlo⟩).val = bwdAt f.cod t := by
    have a := bwdAt_winZ (X := f.dom) (hh := hh1) (i := 0) (by omega)
    have b' := bwdAt_winZ (X := f.cod) (hh := hh2) (i := 0) (by omega)
    rw [← hX1, Nat.add_zero] at a
    rw [← hX2, Nat.add_zero] at b'
    rw [← a, ← b']
  have hcs := cospan_eq_dec hr hs hdr hds e0 e1 ef eb (by omega) (by omega)
  rw [hst] at hcs
  replace hcs := hcs.trans hE
  have hw' : List.length (α := Cospan (Rew 0)) b.source = 1 := hw
  have key : ∀ {α : Type} (l : List α) k x, l[k]? = some x → (l.drop k).take 1 = [x] := by
    intro α l k x h
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.drop_eq_getElem_cons hk]
    rfl
  have hsrc : b.source = [b.target] := by
    rw [← htake, hw']
    exact key _ _ _ hcs
  -- the singular witness is the identity
  obtain ⟨-, ts, -, -, -, -, hch⟩ := checkCone_iff.mp hcone
  have hsl1 := (Chain.lengths hch).1
  have hsl1' : b.sing.length = 1 := hsl1.trans hw'
  have hsing0 := chain_sing_ok hch 0 (lt_of_lt_of_eq Nat.zero_lt_one hsl1'.symm)
  simp only [Nat.add_zero] at hsing0
  obtain ⟨hp0, -, hsc0⟩ := hS ⟨0, by show 0 < X.len; omega⟩
  simp only [Nat.add_zero] at hp0 hsc0
  have hlt' : segStart fs t < f.dom.len := by have := hh1; omega
  have hd0 := hsc _ hlt'
  have hfl := flatSing_at (Rew0.id) fs (segsOK_sings hseg) t 0 htl (by rw [hft]; show 0 < b.source.length; omega)
  rw [Nat.add_zero, hft] at hfl
  rw [List.getD_eq_getElem?_getD (l := flatSing _ fs), hfl] at hd0
  obtain ⟨sl₀, hsl₀, -, -, hsing₀, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r) hdr
  rw [hsl] at hsl₀
  obtain rfl := Except.ok.inj hsl₀
  have hxs : sl.getD (2 * segStart fs t + 1) default = f.dom.sing ⟨segStart fs t, by omega⟩ :=
    Option.some.inj (hsing₀ ⟨segStart fs t, by omega⟩)
  have hXs : X.sing ⟨0, by omega⟩ = f.dom.sing ⟨segStart fs t, by omega⟩ := by
    subst hX1
    show f.dom.sing _ = _
    congr 1
    exact Fin.ext (by simp [hst])
  have hfc : f.singC ⟨(f.reg ⟨t, hlo⟩).val, hp0⟩ = f.singC ⟨segStart fs t, by omega⟩ := by
    congr 1
    exact Fin.ext hst
  have hidc : (ZMap.id X).singC ⟨0, by show 0 < X.len; omega⟩ =
      (labLevel sig).id (sl.getD (2 * segStart fs t + 1) default) := by
    exact congrArg (labLevel sig).id (hXs.trans hxs.symm)
  rw [← hfc, ← hsc0, hidc] at hd0
  simp only [Seg.sings, List.getElem?_eq_getElem (show 0 < b.sing.length by omega),
    Option.getD_some] at hd0
  have hid0 := dec0M_id (sig := sig) hsing0 hd0
  have hsg : b.sing = [Rew0.id] := by
    apply List.ext_getElem (by simp [hsl1'])
    intro i h1 h2
    obtain rfl : i = 0 := by simp at h2; omega
    exact hid0.trans rfl
  obtain ⟨hni, -⟩ := checkCone_iff.mp hcone
  have hidR : (ops sig 0).idR = Rew0.id := rfl
  revert hni
  simp [isIdentityBody, isIdBody, hsrc, hsg, hidR]
  exact ⟨rfl, rfl⟩

/-- The slices of a checked 1-code decoding to a window are the window of the slices. -/
theorem slices_win {r₁ r₂ : DiagN Cell0 Rew0} {R : Zigzag (labLevel sig)}
    (hR : decD sig 1 r₂ = some R) {lo n : Nat} {hh : lo + n ≤ R.len}
    (hW : decD sig 1 r₁ = some (winZ R lo n hh)) {sl₁ sl₂ : List (Diag 0)}
    (h₁ : slicesAux (ops sig 0) r₁.source r₁.cospans = .ok sl₁)
    (h₂ : slicesAux (ops sig 0) r₂.source r₂.cospans = .ok sl₂) :
    sl₁.length = 2 * n + 1 ∧ ∀ i, i < sl₁.length →
      sl₁.getD i (Diagram.Internal.instInhabitedDiag 0).default =
        sl₂.getD (i + 2 * lo) (Diagram.Internal.instInhabitedDiag 0).default := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨sl₁', hsl₁, hk₁, hreg₁, hsing₁, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r₁) hW
  rw [h₁] at hsl₁
  obtain rfl := Except.ok.inj hsl₁
  obtain ⟨sl₂', hsl₂, hk₂, hreg₂, hsing₂, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r₂) hR
  rw [h₂] at hsl₂
  obtain rfl := Except.ok.inj hsl₂
  have hlen : sl₁.length = 2 * n + 1 := by
    rw [(slicesAux_spec h₁).1, ← hk₁]; rfl
  refine ⟨hlen, fun i hi => ?_⟩
  obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 2 * m ∨ i = 2 * m + 1 := ⟨i / 2, by omega⟩
  · have a := Option.some.inj (hreg₁ ⟨m, by show m < n + 1; omega⟩)
    have b := Option.some.inj (hreg₂ ⟨lo + m, by omega⟩)
    rw [show 2 * m + 2 * lo = 2 * (lo + m) by omega]
    exact a.trans b.symm
  · have a := Option.some.inj (hsing₁ ⟨m, by show m < n; omega⟩)
    have b := Option.some.inj (hsing₂ ⟨lo + m, by omega⟩)
    rw [show 2 * m + 1 + 2 * lo = 2 * (lo + m) + 1 by omega]
    exact a.trans b.symm

theorem reg_cast {L : Level} {A B : Zigzag L} (h : A = B) (i : Fin (A.len + 1)) :
    A.reg i = B.reg (Fin.cast (by rw [h]) i) := by
  subst h; rfl

/-- In a valid decoded 1-rewrite the regular components are identities on the target. -/
theorem regC_id_cod {f : ZMap (labLevel sig)} (hf : f.OK)
    (h : ∀ i, f.regC i = (labLevel sig).id (f.dom.reg (f.reg i))) (i : Fin (f.cod.len + 1)) :
    f.regC i = (labLevel sig).id (f.cod.reg i) := by
  have e := hf.regC_tgt i
  rw [h i] at e
  rw [h i]
  exact congrArg _ e

/-- **The code of a cone, through its window.** Checked codes decoding to the domain and
codomain of the pullback of a decoded 1-rewrite at its cone `b` are `b`'s source and
target, and the one-cone rewrite `[⟨0, b⟩]` between them decodes to the pullback. -/
theorem cone_win_code (hL : LabelLawful sig) {r s : DiagN Cell0 Rew0} {cones : List (Cone Rew0)}
    (hr : Diag.check (n := 1) sig r = .ok ()) (hcR : (ops sig 1).checkR cones r = .ok s)
    {f : ZMap (labLevel sig)} (hf : decR sig 1 r cones = some f) {fs : List (Seg Rew0)}
    (hfs : segsOf 0 r.cospans.length cones = some fs) {t : Nat} {b : ConeBody Rew0}
    (ht : fs[t]? = some (.cone b)) {E' : Emb} {g : ZMap (labLevel sig)}
    (hp : pullbackZ (NbOps.base (labLevel sig)) f (.win t (t + 1) [.pt, .pt, .pt]) =
      some (E', g)) {a0 y : DiagN Cell0 Rew0} (ha : Diag.check (n := 1) sig a0 = .ok ())
    (hy : Diag.check (n := 1) sig y = .ok ()) (hda : decD sig 1 a0 = some g.dom)
    (hdy : decD sig 1 y = some g.cod) :
    a0.cospans = b.source ∧ y = ⟨a0.source, [b.target]⟩ ∧
      (ops sig 1).checkR [⟨0, b⟩] a0 = .ok y ∧ decR sig 1 a0 [⟨0, b⟩] = some g := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  have hs : Diag.check (n := 1) sig s = .ok () := codOK_ops sig 1 _ _ _ hr hcR
  obtain ⟨sl, fs', hsl, hfs', hseg, -, hdr, hds, hlen, -, hreg, hsing, hsc, hrc⟩ :=
    decR1_facts hcR hf
  rw [hfs] at hfs'
  obtain rfl := Option.some.inj hfs'
  obtain ⟨f', hf', hfo, -, -⟩ := decR_sound hL 1 hr hcR
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨hcone, hE, htake, hbound⟩ := (segsOK_at hseg t htl).2 b hft
  simp only [Nat.zero_add] at hcone htake hbound
  obtain ⟨hlo, hhi, ⟨hh1, hX1⟩, ⟨hh2, hX2⟩, hgreg, hS, hR⟩ := pullbackZ_base hp
  have hst : (f.reg ⟨t, hlo⟩).val = segStart fs t := hreg t hlo
  have hst1 : (f.reg ⟨t + 1, hhi⟩).val = segStart fs t + b.source.length := by
    rw [hreg (t + 1) hhi, segStart_succ fs t htl, hft]; rfl
  have key : ∀ {α : Type} (l : List α) k x, l[k]? = some x → (l.drop k).take 1 = [x] := by
    intro α l k x h
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.drop_eq_getElem_cons hk]
    rfl
  -- the two codes
  rw [hX1] at hda
  rw [hX2] at hdy
  have ca := code1_win ha hr hdr hh1 hda
  have cy := code1_win hy hs hds hh2 hdy
  have hacs : a0.cospans = b.source := by
    rw [ca]
    show (r.cospans.drop _).take _ = _
    rw [hst, hst1, Nat.add_sub_cancel_left]
    exact htake
  have hsrc : f.cod.reg ⟨t, by omega⟩ = f.dom.reg ⟨(f.reg ⟨t, hlo⟩).val, by omega⟩ := by
    have e := hfo.regC_tgt ⟨t, hlo⟩
    have e' := hfo.regC_src ⟨t, hlo⟩
    rw [← e, ← e', hrc]
    rfl
  have hy' : y = ⟨a0.source, [b.target]⟩ := by
    rw [cy, ca]
    show (⟨f.cod.reg _, (s.cospans.drop t).take (t + 1 - t)⟩ : DiagN Cell0 Rew0) = ⟨f.dom.reg _, _⟩
    rw [hsrc, show t + 1 - t = 1 by omega]
    congr 1
    exact key _ _ _ hE
  -- the one-cone rewrite is checked
  obtain ⟨sl0, hsl0, -⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) ha
  obtain ⟨hl0, hag⟩ := slices_win hdr hda hsl0 hsl
  rw [hst, hst1, Nat.add_sub_cancel_left] at hl0
  have hag' : ∀ i, i < sl0.length → sl0.getD i default = sl.getD (i + 2 * segStart fs t) default := by
    intro i hi; rw [← hst]; exact hag i hi
  have hck : checkCone (ops sig 0) sl0 ⟨0, b⟩ = .ok () :=
    checkCone_down hag' (lt_of_lt_of_eq (Nat.lt_succ_self _) hl0.symm) hcone
  have hspl : spliceFwd (ops sig 0) 0 [⟨0, b⟩] a0.cospans = .ok [b.target] := by
    rw [hacs]
    exact spliceFwd_one _ b
  have hcR0 : (ops sig 1).checkR [⟨0, b⟩] a0 = .ok y := by
    rw [hy']
    exact checkR_of_parts hsl0 hspl (checkCones_of_mem (fun c hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact hck))
  refine ⟨hacs, hy', hcR0, ?_⟩
  -- its decoding is the pullback
  obtain ⟨F, hF, hFo, -, -⟩ := decR_sound hL 1 ha hcR0
  obtain ⟨slF, fsF, hslF, hfsF, hsegF, -, hdF, hdyF, hlenF, hwF, hregF, hsingF, hscF, hrcF⟩ :=
    decR1_facts hcR0 hF
  rw [hsl0] at hslF
  obtain rfl := Except.ok.inj hslF
  have hfsF' : fsF = [.cone b] := by
    rw [hacs] at hfsF
    simp [segsOf] at hfsF
    exact hfsF.symm
  subst hfsF'
  rw [hF]
  congr 1
  have hd : F.dom = g.dom := by rw [hX1]; exact Option.some.inj (hdF.symm.trans hda)
  have hc : F.cod = g.cod := by rw [hX2]; exact Option.some.inj (hdyF.symm.trans hdy)
  have hFs : ∀ j : Fin F.dom.len, (F.sing j).val = 0 := by
    intro j
    have e2 : segsWidth [Seg.cone b] = b.source.length := by simp [segsWidth, Seg.width]
    have hjw : j.val < b.source.length := by have := j.isLt; omega
    have := hsingF 0 j.val (by simp) (by simpa [Seg.width] using hjw)
      (by simp only [segStart, List.take_zero, segsWidth, Nat.zero_add]; exact j.isLt)
    simpa [segStart, segsWidth] using this
  have hgs : ∀ j : Fin g.dom.len, (g.sing j).val = 0 := by
    intro j
    obtain ⟨hp', hv, -⟩ := hS j
    have hjw : j.val < b.source.length := by
      have := j.isLt
      have e : g.dom.len = (f.reg ⟨t + 1, hhi⟩).val - (f.reg ⟨t, hlo⟩).val := by rw [hX1]; rfl
      omega
    have := hsing t j.val htl (by rw [hft]; exact hjw) (by have := hp'; omega)
    have e : (f.sing ⟨segStart fs t + j.val, by have := hp'; omega⟩) =
        f.sing ⟨(f.reg ⟨t, hlo⟩).val + j.val, hp'⟩ := by congr 1; exact Fin.ext (by simp only [hst])
    rw [e, hv] at this
    omega
  have hjw : ∀ j : Fin F.dom.len, j.val < b.source.length := by
    intro j
    have e2 : segsWidth [Seg.cone b] = b.source.length := by simp [segsWidth, Seg.width]
    have := j.isLt
    omega
  refine ZMap.ext' hd hc (fun j => ?_) (fun i => ?_) (fun j => ?_) (fun i => ?_)
  · rw [hFs, hgs]
  · rw [hFo.reg_eq, hgreg, regDual_val_countP, regDual_val_countP]
    have e1 : List.ofFn (fun j => (F.sing j).val) = List.replicate F.dom.len 0 := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp [hFs]
    have e2 : List.ofFn (fun j => (g.sing j).val) = List.replicate g.dom.len 0 := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp [hgs]
    rw [e1, e2, congrArg Zigzag.len hd]
    rfl
  · obtain ⟨hp', -, hgc⟩ := hS (Fin.cast (congrArg Zigzag.len hd) j)
    rw [hgc]
    have a := hscF j.val j.isLt
    have b' := hsc _ hp'
    have hfl := flatSing_at Rew0.id fs (segsOK_sings hseg) t j.val htl
      (by rw [hft]; exact hjw j)
    rw [hft] at hfl
    have i1 : (flatSing Rew0.id [Seg.cone b]).getD j.val .id =
        (flatSing Rew0.id fs).getD ((f.reg ⟨t, hlo⟩).val + j.val) .id := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hst]
      show _ = (((flatSing Rew0.id fs)[segStart fs t + j.val]?).getD _)
      rw [hfl]
      simp [flatSing, Seg.sings]
    have i2 : sl0.getD (2 * j.val + 1) default =
        sl.getD (2 * ((f.reg ⟨t, hlo⟩).val + j.val) + 1) default := by
      rw [hag _ (by have := hjw j; omega)]
      congr 1
      omega
    rw [i1, i2] at a
    exact Option.some.inj (a.symm.trans b')
  · obtain ⟨hk, hgk⟩ := hR (Fin.cast (by rw [hc]) i)
    rw [hgk, regC_id_cod hfo hrc, regC_id_cod hFo hrcF]
    exact congrArg _ ((reg_cast hc i).trans (reg_cast hX2 _))

end Window

/-! ## Unit-free neighbourhoods and the cone at a point -/

section Point

variable {sig : Signature}

theorem uf1_win {R : Zigzag (labLevel sig)} (hR : UF (labLevel sig) 1 R) {lo n : Nat}
    (h : lo + n ≤ R.len) : UF (labLevel sig) 1 (winZ R lo n h) :=
  ⟨fun _ => trivial, fun _ => trivial, fun i hi =>
    hR.2.2 ⟨lo + i.val, by have : i.val < n := i.isLt; omega⟩ hi⟩

/-- A checked 1-code: each leg is checked from its regular slice into its singular slice. -/
theorem cospan_check_dec {r : DiagN Cell0 Rew0} (hr : Diag.check (n := 1) sig r = .ok ())
    {R : Zigzag (labLevel sig)} (hR : decD sig 1 r = some R) {t : Nat} (ht : t < R.len)
    {x : Cospan Rew0} (hx : r.cospans[t]? = some x) :
    (ops0 sig).checkR x.fwd (R.reg ⟨t, by omega⟩) = .ok (R.sing ⟨t, ht⟩) ∧
      dec0M (R.reg ⟨t, by omega⟩) x.fwd = some (R.fwd ⟨t, ht⟩) := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨sl, hsl, hk, hreg, hsing, hfwd, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r) hR
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) hr
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hl : t < r.cospans.length := hk ▸ ht
  have hxe : r.cospans[t] = x := Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans hx)
  have cF := hok.fwd_ok t hl
  have r0 : sl.getD (2 * t) default = R.reg ⟨t, by omega⟩ := Option.some.inj (hreg ⟨t, by omega⟩)
  have s0 : sl.getD (2 * t + 1) default = R.sing ⟨t, ht⟩ := Option.some.inj (hsing ⟨t, ht⟩)
  have dF : dec0M (sl.getD (2 * t) default) (r.cospans[t]).fwd = some (R.fwd ⟨t, ht⟩) :=
    hfwd ⟨t, ht⟩
  change (ops0 sig).checkR _ _ = _ at cF
  subst hxe
  rw [r0, s0] at cF
  rw [r0] at dF
  exact ⟨cF, dF⟩

/-- A checked 1-code without weak units decodes to a unit-free 1-diagram. -/
theorem uf1_dec {r : DiagN Cell0 Rew0} (hr : Diag.check (n := 1) sig r = .ok ())
    {R : Zigzag (labLevel sig)} (hR : decD sig 1 r = some R)
    (hU : ∀ x ∈ r.cospans, x ≠ ⟨.id, .id⟩) : UF (labLevel sig) 1 R := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  refine ⟨fun _ => trivial, fun _ => trivial, fun h ⟨hf, hb⟩ => ?_⟩
  obtain ⟨sl, hsl, hk, hreg, -, hfwd, hbwd⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r) hR
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) hr
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hl : h.val < r.cospans.length := hk ▸ h.isLt
  have cF := hok.fwd_ok h.val hl
  have cB := hok.bwd_ok h.val hl
  have dF := hfwd h
  have dB := hbwd h
  have r0 : sl.getD (2 * h.val) default = R.reg h.castSucc :=
    Option.some.inj (hreg h.castSucc)
  have r1 : sl.getD (2 * (h.val + 1)) default = R.reg h.succ :=
    Option.some.inj (hreg h.succ)
  change (ops0 sig).checkR _ _ = _ at cF cB
  have e1 := dec0M_id cF (dF.trans (congrArg some (hf.trans (congrArg _ r0.symm))))
  have e2 := dec0M_id cB (dB.trans (congrArg some (hb.trans (congrArg _ r1.symm))))
  apply hU _ (List.getElem_mem hl)
  have : r.cospans[h.val] = ⟨r.cospans[h.val].fwd, r.cospans[h.val].bwd⟩ := rfl
  exact this.trans (congrArg₂ Cospan.mk e1 e2)

/-- The one-cospan 2-diagram of two legs. -/
def legsZ (pA pB : ZMap (labLevel sig)) : Zigzag (LL sig 1) where
  len := 1
  reg i := if i.val = 0 then pA.dom else pB.dom
  sing _ := pA.cod
  fwd _ := pA
  bwd _ := pB

/-- The one-cospan neighbourhood of two legs, one of which is not an identity, is unit-free. -/
theorem uf2_legs {pA pB : ZMap (labLevel sig)} (hA : UF (labLevel sig) 1 pA.dom)
    (hB : UF (labLevel sig) 1 pB.dom) (hS : UF (labLevel sig) 1 pA.cod)
    (hne : pA ≠ ZMap.id pA.dom ∨ pB ≠ ZMap.id pB.dom) :
    UF (labLevel sig) 2 (legsZ pA pB) := by
  refine ⟨fun i => ?_, fun _ => hS, fun h ⟨h1, h2⟩ => ?_⟩
  · by_cases hi : i.val = 0
    · have e : (legsZ pA pB).reg i = pA.dom := by simp [legsZ, hi]; rfl
      exact e ▸ hA
    · have e : (legsZ pA pB).reg i = pB.dom := by simp [legsZ, hi]; rfl
      exact e ▸ hB
  · match h with
    | ⟨0, _⟩ =>
      change pA = ZMap.id pA.dom at h1
      change pB = ZMap.id pB.dom at h2
      rcases hne with hne | hne
      · exact hne h1
      · exact hne h2

variable {P : CheckedPres}

/-- **The cone at a singular point of a typed 2-diagram with a unit-free one-cospan
neighbourhood**: the label is a positive cell whose atomic cone decodes to the neighbourhood. -/
theorem cone_point (hL : LabelLawful P.sig) (hC : ConesNormal P) {D : Zigzag (LL P.sig 1)}
    (hD : (LL P.sig 2).ObjOK D) (hT : LocalTypedD P 2 D) {j t : Nat} (hj : j < D.len)
    (ht : t < (D.sing ⟨j, hj⟩).len) {N : (LL P.sig 2).Obj}
    (hN : nbRes P 2 D [.singular j, .singular t] = some N)
    (hlen : Zigzag.len (L := LL P.sig 1) N = 1) (hu : UF (labLevel P.sig) 2 N) :
    ((D.sing ⟨j, hj⟩).sing ⟨t, ht⟩).ori = .pos ∧
      ∃ a, coneOf P ((D.sing ⟨j, hj⟩).sing ⟨t, ht⟩).gen = some ⟨2, a⟩ ∧
        decD P.sig 2 a = some N := by
  have hle : (PtOps.iter (labLevel P.sig) 2).le D [.singular j, .singular t]
      [.singular j, .singular t] :=
    (le_sing_iff (P := P) (n := 1) D j _).mpr ⟨hj, le1_sing _ t ht⟩
  obtain ⟨c, hc, hpos, G, hG, N', hN', hnf⟩ := (pointTypedD_iff P 2 D _).mp (hT _ hle)
  rw [hN] at hN'
  obtain rfl := Option.some.inj hN'
  have hlab : labD P.sig 2 D [.singular j, .singular t] =
      some ((D.sing ⟨j, hj⟩).sing ⟨t, ht⟩) := by
    rw [labD_sing' (n := 1) D ⟨j, hj⟩ [.singular t]]
    simp [labD, ht]
    rfl
  rw [hlab] at hc
  obtain rfl := Option.some.inj hc
  refine ⟨hpos, ?_⟩
  have hok : (LL P.sig 2).ObjOK N := by
    unfold nbRes at hN
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.mp hN
    exact nbhd_restrict_ok (lawful_labLevel hL) 2 hD he hr
  have hself := nf_of_uf hL 2 hok hu
  rw [hself] at hnf
  rcases refSide_succ_inv (m := 1) hG with ⟨G₁, -, rfl⟩ | ⟨cg, hcg, hd⟩
  · exfalso
    have := congrArg (Zigzag.len (L := LL P.sig 1)) (hnf.trans (nf_identity 1 G₁))
    simp [Zigzag.identity] at this
    omega
  · obtain ⟨-, G', hd', hG'⟩ := hC _ _ _ hcg
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact ⟨cg, hcg, by rw [hd, hnf, hG']⟩

end Point

/-! ## The theorem -/

section Main

variable {P : CheckedPres}

theorem sing_cast {L : Level} {A B : Zigzag L} (h : A = B) (i : Fin A.len) :
    A.sing i = B.sing (Fin.cast (congrArg Zigzag.len h) i) := by
  subst h; rfl

/-- The number of cones in the forward leg of a cospan. -/
theorem conesOf_length {R : Type} : ∀ (p : Nat) (fs : List (Seg R)), (conesOf p fs).length = nCones fs
  | _, [] => rfl
  | p, .keep :: fs => conesOf_length (p + 1) fs
  | p, .cone b :: fs => by
    show (conesOf (p + b.source.length) fs).length + 1 = nCones fs + 1
    rw [conesOf_length]

/-- **Both legs of a cospan of a typed 2-diagram have the same number of cones**, under the
hypotheses of `cone_atomic`. -/
theorem cone_count (hL : LabelLawful P.sig) (hN : ConesNondeg P) (hC : ConesNormal P)
    {d : Diag 2} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d)
    {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    {j : Nat} {c : Cospan (Rew 1)} (hc : d.cospans[j]? = some c) :
    (show List (Cone Rew0) from c.bwd).length = (show List (Cone Rew0) from c.fwd).length := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨D, hD, hDok⟩ := decD_sound hL 2 hd
  have hT := (localTyped_iff_D P 2 hD).mp ht
  obtain ⟨sl', hsl', hkD, -, -, hfwd, hbwd⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
    (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from d)) hD
  change slicesAux (ops P.sig 1) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  rw [hsl] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hlen := (slicesAux_spec hsl).1
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hj : j < D.len := by rw [hkD]; exact hjl
  have mem : ∀ i, i < sl.length → sl.getD i default ∈ sl := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have cA : Diag.check (n := 1) P.sig (sl.getD (2 * j) default) = .ok () :=
    hok.reg_ok j (by omega)
  have cB : Diag.check (n := 1) P.sig (sl.getD (2 * (j + 1)) default) = .ok () :=
    hok.reg_ok (j + 1) (by omega)
  have hfA : (ops P.sig 1).checkR c.fwd (sl.getD (2 * j) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.fwd_ok j hjl
    rw [hcj] at this
    exact this
  have hfB : (ops P.sig 1).checkR c.bwd (sl.getD (2 * (j + 1)) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.bwd_ok j hjl
    rw [hcj] at this
    exact this
  have cS : Diag.check (n := 1) P.sig (sl.getD (2 * j + 1) default) = .ok () :=
    codOK_ops P.sig 1 _ _ _ cA hfA
  have dA : decR P.sig 1 (sl.getD (2 * j) default) c.fwd = some (D.fwd ⟨j, hj⟩) := by
    have := hfwd ⟨j, hj⟩
    simp only at this
    rw [hcj] at this
    exact this
  have dB : decR P.sig 1 (sl.getD (2 * (j + 1)) default) c.bwd = some (D.bwd ⟨j, hj⟩) := by
    have := hbwd ⟨j, hj⟩
    simp only at this
    rw [hcj] at this
    exact this
  have uA := hU _ (mem (2 * j) (by omega))
  have uB := hU _ (mem (2 * (j + 1)) (by omega))
  have uS := hU _ (mem (2 * j + 1) (by omega))
  obtain ⟨slA, fsA, -, hfsA, hsegA, -, hdA, hdSA, hlenA, -, -, -, -, hrcA⟩ := decR1_facts hfA dA
  obtain ⟨slB, fsB, -, hfsB, hsegB, -, hdB, hdSB, hlenB, -, -, -, -, -⟩ := decR1_facts hfB dB
  have hcodA : (D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.fwd_tgt ⟨j, hj⟩
  have hcodB : (D.bwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.bwd_tgt ⟨j, hj⟩
  have hlAB : fsA.length = fsB.length := by rw [hlenA, hlenB, hcodA, hcodB]
  have ufA := uf1_dec cA hdA uA
  have ufB := uf1_dec cB hdB uB
  have ufS := uf1_dec cS hdSA uS
  -- the cone at a point with a cone on either side
  have pt : ∀ t' (b : ConeBody Rew0), (fsA[t']? = some (.cone b) ∨ fsB[t']? = some (.cone b)) →
      ∃ ht' : t' < (D.sing ⟨j, hj⟩).len, ∃ eA eB pA pB,
        pullbackZ (NbOps.base (labLevel P.sig)) (D.fwd ⟨j, hj⟩)
          (.win t' (t' + 1) [.pt, .pt, .pt]) = some (eA, pA) ∧
        pullbackZ (NbOps.base (labLevel P.sig)) (D.bwd ⟨j, hj⟩)
          (.win t' (t' + 1) [.pt, .pt, .pt]) = some (eB, pB) ∧
        pB.cod = pA.cod ∧ ∃ a, coneOf P ((D.sing ⟨j, hj⟩).sing ⟨t', ht'⟩).gen = some ⟨2, a⟩ ∧
          decD P.sig 2 a = some (legsZ pA pB) := by
    intro t' b hb
    have ht' : t' < (D.sing ⟨j, hj⟩).len := by
      rcases hb with hb | hb
      · have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hlenA, hcodA] at this
        exact this
      · have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hlenB, hcodB] at this
        exact this
    have hle : (PtOps.iter (labLevel P.sig) 2).le D [.singular j, .singular t']
        [.singular j, .singular t'] :=
      (le_sing_iff (P := P) (n := 1) D j _).mpr ⟨hj, le1_sing _ t' ht'⟩
    obtain ⟨-, -, -, -, -, N, hNr, -⟩ := (pointTypedD_iff P 2 D _).mp (hT _ hle)
    obtain ⟨hj', eA, eB, pA, pB, hpA, hpB, hcAB, hNe⟩ := nbRes2_sing hDok hNr
    refine ⟨ht', eA, eB, pA, pB, hpA, hpB, hcAB, ?_⟩
    have hNl : N = legsZ pA pB := hNe
    subst hNl
    obtain ⟨hl1, hl2, ⟨hh1, hX1⟩, ⟨hh2, hX2⟩, -⟩ := pullbackZ_base hpA
    obtain ⟨hl1', hl2', ⟨hh1', hX1'⟩, -⟩ := pullbackZ_base hpB
    have hu := uf2_legs (hX1 ▸ uf1_win ufA hh1) (hX1' ▸ uf1_win ufB hh1') (hX2 ▸ uf1_win ufS hh2)
      (by
        rcases hb with hb | hb
        · exact Or.inl (cone_win_ne_id cA hfA dA hfsA hb hpA)
        · exact Or.inr (cone_win_ne_id cB hfB dB hfsB hb hpB))
    exact (cone_point hL hC hDok hT hj ht' hNr rfl hu).2
  obtain ⟨-, -, hkS, -⟩ := decZ_some (o := ops P.sig 0) (L := LL P.sig 0)
    (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2) (d := sl.getD (2 * j + 1) default) hdSA
  have getD_some : ∀ i, i < sl.length → sl[i]? = some (sl.getD i default) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  -- a kept cospan beside a cone is impossible
  have noKeep : ∀ (t' : Nat) (b : ConeBody Rew0),
      (fsA[t']? = some (Seg.keep : Seg Rew0) ∧ fsB[t']? = some (Seg.cone b)) ∨
        (fsA[t']? = some (Seg.cone b) ∧ fsB[t']? = some (Seg.keep : Seg Rew0)) → False := by
    intro t' b h
    obtain ⟨ht', -, -, -, -, -, -, -, a, ha, -⟩ :=
      pt t' b (h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
    have htS : t' < (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default)).length := by
      have : t' < (D.fwd ⟨j, hj⟩).cod.len := by rw [hcodA]; exact ht'
      rw [hkS] at this
      exact this
    have hxS : (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default))[t']? =
        some (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default))[t'] :=
      List.getElem?_eq_getElem htS
    obtain ⟨i, r, hr, hx⟩ : ∃ i r, sl[2 * i]? = some r ∧
        (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default))[t'] ∈
          (show DiagN Cell0 Rew0 from r).cospans := by
      rcases h with ⟨hkA, -⟩ | ⟨-, hkB⟩
      · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hkA
        have e := (segsOK_at hsegA t' h1).1 h2
        exact ⟨j, _, getD_some _ (by omega), List.mem_of_getElem? (e.trans hxS)⟩
      · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hkB
        have e := (segsOK_at hsegB t' h1).1 h2
        exact ⟨j + 1, _, getD_some _ (by omega), List.mem_of_getElem? (e.trans hxS)⟩
    obtain hid | ⟨x0, y0, g, sp, tp, hxe, -, -, -, e, he, -⟩ :=
      slice_word hL hN hC hd ht hsl hr hx
    · exact uS _ (List.getElem_mem htS) hid
    · have hcc := (cospan_check_dec cS hdSA (t := t') (by rw [hcodA]; exact ht') hxS).1
      rw [hxe] at hcc
      rcases checkR0_cases hcc with ⟨h1, -⟩ | ⟨l, h1, -⟩
      · cases h1
      · obtain ⟨-, hg, -⟩ := Rew0.step.inj h1
        have hcell : (D.sing ⟨j, hj⟩).sing ⟨t', ht'⟩ = g :=
          (sing_cast hcodA _).symm.trans hg.symm
        rw [hcell, he] at ha
        have := congrArg (Option.map Sigma.fst) ha
        simp at this
  have halign : ∀ (t' : Nat) (h1 : t' < fsA.length) (h2 : t' < fsB.length),
      (fsA[t'] = .keep ↔ fsB[t'] = .keep) := by
    intro t' h1 h2
    rcases hA : fsA[t'] with _ | bA <;> rcases hB : fsB[t'] with _ | bB
    · simp
    · exact (noKeep t' bB (Or.inl ⟨by rw [List.getElem?_eq_getElem h1, hA],
        by rw [List.getElem?_eq_getElem h2, hB]⟩)).elim
    · exact (noKeep t' bA (Or.inr ⟨by rw [List.getElem?_eq_getElem h1, hA],
        by rw [List.getElem?_eq_getElem h2, hB]⟩)).elim
    · simp
  have e := nCones_take_eq fsA fsB hlAB halign fsA.length
  rw [List.take_length, hlAB, List.take_length] at e
  rw [← conesOf_segsOf hfsA, ← conesOf_segsOf hfsB, conesOf_length, conesOf_length, e]

/-- **Cones of typed 2-diagrams are atomic.** In a checked, locally typed 2-diagram with no
weak unit in any slice, over a presentation whose atomic cones are normal and not degenerate,
every cone `k` of a forward leg raises a cell whose generator `g` has an atomic 2-cone `a`;
the backward leg has its cone `kb` at the same index, and `a` is the one-cospan diagram
`⟨[k], [kb]⟩` over `k`'s source. -/
theorem cone_atomic (hL : LabelLawful P.sig) (hN : ConesNondeg P) (hC : ConesNormal P)
    {d : Diag 2} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d)
    {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    {j q : Nat} {c : Cospan (Rew 1)} (hc : d.cospans[j]? = some c) {k : Cone Rew0}
    (hk : (show List (Cone Rew0) from c.fwd)[q]? = some k) :
    ∃ x g l, ∃ (a : Diag 2) (kb : Cone Rew0), k.body.target.fwd = .step x g l ∧ coneOf P g.gen = some ⟨2, a⟩ ∧
      (show List (Cone Rew0) from c.bwd)[q]? = some kb ∧ a.src.cospans = k.body.source ∧
      a.cospans = [⟨Rew.mk [{ k with index := 0 }], Rew.mk [{ kb with index := 0 }]⟩] := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨D, hD, hDok⟩ := decD_sound hL 2 hd
  have hT := (localTyped_iff_D P 2 hD).mp ht
  obtain ⟨sl', hsl', hkD, -, -, hfwd, hbwd⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
    (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from d)) hD
  change slicesAux (ops P.sig 1) _ _ = _ at hsl
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  rw [hsl] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hlen := (slicesAux_spec hsl).1
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hj : j < D.len := by rw [hkD]; exact hjl
  have mem : ∀ i, i < sl.length → sl.getD i default ∈ sl := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have cA : Diag.check (n := 1) P.sig (sl.getD (2 * j) default) = .ok () :=
    hok.reg_ok j (by omega)
  have cB : Diag.check (n := 1) P.sig (sl.getD (2 * (j + 1)) default) = .ok () :=
    hok.reg_ok (j + 1) (by omega)
  have hfA : (ops P.sig 1).checkR c.fwd (sl.getD (2 * j) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.fwd_ok j hjl
    rw [hcj] at this
    exact this
  have hfB : (ops P.sig 1).checkR c.bwd (sl.getD (2 * (j + 1)) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    have := hok.bwd_ok j hjl
    rw [hcj] at this
    exact this
  have cS : Diag.check (n := 1) P.sig (sl.getD (2 * j + 1) default) = .ok () :=
    codOK_ops P.sig 1 _ _ _ cA hfA
  have dA : decR P.sig 1 (sl.getD (2 * j) default) c.fwd = some (D.fwd ⟨j, hj⟩) := by
    have := hfwd ⟨j, hj⟩
    simp only at this
    rw [hcj] at this
    exact this
  have dB : decR P.sig 1 (sl.getD (2 * (j + 1)) default) c.bwd = some (D.bwd ⟨j, hj⟩) := by
    have := hbwd ⟨j, hj⟩
    simp only at this
    rw [hcj] at this
    exact this
  have uA := hU _ (mem (2 * j) (by omega))
  have uB := hU _ (mem (2 * (j + 1)) (by omega))
  have uS := hU _ (mem (2 * j + 1) (by omega))
  obtain ⟨slA, fsA, -, hfsA, hsegA, -, hdA, hdSA, hlenA, -, -, -, -, hrcA⟩ := decR1_facts hfA dA
  obtain ⟨slB, fsB, -, hfsB, hsegB, -, hdB, hdSB, hlenB, -, -, -, -, -⟩ := decR1_facts hfB dB
  have hcodA : (D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.fwd_tgt ⟨j, hj⟩
  have hcodB : (D.bwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hDok.bwd_tgt ⟨j, hj⟩
  have hlAB : fsA.length = fsB.length := by rw [hlenA, hlenB, hcodA, hcodB]
  have ufA := uf1_dec cA hdA uA
  have ufB := uf1_dec cB hdB uB
  have ufS := uf1_dec cS hdSA uS
  -- the cone at a point with a cone on either side
  have pt : ∀ t' (b : ConeBody Rew0), (fsA[t']? = some (.cone b) ∨ fsB[t']? = some (.cone b)) →
      ∃ ht' : t' < (D.sing ⟨j, hj⟩).len, ∃ eA eB pA pB,
        pullbackZ (NbOps.base (labLevel P.sig)) (D.fwd ⟨j, hj⟩)
          (.win t' (t' + 1) [.pt, .pt, .pt]) = some (eA, pA) ∧
        pullbackZ (NbOps.base (labLevel P.sig)) (D.bwd ⟨j, hj⟩)
          (.win t' (t' + 1) [.pt, .pt, .pt]) = some (eB, pB) ∧
        pB.cod = pA.cod ∧ ∃ a, coneOf P ((D.sing ⟨j, hj⟩).sing ⟨t', ht'⟩).gen = some ⟨2, a⟩ ∧
          decD P.sig 2 a = some (legsZ pA pB) := by
    intro t' b hb
    have ht' : t' < (D.sing ⟨j, hj⟩).len := by
      rcases hb with hb | hb
      · have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hlenA, hcodA] at this
        exact this
      · have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hlenB, hcodB] at this
        exact this
    have hle : (PtOps.iter (labLevel P.sig) 2).le D [.singular j, .singular t']
        [.singular j, .singular t'] :=
      (le_sing_iff (P := P) (n := 1) D j _).mpr ⟨hj, le1_sing _ t' ht'⟩
    obtain ⟨-, -, -, -, -, N, hNr, -⟩ := (pointTypedD_iff P 2 D _).mp (hT _ hle)
    obtain ⟨hj', eA, eB, pA, pB, hpA, hpB, hcAB, hNe⟩ := nbRes2_sing hDok hNr
    refine ⟨ht', eA, eB, pA, pB, hpA, hpB, hcAB, ?_⟩
    have hNl : N = legsZ pA pB := hNe
    subst hNl
    obtain ⟨hl1, hl2, ⟨hh1, hX1⟩, ⟨hh2, hX2⟩, -⟩ := pullbackZ_base hpA
    obtain ⟨hl1', hl2', ⟨hh1', hX1'⟩, -⟩ := pullbackZ_base hpB
    have hu := uf2_legs (hX1 ▸ uf1_win ufA hh1) (hX1' ▸ uf1_win ufB hh1') (hX2 ▸ uf1_win ufS hh2)
      (by
        rcases hb with hb | hb
        · exact Or.inl (cone_win_ne_id cA hfA dA hfsA hb hpA)
        · exact Or.inr (cone_win_ne_id cB hfB dB hfsB hb hpB))
    exact (cone_point hL hC hDok hT hj ht' hNr rfl hu).2
  obtain ⟨-, -, hkS, -⟩ := decZ_some (o := ops P.sig 0) (L := LL P.sig 0)
    (dO := (dec P.sig 0).1) (dM := (dec P.sig 0).2) (d := sl.getD (2 * j + 1) default) hdSA
  have getD_some : ∀ i, i < sl.length → sl[i]? = some (sl.getD i default) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  -- a kept cospan beside a cone is impossible
  have noKeep : ∀ (t' : Nat) (b : ConeBody Rew0),
      (fsA[t']? = some (Seg.keep : Seg Rew0) ∧ fsB[t']? = some (Seg.cone b)) ∨
        (fsA[t']? = some (Seg.cone b) ∧ fsB[t']? = some (Seg.keep : Seg Rew0)) → False := by
    intro t' b h
    obtain ⟨ht', -, -, -, -, -, -, -, a, ha, -⟩ :=
      pt t' b (h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
    have htS : t' < (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default)).length := by
      have : t' < (D.fwd ⟨j, hj⟩).cod.len := by rw [hcodA]; exact ht'
      rw [hkS] at this
      exact this
    have hxS : (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default))[t']? =
        some (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default))[t'] :=
      List.getElem?_eq_getElem htS
    obtain ⟨i, r, hr, hx⟩ : ∃ i r, sl[2 * i]? = some r ∧
        (DiagN.cospans (D := Cell0) (R := Rew0) (sl.getD (2 * j + 1) default))[t'] ∈
          (show DiagN Cell0 Rew0 from r).cospans := by
      rcases h with ⟨hkA, -⟩ | ⟨-, hkB⟩
      · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hkA
        have e := (segsOK_at hsegA t' h1).1 h2
        exact ⟨j, _, getD_some _ (by omega), List.mem_of_getElem? (e.trans hxS)⟩
      · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hkB
        have e := (segsOK_at hsegB t' h1).1 h2
        exact ⟨j + 1, _, getD_some _ (by omega), List.mem_of_getElem? (e.trans hxS)⟩
    obtain hid | ⟨x0, y0, g, sp, tp, hxe, -, -, -, e, he, -⟩ :=
      slice_word hL hN hC hd ht hsl hr hx
    · exact uS _ (List.getElem_mem htS) hid
    · have hcc := (cospan_check_dec cS hdSA (t := t') (by rw [hcodA]; exact ht') hxS).1
      rw [hxe] at hcc
      rcases checkR0_cases hcc with ⟨h1, -⟩ | ⟨l, h1, -⟩
      · cases h1
      · obtain ⟨-, hg, -⟩ := Rew0.step.inj h1
        have hcell : (D.sing ⟨j, hj⟩).sing ⟨t', ht'⟩ = g :=
          (sing_cast hcodA _).symm.trans hg.symm
        rw [hcell, he] at ha
        have := congrArg (Option.map Sigma.fst) ha
        simp at this
  have halign : ∀ (t' : Nat) (h1 : t' < fsA.length) (h2 : t' < fsB.length),
      (fsA[t'] = .keep ↔ fsB[t'] = .keep) := by
    intro t' h1 h2
    rcases hA : fsA[t'] with _ | bA <;> rcases hB : fsB[t'] with _ | bB
    · simp
    · exact (noKeep t' bB (Or.inl ⟨by rw [List.getElem?_eq_getElem h1, hA],
        by rw [List.getElem?_eq_getElem h2, hB]⟩)).elim
    · exact (noKeep t' bA (Or.inr ⟨by rw [List.getElem?_eq_getElem h1, hA],
        by rw [List.getElem?_eq_getElem h2, hB]⟩)).elim
    · simp
  -- the cone `k` and its partner
  have hk' : (conesOf 0 fsA)[q]? = some k := by rw [conesOf_segsOf hfsA]; exact hk
  obtain ⟨t, htA, hftA, -, hq⟩ := (conesOf_getElem? 0 fsA q k).mp hk'
  have htB : t < fsB.length := hlAB ▸ htA
  obtain ⟨b', hftB⟩ : ∃ b', fsB[t] = .cone b' := by
    rcases hB : fsB[t] with _ | b'
    · have := (halign t htA htB).mpr hB
      rw [hftA] at this
      cases this
    · exact ⟨b', rfl⟩
  have hkb : (conesOf 0 fsB)[q]? = some ⟨0 + segStart fsB t, b'⟩ :=
    (conesOf_getElem? 0 fsB q ⟨0 + segStart fsB t, b'⟩).mpr
      ⟨t, htB, hftB, rfl, by rw [← nCones_take_eq fsA fsB hlAB halign t]; exact hq⟩
  rw [conesOf_segsOf hfsB] at hkb
  have hgA : fsA[t]? = some (Seg.cone k.body) := by rw [List.getElem?_eq_getElem htA, hftA]
  have hgB : fsB[t]? = some (Seg.cone b') := by rw [List.getElem?_eq_getElem htB, hftB]
  obtain ⟨ht', eA, eB, pA, pB, hpA, hpB, hcAB, a, ha, hda⟩ := pt t k.body (Or.inl hgA)
  -- the atomic cone `a`
  obtain ⟨hachk, -⟩ := hC _ _ _ ha
  obtain ⟨sla, hsla, hka, hrega, hsinga, hfwda, hbwda⟩ := decZ_some (o := ops P.sig 1)
    (L := LL P.sig 1) (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2)
    (d := (show DiagN (Diag 1) (Rew 1) from a)) hda
  obtain ⟨sla', hsla', hoka⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hachk
  rw [hsla] at hsla'
  obtain rfl := Except.ok.inj hsla'
  have ha1 : (DiagN.cospans (D := Diag 1) (R := Rew 1) a).length = 1 := hka.symm
  have c0 : Diag.check (n := 1) P.sig (sla.getD 0 default) = .ok () := hoka.reg_ok 0 (by omega)
  have c2 : Diag.check (n := 1) P.sig (sla.getD 2 default) = .ok () := hoka.reg_ok 1 (by omega)
  have f0 : (ops P.sig 1).checkR (DiagN.cospans (D := Diag 1) (R := Rew 1) a)[0].fwd
      (sla.getD 0 default) = .ok (sla.getD 1 default) := hoka.fwd_ok 0 (by omega)
  have b0 : (ops P.sig 1).checkR (DiagN.cospans (D := Diag 1) (R := Rew 1) a)[0].bwd
      (sla.getD 2 default) = .ok (sla.getD 1 default) := hoka.bwd_ok 0 (by omega)
  have cy : Diag.check (n := 1) P.sig (sla.getD 1 default) = .ok () :=
    codOK_ops P.sig 1 _ _ _ c0 f0
  have dr0 : decD P.sig 1 (sla.getD 0 default) = some pA.dom := hrega ⟨0, Nat.zero_lt_succ _⟩
  have dr2 : decD P.sig 1 (sla.getD 2 default) = some pB.dom := hrega ⟨1, by show 1 < 2; omega⟩
  have dy : decD P.sig 1 (sla.getD 1 default) = some pA.cod := hsinga ⟨0, by show 0 < 1; omega⟩
  have dyB : decD P.sig 1 (sla.getD 1 default) = some pB.cod := by rw [hcAB]; exact dy
  have df0 : decR P.sig 1 (sla.getD 0 default)
      (DiagN.cospans (D := Diag 1) (R := Rew 1) a)[0].fwd = some pA := hfwda ⟨0, by show 0 < 1; omega⟩
  have db0 : decR P.sig 1 (sla.getD 2 default)
      (DiagN.cospans (D := Diag 1) (R := Rew 1) a)[0].bwd = some pB := hbwda ⟨0, by show 0 < 1; omega⟩
  obtain ⟨hacs, -, hcR0, hdR0⟩ := cone_win_code hL cA hfA dA hfsA hgA hpA c0 cy dr0 dy
  obtain ⟨-, -, hcR1, hdR1⟩ := cone_win_code hL cB hfB dB hfsB hgB hpB c2 cy dr2 dyB
  have eF := (sound_ops hL 1).injM _ _ _ _ _ _ c0 f0 hcR0 df0 hdR0
  have eB := (sound_ops hL 1).injM _ _ _ _ _ _ c2 b0 hcR1 db0 hdR1
  -- the target of `k`
  have hE := ((segsOK_at hsegA t htA).2 k.body hftA).2.1
  obtain ⟨hcc, -⟩ := cospan_check_dec cS hdSA (t := t) (by rw [hcodA]; exact ht') hE
  have hfoA : (D.fwd ⟨j, hj⟩).OK := hDok.fwd_ok ⟨j, hj⟩
  have hsrcA : (D.fwd ⟨j, hj⟩).dom = D.reg (Fin.castSucc ⟨j, hj⟩) := hDok.fwd_src ⟨j, hj⟩
  rcases checkR0_cases hcc with ⟨-, hrs⟩ | ⟨l, hst, -⟩
  · exfalso
    have hdim := coneOf_dim ha
    have e1 := (sing_cast hcodA ⟨t, by rw [hcodA]; exact ht'⟩).symm
    have e2 := hfoA.regC_tgt ⟨t, by rw [hcodA]; omega⟩
    have e3 := hfoA.regC_src ⟨t, by rw [hcodA]; omega⟩
    rw [hrcA] at e2 e3
    have e4 := reg_cast hsrcA ((D.fwd ⟨j, hj⟩).reg ⟨t, by rw [hcodA]; omega⟩)
    have hreg0 := (reg1_typed hN (localTypedD_reg hN hT (Fin.castSucc ⟨j, hj⟩)) _
      (Fin.cast (by rw [hsrcA]) ((D.fwd ⟨j, hj⟩).reg ⟨t, by rw [hcodA]; omega⟩)).isLt).2
    have hcell : (D.sing ⟨j, hj⟩).sing ⟨t, ht'⟩ =
        (D.reg (Fin.castSucc ⟨j, hj⟩)).reg (Fin.cast (by rw [hsrcA])
          ((D.fwd ⟨j, hj⟩).reg ⟨t, by rw [hcodA]; omega⟩)) :=
      e1.trans (hrs.trans (e2.symm.trans (e3.trans e4)))
    rw [hcell, hreg0] at hdim
    cases hdim
  · refine ⟨_, _, l, a, ⟨0 + segStart fsB t, b'⟩, hst, ?_, hkb, ?_, ?_⟩
    · exact (congrArg (fun z : Cell0 => coneOf P z.gen) (sing_cast hcodA _)).trans ha
    · exact (congrArg (DiagN.cospans (D := Cell0) (R := Rew0)) (slicesAux_head hsla)).symm.trans hacs
    · refine List.ext_getElem (ha1.trans rfl) (fun i h1 h2 => ?_)
      obtain rfl : i = 0 := by simp at h2; omega
      show (⟨(DiagN.cospans (D := Diag 1) (R := Rew 1) a)[0].fwd,
        (DiagN.cospans (D := Diag 1) (R := Rew 1) a)[0].bwd⟩ : Cospan (Rew 1)) = _
      exact congrArg₂ Cospan.mk eF eB

end Main

end Diagram.Typing
