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

end Window

end Diagram.Typing
