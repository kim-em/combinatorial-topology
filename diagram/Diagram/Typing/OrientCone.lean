module

public import Diagram.Typing.Orient
public import Diagram.Typing.ConeBdry
public import Diagram.Typing.CheckCtx
public import Diagram.Internal.Cod

/-!
# Diagram.Typing.OrientCone — the inverse of an atomic cone is typed

`invConeTyped`: for a presentation with lawful labels and typed declared boundaries, the inverse
(`invD`) of the atomic cone of an invertible generator is typed in the sense of `LocalTypedI`.
It is the analogue of `conesTyped_of_boundaries` for the negative orientation.

* **Relabelling.** An injective map `ρ` on labels that keeps generators acts on codes at every
  level (`rlD`, `rlR`), and commutes with applying, checking and composing rewrites
  (`ctxOK_rl`, a `CtxOK` operation). Applying rewrites alone needs only injectivity
  (`ctxF_rl`). A checked code all of whose generators `ρ` fixes is fixed (`fixes_rl`,
  `rl_check`).
* **The inverse cone.** `flipG g` reverses the orientation of the labels of `g`. The legs of an
  atomic cone are cones over its boundaries, which do not mention `g`, so negating them above
  the cone's dimension is relabelling by `flipG g` (`oriAbove_coneOver`). So the inverse cone is
  the target with the relabelled legs swapped, and it is checked (`invD_check`), with target the
  source of the cone (`invD_tgt`) and apex the generator negatively oriented (`invD_apex`).
* **Typing.** The apex is typed: its neighbourhood is the whole diagram and its reference code is
  the inverse cone itself. Every other point lies in the part over an iterated boundary of the
  source or target, which is typed (`pointTypedD_end`), and is positively oriented.

The bubble of an invertible generator is typed once checked in `OrientBubble`. It uses
`ctxF_rl` (applying rewrites commutes with any injective relabelling) and the general form of
`oriAbove_coneOver`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

/-! ## Relabelling codes -/

section Relabel

variable (ρ : Cell0 → Cell0)

/-- A relabelling on `0`-rewrites. -/
def r0map : Rew0 → Rew0
  | .id => .id
  | .step a b l => .step (ρ a) (ρ b) l

mutual
/-- A relabelling on `n`-rewrites. -/
def rlR : (n : Nat) → Rew n → Rew n
  | 0, r => (r0map ρ (show Rew0 from r) : Rew0)
  | n + 1, r => (liftR (rlR n) (show List (Cone (Rew n)) from r) : List (Cone (Rew n)))

/-- A relabelling on `n`-diagrams. -/
def rlD : (n : Nat) → Diag n → Diag n
  | 0, c => (ρ (show Cell0 from c) : Cell0)
  | n + 1, d => (phiZ (rlD n) (rlR n) (show DiagN (Diag n) (Rew n) from d) :
      DiagN (Diag n) (Rew n))
end

theorem rlR_zero (r : Rew 0) : rlR ρ 0 r = r0map ρ r := rfl
theorem rlR_succ (n : Nat) (r : Rew (n + 1)) : rlR ρ (n + 1) r = liftR (rlR ρ n) r := rfl
theorem rlD_zero (c : Diag 0) : rlD ρ 0 c = ρ c := rfl
theorem rlD_succ (n : Nat) (d : Diag (n + 1)) : rlD ρ (n + 1) d = phiZ (rlD ρ n) (rlR ρ n) d :=
  rfl

variable {ρ}

/-- **Applying rewrites commutes with any injective relabelling** at level zero. No check is
involved, so nothing is assumed about orientations or cancellation steps; the predicate `False`
makes the checking fields vacuous. -/
theorem ctxF_r0 (sig : Signature) (hi : Function.Injective ρ) :
    CtxOK (ops0 sig) ρ (r0map ρ) (fun _ => False) where
  fwd r x y h := by
    cases r with
    | id => simp only [ops0, Except.ok.injEq] at h; subst h; rfl
    | step a b l =>
      simp only [ops0] at h
      by_cases hx : a = x
      · subst hx; simp only [ite_true, Except.ok.injEq] at h; subst h
        simp [r0map, ops0]
      · simp [hx, raise] at h
  bwd r x y h := by
    cases r with
    | id => simp only [ops0, Except.ok.injEq] at h; subst h; rfl
    | step a b l =>
      simp only [ops0] at h
      by_cases hx : b = x
      · subst hx; simp only [ite_true, Except.ok.injEq] at h; subst h
        simp [r0map, ops0]
      · simp [hx, raise] at h
  checkR _ _ _ _ h := h.elim
  checkD _ _ h := h.elim
  qR _ _ _ _ _ := Iff.rfl
  comp _ _ _ _ _ h := h.elim
  injR r s h := by
    cases r <;> cases s <;> simp only [r0map, Rew0.step.injEq, reduceCtorEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hi h1, hi h2, h3⟩
  idR := rfl

/-- **Applying rewrites commutes with any injective relabelling**, at every level. -/
theorem ctxF_rl (sig : Signature) (hi : Function.Injective ρ) :
    ∀ n, CtxOK (ops sig n) (rlD ρ n) (rlR ρ n) (fun _ => False)
  | 0 => ctxF_r0 sig hi
  | n + 1 => (ctxF_rl sig hi n).succ (fwdSound_ops sig n) (codOK_ops sig n)

/-- **Relabelling at level zero** is a context operation, for an injective relabelling that keeps
generators. -/
theorem ctxOK_r0 (sig : Signature) (hg : ∀ c, (ρ c).gen = c.gen) (hi : Function.Injective ρ)
    (ho : ∀ c, (∃ e, findGen sig c.gen = .ok e) → oriOK sig (ρ c) = oriOK sig c)
    (hk : ∀ a b l, (∃ e, findGen sig a.gen = .ok e) → isCancel sig (ρ a) (ρ b) l = isCancel sig a b l) :
    CtxOK (ops0 sig) ρ (r0map ρ) (fun _ => True) where
  fwd := (ctxF_r0 sig hi).fwd
  bwd := (ctxF_r0 sig hi).bwd
  checkR r x y _ _ h := by
    cases r with
    | id => simp only [ops0, Except.ok.injEq] at h; subst h; rfl
    | step a b l =>
      obtain ⟨hax, hy⟩ := checkR0_step_ok sig h
      subst x y
      obtain ⟨-, ⟨ea, hea⟩, ⟨eb, heb⟩, oa, ob, k⟩ := checkR_step_iff'.mp h
      show (ops0 sig).checkR (.step (ρ a) (ρ b) l) (ρ a) = .ok (ρ b)
      refine checkR_step_iff'.mpr ⟨rfl, ⟨ea, by rw [hg]; exact hea⟩, ⟨eb, by rw [hg]; exact heb⟩,
        by rw [ho a ⟨ea, hea⟩]; exact oa, by rw [ho b ⟨eb, heb⟩]; exact ob, ?_⟩
      rw [hk a b l ⟨ea, hea⟩, hg, hg]; exact k
  checkD x h _ := by
    obtain ⟨⟨e, he⟩, hx⟩ := checkD0_iff.mp h
    exact checkD0_iff.mpr ⟨⟨e, by rw [hg]; exact he⟩, by rw [ho x ⟨e, he⟩]; exact hx⟩
  qR _ _ _ _ _ := Iff.rfl
  comp x f g h _ _ hc := by
    cases f with
    | id =>
      cases g <;> (simp only [ops0, Except.ok.injEq] at hc; subst hc; rfl)
    | step a b l₁ =>
      cases g with
      | id => simp only [ops0, Except.ok.injEq] at hc; subst hc; rfl
      | step b' c l₂ =>
        simp only [ops0] at hc ⊢
        by_cases hb : b = b'
        · subst hb
          by_cases hac : a = c
          · subst hac; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at hc
            subst hc; simp [r0map]
          have hac' : ρ a ≠ ρ c := fun e => hac (hi e)
          rcases hl : sig.compose? l₁ b.gen l₂ c.gen with _ | l <;> simp [hl, raise, hac] at hc
          subst hc; simp [hl, r0map, hg, hac']
        · simp [hb, raise] at hc
  injR r s h := by
    cases r <;> cases s <;> simp only [r0map, Rew0.step.injEq, reduceCtorEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hi h1, hi h2, h3⟩
  idR := rfl

/-- **Relabelling at every level** is a context operation. -/
theorem ctxOK_rl (sig : Signature) (hg : ∀ c, (ρ c).gen = c.gen) (hi : Function.Injective ρ)
    (ho : ∀ c, (∃ e, findGen sig c.gen = .ok e) → oriOK sig (ρ c) = oriOK sig c)
    (hk : ∀ a b l, (∃ e, findGen sig a.gen = .ok e) → isCancel sig (ρ a) (ρ b) l = isCancel sig a b l) :
    ∀ n, CtxOK (ops sig n) (rlD ρ n) (rlR ρ n) (fun _ => True)
  | 0 => ctxOK_r0 sig hg hi ho hk
  | n + 1 => (ctxOK_rl sig hg hi ho hk n).succ (fwdSound_ops sig n) (codOK_ops sig n)

end Relabel

/-! ## Fixed codes -/

section Fix

variable {D R : Type}

/-- `φ` and `ρ` fix every checked object, and every rewrite checked out of a fixed object. -/
structure Fixes (o : LevelOps D R) (φ : D → D) (ρ : R → R) : Prop where
  checkD : ∀ x, o.checkD x = .ok () → φ x = x
  checkR : ∀ r x y, o.checkD x = .ok () → o.checkR r x = .ok y → φ x = x → ρ r = r

theorem map_fix {α : Type} {f : α → α} : ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a (List.mem_cons_self ..),
      map_fix fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem fix_of_map {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact fix_of_map h.2 x hx

variable {o : LevelOps D R} {φ : D → D} {ρ : R → R}

/-- The source blocks of spliced cones are blocks of the spliced cospans. -/
theorem spliceFwd_src : ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceFwd o pos cones cs = .ok cs' → ∀ c ∈ cones, ∀ x ∈ c.body.source, x ∈ cs
  | [], _, _, _, _, c, hc, _, _ => by simp at hc
  | c :: cones, pos, cs, cs', h, c', hc', x, hx => by
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h
    have h3e : (cs.drop (c.index - pos)).take c.body.source.length = c.body.source := by
      simpa using h3
    obtain ⟨tl, htl, -⟩ := bind_ok.mp h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [← h3e] at hx
      exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    · exact List.mem_of_mem_drop (List.mem_of_mem_drop
        (spliceFwd_src cones _ _ _ htl c' hc' x hx))

theorem walkCheck_fix (F : Fixes o φ ρ) :
    ∀ (i : Nat) (r : D) (cs : List (Cospan R)), o.checkD r = .ok () → φ r = r →
      walkCheck o i r cs = .ok () → cs.map (cmap ρ) = cs
  | _, _, [], _, _, _ => rfl
  | i, r, c :: cs, hr, hfr, h => by
    simp only [walkCheck] at h
    obtain ⟨s, h1, h⟩ := bind_ok.mp h
    obtain ⟨r', h2, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
    obtain ⟨s', h4, h⟩ := bind_ok.mp h
    rw [withCtx_ok] at h1 h2 h3 h4
    have hs : ¬ (s' ≠ s) := by
      intro hne; rw [ite_eq_left hne] at h; simp [raise, bind, Except.bind] at h
    rw [ite_eq_right hs] at h
    have hfr' := F.checkD _ h3
    rw [List.map_cons, walkCheck_fix F _ r' cs h3 hfr' h]
    simp only [cmap, F.checkR _ _ _ hr h1 hfr, F.checkR _ _ _ h3 h4 hfr']

theorem chain_fix [Inhabited D] (F : Fixes o φ ρ) {sl : List D} (hg : GoodSl o (fun _ => True) sl)
    (hsl : ∀ x ∈ sl, φ x = x) {ts : D} :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs : List R}, Chain o sl ts q cs ss rs →
      (∀ s ∈ ss, ρ s = s) ∧ ∀ r ∈ rs, ρ r = r := by
  intro q cs ss rs h
  induction h with
  | nil q r h1 h2 =>
    have hm := getD_mem_of_lt h1
    refine ⟨by simp, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact F.checkR _ _ _ (hg _ hm).1 h2 (hsl _ hm)
  | cons q c cs s ss r r' rest h1 h2 h3 _ _ _ ih =>
    have hm := getD_mem_of_lt (l := sl) (i := 2 * q) (by omega)
    have hm' := getD_mem_of_lt (l := sl) (i := 2 * q + 1) (by omega)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact F.checkR _ _ _ (hg _ hm').1 h3 (hsl _ hm')
      · exact ih.1 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact F.checkR _ _ _ (hg _ hm).1 h2 (hsl _ hm)
      · exact ih.2 x hx

theorem checkCone_fix [Inhabited D] (F : Fixes o φ ρ) {sl : List D}
    (hg : GoodSl o (fun _ => True) sl) (hsl : ∀ x ∈ sl, φ x = x) {c : Cone R}
    (h : checkCone o sl c = .ok ()) (hsrc : ∀ x ∈ c.body.source, cmap ρ x = x) :
    (⟨c.index, bmap ρ c.body⟩ : Cone R) = c := by
  obtain ⟨-, ts, h1, h2, -, -, h5⟩ := checkCone_iff.mp h
  obtain ⟨-, -, l3, l4⟩ := h5.lengths
  have hm := getD_mem_of_lt l4
  have hm' := getD_mem_of_lt l3
  obtain ⟨hs, hr⟩ := chain_fix F hg hsl h5
  obtain ⟨i, ⟨src, ⟨tf, tb⟩, reg, sing⟩⟩ := c
  simp only [bmap, cmap, map_fix hsrc, map_fix hs, map_fix hr,
    F.checkR _ _ _ (hg _ hm).1 h1 (hsl _ hm), F.checkR _ _ _ (hg _ hm').1 h2 (hsl _ hm')]

/-- **Fixed codes one level up.** -/
theorem Fixes.succ (F : Fixes o φ ρ) (H : CtxOK o φ ρ (fun _ => True)) (hf : FwdSound o)
    (hc : CodOK o) : Fixes (succOps o) (phiZ φ ρ) (liftR ρ) where
  checkD x h := by
    change (do o.checkD x.source; walkCheck o 0 x.source x.cospans) = _ at h
    obtain ⟨⟨⟩, h1, h2⟩ := bind_ok.mp h
    have e := walkCheck_fix F 0 _ _ h1 (F.checkD _ h1) h2
    obtain ⟨src, cs⟩ := x
    simp only [phiZ, F.checkD _ h1] at e ⊢
    rw [e]
  checkR r x y hx h hfx := by
    let _ : Inhabited D := ⟨x.source⟩
    obtain ⟨sl, hsl, hcs, hcc, -⟩ := checkR_parts h
    have hg := goodSl_of_check H hf hc hx trivial hsl
    have hfs : x.source = φ x.source := by
      conv_lhs => rw [← hfx]
      rfl
    have hcsf : x.cospans.map (cmap ρ) = x.cospans := by
      conv_rhs => rw [← hfx]
      rfl
    have hsl' : sl.map φ = sl := by
      have := slicesAux_mapC H _ _ _ hsl
      rw [← hfs, hcsf, hsl] at this
      exact (Except.ok.inj this).symm
    refine map_fix fun c hc' => checkCone_fix F hg (fix_of_map hsl') (checkCones_mem hcc c hc')
      fun z hz => fix_of_map hcsf z (spliceFwd_src r 0 _ _ hcs c hc' z hz)

end Fix

/-! ## Fixed relabellings -/

section FixRel

variable {ρ : Cell0 → Cell0} {sig : Signature}

theorem findGen_some {g : Gen} {e : GenEntry} (h : findGen sig g = .ok e) :
    sig.find? g = some e := by
  unfold findGen at h
  split at h
  · rename_i e' he; obtain rfl := Except.ok.inj h; exact he
  · cases h

/-- At level zero, a relabelling fixing the generators of the signature fixes checked codes. -/
theorem fixes_r0 (hfix : ∀ c e, sig.find? c.gen = some e → ρ c = c) :
    Fixes (ops0 sig) ρ (r0map ρ) where
  checkD c h := by
    obtain ⟨⟨e, he⟩, -⟩ := checkD0_iff.mp h
    exact hfix c e (findGen_some he)
  checkR r x y _ h _ := by
    cases r with
    | id => rfl
    | step a b l =>
      obtain ⟨hax, hy⟩ := checkR0_step_ok sig h
      subst x y
      obtain ⟨-, ⟨e₁, h1⟩, ⟨e₂, h2⟩, -⟩ := checkR_step_iff'.mp h
      simp only [r0map, hfix a e₁ (findGen_some h1), hfix b e₂ (findGen_some h2)]

/-- A relabelling that fixes the generators of the signature keeps orientations allowed. -/
theorem fix_oriOK (hfix : ∀ c e, sig.find? c.gen = some e → ρ c = c) (c : Cell0)
    (hc : ∃ e, findGen sig c.gen = .ok e) : oriOK sig (ρ c) = oriOK sig c := by
  obtain ⟨e, he⟩ := hc; rw [hfix c e (findGen_some he)]

/-- A relabelling that fixes the generators of the signature keeps cancellation steps. -/
theorem fix_cancel (hg : ∀ c, (ρ c).gen = c.gen) (hfix : ∀ c e, sig.find? c.gen = some e → ρ c = c)
    (a b : Cell0) (l : Option FrameLabel) (ha : ∃ e, findGen sig a.gen = .ok e) :
    isCancel sig (ρ a) (ρ b) l = isCancel sig a b l := by
  obtain ⟨e, he⟩ := ha
  rw [hfix a e (findGen_some he)]
  by_cases hb : b.gen = a.gen
  · rw [hfix b e (by rw [hb]; exact findGen_some he)]
  · unfold isCancel
    have : ((ρ b).gen == a.gen) = false := by rw [hg]; simpa using hb
    have h2 : (b.gen == a.gen) = false := by simpa using hb
    rw [this, h2]; rfl

theorem fixes_rl (hg : ∀ c, (ρ c).gen = c.gen) (hi : Function.Injective ρ)
    (hfix : ∀ c e, sig.find? c.gen = some e → ρ c = c) :
    ∀ n, Fixes (ops sig n) (rlD ρ n) (rlR ρ n)
  | 0 => fixes_r0 hfix
  | n + 1 => (fixes_rl hg hi hfix n).succ
      (ctxOK_rl sig hg hi (fix_oriOK hfix) (fix_cancel hg hfix) n) (fwdSound_ops sig n)
      (codOK_ops sig n)

/-- **A checked code is fixed** by a relabelling that fixes the generators of the signature. -/
theorem rl_check (hg : ∀ c, (ρ c).gen = c.gen) (hi : Function.Injective ρ)
    (hfix : ∀ c e, sig.find? c.gen = some e → ρ c = c) {n : Nat} {d : Diag n}
    (h : d.check sig = .ok ()) : rlD ρ n d = d :=
  (fixes_rl hg hi hfix n).checkD d h

end FixRel

/-! ## Flipping a generator -/

/-- Reverse the orientation of the labels of `g`. -/
def flipG (g : Gen) (c : Cell0) : Cell0 := if c.gen = g then ⟨g, c.ori * .neg⟩ else c

theorem flipG_gen (g : Gen) (c : Cell0) : (flipG g c).gen = c.gen := by
  unfold flipG; split <;> simp_all

theorem flipG_inj (g : Gen) : Function.Injective (flipG g) := by
  intro a b h
  obtain ⟨ga, oa⟩ := a; obtain ⟨gb, ob⟩ := b
  unfold flipG at h
  by_cases ha : ga = g <;> by_cases hb : gb = g <;> simp only [ha, hb, ↓reduceIte] at h
  · subst ha hb
    simp only [Cell0.mk.injEq, true_and] at h
    cases oa <;> cases ob <;> first | rfl | cases h
  · subst ha; simp only [Cell0.mk.injEq] at h; exact absurd h.1.symm hb
  · subst hb; simp only [Cell0.mk.injEq] at h; exact absurd h.1 ha
  · exact h

theorem flipG_cancel (sig : Signature) (g : Gen) (a b : Cell0) (l : Option FrameLabel) :
    isCancel sig (flipG g a) (flipG g b) l = isCancel sig a b l :=
  isCancel_inj (flipG_gen g) (flipG_inj g) a b l

/-- Flipping `g` keeps orientations allowed when `g` is invertible or not in the signature. -/
theorem flipG_oriOK {sig : Signature} {g : Gen}
    (hgs : isInvertible sig g = true ∨ ∀ e ∈ sig.gens, e.gen ≠ g) (c : Cell0)
    (hc : ∃ e, findGen sig c.gen = .ok e) : oriOK sig (flipG g c) = oriOK sig c := by
  unfold flipG
  split
  · rename_i h
    rcases hgs with hi | hf
    · obtain ⟨gc, oc⟩ := c; simp only at h; subst h
      unfold oriOK; simp only [hi, Bool.or_true]
    · obtain ⟨e, he⟩ := hc
      obtain ⟨hm, hq⟩ := findGen_ok he
      exact absurd (hq.trans h) (hf e hm)
  · rfl

theorem coneSlices_eq {D R : Type} {co : D → List Height → Except CoreError R} {A B : R → R} :
    ∀ (xs : List D) (pre : List Height) (p : Nat) (reg : Bool) (rs : List R),
      coneSlices co xs pre p reg = .ok rs →
      (∀ x ∈ xs, ∀ pre r, co x pre = .ok r → A r = B r) → rs.map A = rs.map B
  | [], _, _, _, rs, h, _ => by
    simp only [coneSlices, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | x :: xs, pre, p, reg, rs, h, hc => by
    simp only [coneSlices] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    have ih := coneSlices_eq xs pre (p + 1) reg rest hrest
      fun y hy => hc y (List.mem_cons_of_mem _ hy)
    split at h
    · obtain ⟨r, hr, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [List.map_cons, hc x (List.mem_cons_self ..) _ _ hr, ih]
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ih

/-- **Transforming a cone over a diagram without `g`** by `o` above its dimension is relabelling
by any injective `ρ` that sends `⟨g, pos⟩` to `⟨g, pos * o⟩` and fixes the diagram: its only
labels above that dimension are `g`'s, positive. -/
theorem oriAbove_coneOver (sig₀ : Signature) (g : Gen) {ρ : Cell0 → Cell0}
    (hi : Function.Injective ρ) {o : Orientation} (hρ : ρ ⟨g, .pos⟩ = ⟨g, .pos * o⟩)
    (d : Nat) (hd : d < g.dim) :
    ∀ (k : Nat) (x : Diag k) (lab : List Height → Except CoreError FrameLabel) (pre : List Height)
      (r : Rew k), rlD ρ k x = x → coneOver g lab sig₀ k x pre = .ok r →
      oriAbove o d k r = rlR ρ k r
  | 0, x, lab, pre, r, hx, h => by
    simp only [coneOver] at h
    obtain ⟨l, -, h⟩ := bind_ok.mp h
    obtain rfl := Except.ok.inj h
    have hx' : ρ x = x := hx
    show (Rew0.step x (if d < g.dim then ⟨g, Orientation.pos * o⟩ else ⟨g, .pos⟩) (some l) :
      Rew0) = Rew0.step (ρ x) (ρ ⟨g, .pos⟩) (some l)
    rw [hx', hρ]
    simp [hd]
  | k + 1, x, lab, pre, r, hx, h => by
    have H := ctxF_rl sig₀ hi k
    simp only [coneOver] at h
    obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
    split at h
    swap
    · simp [raise, bind, Except.bind] at h
    rename_i last hlast
    obtain ⟨last', hl', h⟩ := bind_ok.mp h
    obtain rfl : last = last' := Except.ok.inj hl'
    obtain ⟨tf, htf, h⟩ := bind_ok.mp h
    obtain ⟨tb, htb, h⟩ := bind_ok.mp h
    obtain ⟨regs, hregs, h⟩ := bind_ok.mp h
    obtain ⟨sings, hsings, h⟩ := bind_ok.mp h
    obtain rfl := Except.ok.inj h
    have hx' : phiZ (rlD ρ k) (rlR ρ k) (show DiagN (Diag k) (Rew k) from x) =
        x := hx
    have hsrc : rlD ρ k (show DiagN (Diag k) (Rew k) from x).source =
        (show DiagN (Diag k) (Rew k) from x).source := by
      conv_rhs => rw [← hx']
      rfl
    have hcs : (show DiagN (Diag k) (Rew k) from x).cospans.map (cmap (rlR ρ k)) =
        (show DiagN (Diag k) (Rew k) from x).cospans := by
      conv_rhs => rw [← hx']
      rfl
    have hsl' : sl.map (rlD ρ k) = sl := by
      have := slicesAux_mapC H _ _ _ hsl
      rw [hsrc, hcs, hsl] at this
      exact (Except.ok.inj this).symm
    have hslf := fix_of_map hsl'
    have hco : ∀ y ∈ sl, ∀ pre r, coneOver g lab sig₀ k y pre = .ok r →
        oriAbove o d k r = rlR ρ k r :=
      fun y hy pre r hr => oriAbove_coneOver sig₀ g hi hρ d hd k y lab pre r (hslf y hy) hr
    have e1 := oriAbove_coneOver sig₀ g hi hρ d hd k _ lab _ tf hsrc htf
    have e2 := oriAbove_coneOver sig₀ g hi hρ d hd k _ lab _ tb
      (hslf last (List.mem_of_getLast? hlast)) htb
    have e3 := coneSlices_eq _ _ _ _ _ hregs hco
    have e4 := coneSlices_eq _ _ _ _ _ hsings hco
    show ([_] : List (Cone (Rew k))) = liftR (rlR ρ k) [_]
    simp only [liftR, List.map_cons, List.map_nil, bmap, cmap, e1, e2, e3, e4, hcs]


/-! ## What compilation records about a cone's boundaries -/

section Compile

theorem liftE_ok' {α : Type} {k : CoreError → PresErrorKind} {x : Except CoreError α} {a : α}
    (h : liftE k x = .ok a) : x = .ok a := by
  cases x <;> simp_all [liftE]

/-- A declaration compiled to a positive-dimensional cone has boundaries checked over the
signature before it. -/
theorem compileDecl_cell {sig : Signature} {i : Nat} {decl : GenDecl} {sig' : Signature}
    {n : Nat} {d : Diag (n + 1)} (h : compileDecl sig i decl = .ok (sig', some ⟨n + 1, d⟩)) :
    ∃ s t e rows, decl.bdry = some ⟨n, s, t⟩ ∧ s.check sig = .ok () ∧ t.check sig = .ok () ∧
      compileCell sig ⟨i, n + 1⟩ n s t decl.invertible = .ok (e, rows, d) ∧
      sig' = { gens := sig.gens ++ [e], rules := sig.rules ++ rows } := by
  unfold compileDecl at h
  split at h
  · split at h <;> simp [pure, Except.pure] at h
  · rename_i n' s t hb
    simp only [bind, Except.bind] at h
    repeat' (split at h)
    all_goals try (cases h; done)
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hn, hd⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl : n' = n := by omega
    obtain rfl := eq_of_heq hd
    have h1 := liftE_ok' ‹liftE _ (Diag.check sig s) = _›
    have h2 := liftE_ok' ‹liftE _ (Diag.check sig t) = _›
    exact ⟨s, t, _, _, hb, h1, h2, ‹compileCell _ _ _ _ _ _ = _›, rfl⟩

/-- Compiling declaration `i` adds generators with id `i` only. -/
theorem compileDecl_ids {sig : Signature} {i : Nat} {decl : GenDecl} {sig' : Signature}
    {dg : Option (Σ n, Diag n)} (h : compileDecl sig i decl = .ok (sig', dg))
    (hs : ∀ e ∈ sig.gens, e.gen.id < i) : ∀ e ∈ sig'.gens, e.gen.id < i + 1 := by
  rcases compileDecl_inv h with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨_, _, _, e', _, _, -, -, hc, rfl, -⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Nat.lt_succ_of_lt (hs e he)
    · simp only [List.mem_singleton] at he; subst he; exact Nat.lt_succ_self _
  · exact fun e he => Nat.lt_succ_of_lt (hs e he)
  · have hg := (compileCell_inv hc).1
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact Nat.lt_succ_of_lt (hs e he)
    · simp only [List.mem_singleton] at he; subst he; rw [hg]; exact Nat.lt_succ_self _

theorem compileAux_fresh : ∀ (ds : List GenDecl) (sig : Signature)
    (diags : List (Option (Σ n, Diag n))) (i : Nat) (c : Compiled),
    (∀ e ∈ sig.gens, e.gen.id < i) → compileAux sig diags i ds = .ok c →
    ∃ rest, c.diags = diags ++ rest ∧ ∀ j dg, rest[j]? = some dg → ∃ decl sig₀ sig₁,
      ds[j]? = some decl ∧ compileDecl sig₀ (i + j) decl = .ok (sig₁, dg) ∧
      ∀ e ∈ sig₀.gens, e.gen.id < i + j
  | [], sig, diags, i, c, _, h => by
    simp only [compileAux, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, fun j dg h => by simp at h⟩
  | d :: ds, sig, diags, i, c, hs, h => by
    unfold compileAux at h
    split at h
    · rename_i sig' dg hd
      obtain ⟨rest, hc, hj⟩ :=
        compileAux_fresh ds sig' (diags ++ [dg]) (i + 1) c (compileDecl_ids hd hs) h
      refine ⟨dg :: rest, by simp [hc], ?_⟩
      intro j dg' hj'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
        subst hj'
        exact ⟨d, sig, sig', rfl, hd, by simpa using hs⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj'
        obtain ⟨decl, s₀, s₁, h1, h2, h3⟩ := hj j dg' hj'
        exact ⟨decl, s₀, s₁, by simpa using h1,
          by rw [show i + (j + 1) = i + 1 + j by omega]; exact h2,
          by rw [show i + (j + 1) = i + 1 + j by omega]; exact h3⟩
    · cases h

/-- **What compilation records about a positive-dimensional cone**: its legs are cones over
boundaries checked over a signature without the generator. -/
theorem coneOf_fresh {P : CheckedPres} {g : Gen} {n : Nat} {cg : Diag (n + 1)}
    (h : coneOf P g = some ⟨n + 1, cg⟩) : ∃ sig₀ s t ls lt fwd bwd,
      s.check sig₀ = .ok () ∧ t.check sig₀ = .ok () ∧ (∀ e ∈ sig₀.gens, e.gen ≠ g) ∧
      coneOver g ls sig₀ n s [] = .ok fwd ∧ coneOver g lt sig₀ n t [] = .ok bwd ∧
      cg = Diag.mk s [⟨fwd, bwd⟩] ∧ cg.tgt P.sig = .ok t ∧ g.dim = n + 1 := by
  unfold coneOf at h
  split at h
  · rename_i c hgc
    split at h
    · rename_i hdim
      obtain rfl := Option.some.inj h
      have hv := P.valid
      unfold Presentation.compile at hv
      rcases hc : compileAux { gens := [] } [] 0 P.pres.gens with e | c
      · rw [hc] at hv; cases hv
      rw [hc] at hv
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨-, hd⟩ := hv
      obtain ⟨rest, hcd, hj⟩ := compileAux_fresh _ _ _ _ c (by simp) hc
      rw [← hd, hcd, List.nil_append] at hgc
      obtain ⟨decl, sig₀, sig₁, -, hdecl, hfr⟩ := hj g.id _ hgc
      rw [Nat.zero_add] at hdecl hfr
      obtain ⟨s, t, e, rows, -, hs, ht, hcc, -⟩ := compileDecl_cell hdecl
      obtain ⟨-, ⟨ls, lt, fwd, bwd, hf, hb, rfl⟩, -, htg, -⟩ := compileCell_inv hcc
      have hg : (⟨g.id, n + 1⟩ : Gen) = g := by cases g; simp_all
      rw [hg] at hf hb
      exact ⟨sig₀, s, t, ls, lt, fwd, bwd, hs, ht,
        fun e he hge => absurd (hfr e he) (by rw [hge]; exact Nat.lt_irrefl _), hf, hb, rfl,
        (tgt_sig _ _ _).trans htg, by rw [← hg]⟩
    · cases h
  · cases h

end Compile

/-! ## The inverse cone -/

section Inverse

/-- An `n`-diagram whose iterated singular slice along the centre is the label `c`. -/
def CodeApexC (sig : Signature) (c : Cell0) : (n : Nat) → Diag n → Prop
  | 0, x => x = c
  | n + 1, d => ∃ k s₁, (show DiagN (Diag n) (Rew n) from d).cospans = [k] ∧
      (ops sig n).fwd k.fwd (show DiagN (Diag n) (Rew n) from d).source = .ok s₁ ∧
      CodeApexC sig c n s₁

/-- Decoded, the apex shape has one cospan along the centre, labelled `c`. -/
theorem apex_denseC (sig : Signature) (c : Cell0) : ∀ (n : Nat) (d : Diag n) (Z : (LL sig n).Obj),
    CodeApexC sig c n d → decD sig n d = some Z →
      ApexShape sig n Z ∧ labelAt sig n d (center n) = some c
  | 0, d, Z, hA, _ => ⟨trivial, by simp only [CodeApexC] at hA; subst hA; rfl⟩
  | n + 1, d, Z, ⟨k, s₁, hcs, hf, hA⟩, hX => by
    let _ := instInhabitedDiag n
    obtain ⟨sl, hsl, hk, -, hsing, -, -⟩ := decZ_some (o := ops sig n) (L := LL sig n)
      (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) hX
    rw [hcs] at hsl hk
    simp only [slicesAux, hf, bind, Except.bind] at hsl
    rcases hb : (ops sig n).bwd k.bwd s₁ with e | r'
    · rw [hb] at hsl; cases hsl
    rw [hb] at hsl
    obtain rfl : [_, s₁, r'] = sl := Except.ok.inj hsl
    have h1 : (show Zigzag (LL sig n) from Z).len = 1 := hk
    have hs := hsing ⟨0, by rw [hk]; simp⟩
    simp only [Nat.mul_zero, Nat.zero_add] at hs
    obtain ⟨hA', hl⟩ := apex_denseC sig c n s₁ _ hA hs
    refine ⟨⟨h1, hA'⟩, ?_⟩
    rw [center_succ]
    simp only [labelAt, sliceAt, Diag.slices]
    rw [hcs]
    simp only [slicesAux, hf, hb, bind, Except.bind, pure, Except.pure]
    exact hl

/-- Relabelling carries the apex along. -/
theorem codeApex_rl {ρ : Cell0 → Cell0} (sig : Signature) (hi : Function.Injective ρ)
    (g : Gen) :
    ∀ (n : Nat) (d : Diag n), CodeApex sig g n d → CodeApexC sig (ρ ⟨g, .pos⟩) n (rlD ρ n d)
  | 0, d, hA => by simp only [CodeApex] at hA; subst hA; rfl
  | n + 1, d, ⟨k, s₁, hcs, hf, hA⟩ => by
    refine ⟨cmap (rlR ρ n) k, rlD ρ n s₁, ?_, ?_, codeApex_rl sig hi g n s₁ hA⟩
    · show ((show DiagN (Diag n) (Rew n) from d).cospans.map (cmap (rlR ρ n))) = _
      rw [hcs]; rfl
    · exact (ctxF_rl sig hi n).fwd _ _ _ hf

theorem flipG_apex (g : Gen) : flipG g ⟨g, .pos⟩ = ⟨g, .neg⟩ := by simp [flipG]; rfl

theorem bwdComplete_ops (sig : Signature) (n : Nat) : BwdComplete (ops sig n) :=
  (bwd_cod_ops sig n).1

variable {P : CheckedPres}

/-- **The inverse of an atomic cone**: the target, with the legs relabelled by `flipG g` and
swapped. When `g` is invertible in the signature it is checked, it goes from the target of the
cone to its source, and its apex is `g` negatively oriented. -/
theorem invD_spec {g : Gen} {n : Nat} {cg : Diag (n + 1)} (h : coneOf P g = some ⟨n + 1, cg⟩)
    (hinv : isInvertible P.sig g = true) :
    ∃ s t ic, cg.src = s ∧ cg.tgt P.sig = .ok t ∧ invD P.sig cg = .ok ic ∧
      ic.check P.sig = .ok () ∧ ic.src = t ∧ ic.tgt P.sig = .ok s ∧
      CodeApexC P.sig ⟨g, .neg⟩ (n + 1) ic := by
  obtain ⟨sig₀, s, t, ls, lt, F, Bw, hs0, ht0, hfr, hF, hB, rfl, htg, hdim⟩ := coneOf_fresh h
  have hfix : ∀ c e, sig₀.find? c.gen = some e → flipG g c = c := by
    intro c e he
    have hm := List.mem_of_find?_eq_some he
    have hq : e.gen = c.gen := by simpa using List.find?_some he
    unfold flipG
    rw [ite_eq_right_iff.mpr]
    intro hc; exact absurd (hq.trans hc) (hfr e hm)
  have hsf : rlD (flipG g) n s = s := rl_check (flipG_gen g) (flipG_inj g) hfix hs0
  have htf : rlD (flipG g) n t = t := rl_check (flipG_gen g) (flipG_inj g) hfix ht0
  have hd : n < g.dim := by omega
  have eF : oriT .neg n F = rlR (flipG g) n F :=
    oriAbove_coneOver sig₀ g (flipG_inj g) (o := .neg) (flipG_apex g) n hd n s ls [] F hsf hF
  have eB : oriT .neg n Bw = rlR (flipG g) n Bw :=
    oriAbove_coneOver sig₀ g (flipG_inj g) (o := .neg) (flipG_apex g) n hd n t lt [] Bw htf hB
  have H := ctxOK_rl P.sig (flipG_gen g) (flipG_inj g) (flipG_oriOK (Or.inl hinv))
    (fun a b l _ => flipG_cancel P.sig g a b l) n
  have hck := coneOf_check h
  change (do (ops P.sig n).checkD s; walkCheck (ops P.sig n) 0 s [⟨F, Bw⟩]) = .ok () at hck
  obtain ⟨⟨⟩, hcs, hw⟩ := bind_ok.mp hck
  simp only [walkCheck] at hw
  obtain ⟨S, h1, hw⟩ := bind_ok.mp hw
  obtain ⟨t', h2, hw⟩ := bind_ok.mp hw
  obtain ⟨⟨⟩, h3, hw⟩ := bind_ok.mp hw
  obtain ⟨S', h4, hw⟩ := bind_ok.mp hw
  rw [withCtx_ok] at h1 h2 h3 h4
  have hS : S' = S := by
    by_contra hne; rw [ite_eq_left hne] at hw; simp [raise, bind, Except.bind] at hw
  subst hS
  have f1 := fwdSound_ops P.sig n _ _ _ h1
  have ht' : t' = t := by
    unfold Diag.tgt Diag.slices at htg
    simp only [Diag.mk, slicesAux, f1, h2, bind, Except.bind, pure, Except.pure,
      List.getLast?_cons_cons, List.getLast?_singleton] at htg
    exact Except.ok.inj htg
  subst ht'
  have k1 : (ops P.sig n).checkR (rlR (flipG g) n Bw) t' = .ok (rlD (flipG g) n S') := by
    have := H.checkR Bw t' S' h3 trivial h4; rwa [htf] at this
  have k2 : (ops P.sig n).bwd (rlR (flipG g) n F) (rlD (flipG g) n S') = .ok s := by
    have := H.bwd F S' s (bwdComplete_ops P.sig n F s S' h1); rwa [hsf] at this
  have k3 : (ops P.sig n).checkR (rlR (flipG g) n F) s = .ok (rlD (flipG g) n S') := by
    have := H.checkR F s S' hcs trivial h1; rwa [hsf] at this
  have g1 := fwdSound_ops P.sig n _ _ _ k1
  refine ⟨s, t', Diag.mk t' [⟨rlR (flipG g) n Bw, rlR (flipG g) n F⟩], rfl, htg, ?_, ?_, rfl,
    ?_, ?_⟩
  · unfold invD
    rw [htg]
    simp only [Diag.mk, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_nil, cospanInv, eF, eB, bind, Except.bind, pure, Except.pure]
  · let c' : Cospan (Rew n) := ⟨rlR (flipG g) n Bw, rlR (flipG g) n F⟩
    change (do (ops P.sig n).checkD t'; walkCheck (ops P.sig n) 0 t' [c']) = .ok ()
    simp only [c', walkCheck, withCtx, k1, k2, hcs, k3, h3, bind, Except.bind, ne_eq,
      not_true_eq_false, ↓reduceIte]
  · unfold Diag.tgt Diag.slices
    simp only [Diag.mk, slicesAux, g1, k2, bind, Except.bind, pure, Except.pure,
      List.getLast?_cons_cons, List.getLast?_singleton]
  · obtain ⟨c, s₁, hc1, hc2, hc3⟩ := coneOver_apex sig₀ P.sig g n s ls [] F Bw hF
    obtain rfl : (⟨F, Bw⟩ : Cospan (Rew n)) = c := List.singleton_inj.mp hc1
    have : s₁ = S' := Except.ok.inj (hc2.symm.trans f1)
    subst this
    refine ⟨⟨rlR (flipG g) n Bw, rlR (flipG g) n F⟩, rlD (flipG g) n s₁, rfl, g1, ?_⟩
    have := codeApex_rl P.sig (flipG_inj g) g n s₁ hc3
    rwa [flipG_apex] at this


/-- **The inverse of the atomic cone of an invertible generator is typed**, for every
presentation with lawful labels whose declared boundaries are typed. The apex is the generator
negatively oriented; its neighbourhood is the whole diagram and its reference code is the
inverse cone itself. Every other point lies in the part over an iterated boundary of the
cone's target or source, which is typed (`pointTypedD_end`), and is positively oriented. -/
theorem invConeTyped (hL : LabelLawful P.sig) (hB : BoundariesTyped P) {inv : Gen → Bool}
    {g : Gen} {n : Nat} {cg : Diag (n + 1)} (hc : coneOf P g = some ⟨n + 1, cg⟩)
    (hi : inv g = true) (hinv : isInvertible P.sig g = true) {ic : Diag (n + 1)}
    (h : invD P.sig cg = .ok ic) :
    LocalTypedI P inv (n + 1) ic := by
  obtain ⟨s, t, ic', hs, ht, hic, hck, hsrc, htgt, hA⟩ := invD_spec hc hinv
  rw [h] at hic
  obtain rfl := Except.ok.inj hic
  obtain ⟨D, hD, hok⟩ := decD_sound hL (n + 1) hck
  obtain ⟨decl, hdecl, s', t', hb, hs', ht'⟩ := coneOf_bdry hc
  obtain rfl : s' = s := hs'.symm.trans hs
  obtain rfl : t' = t := Except.ok.inj (ht'.symm.trans ht)
  obtain ⟨hst, htt⟩ := hB decl hdecl _ hb
  have hS0 : LocalTypedD P n ((show Zigzag (LL P.sig n) from D).reg 0) := by
    have := decD_src hD
    rw [hsrc] at this
    exact (localTyped_iff_D P n this).mp htt
  have hT0 : LocalTypedD P n ((show Zigzag (LL P.sig n) from D).reg (Fin.last _)) :=
    (localTyped_iff_D P n (decD_tgt hD htgt)).mp hst
  obtain ⟨hS, hlab⟩ := apex_denseC P.sig ⟨g, .neg⟩ (n + 1) _ D hA hD
  have hglob := (glob_dec P.sig (n + 1)).1 _ _ hD
  intro p hp
  have hp' := (mem_points_iff (n + 1) hD p).mp hp
  rcases apex_points (n + 1) D hS p hp' with rfl | ⟨k, i, q, hk, rfl⟩
  · -- the apex
    have hI := idOK_iter (lawful_labLevel hL) (n + 1)
    refine ⟨⟨g, .neg⟩, hlab, ⟨n + 1, ic⟩, ?_, D, D, ?_, rfl⟩
    · simp [refsI, hc, refsOf, hi, h, Except.toOption]
    · unfold sidesR
      simp only [hD, nbhd_center hL (n + 1) D hok hS, hI.res D hok, idTo,
        Option.bind_eq_bind, Option.bind_some, ↓reduceDIte]
      rfl
  -- every other point is typed and positively oriented
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  have hX := (vEnd_glob P.sig m (i == 1) hL k).1 D hok hglob
  have hpt : PointTypedD P (m + k + 1) D _ := pointTypedD_end hL m (bdE_ok m _ k D hok) ?_
    (i == 1) (m + k + 1) (by omega) hX (inImg_end hL m k D hok hS i q hp')
  · obtain ⟨⟨c, hc', hpos⟩, N, G, hsd, hnf⟩ := hpt
    have hl := (labelAt_eq_labD _ hD _).trans hc'
    rw [← sides_eq_sidesD P _ hD] at hsd
    rcases hx : coneOf P c.gen with _ | x
    · simp [sides, hl, hx] at hsd
    refine ⟨c, hl, x, by rw [refsI_pos P inv hpos, hx]; simp, N, G, ?_, hnf⟩
    rw [sidesR_cone P _ _ _ hl hx]; exact hsd
  -- the boundary is typed
  cases k with
  | zero =>
    show LocalTypedD P m ((show Zigzag (LL P.sig m) from D).reg (endF (i == 1) _))
    by_cases hi1 : i = 1
    · have e1 : endF (i == 1) (show Zigzag (LL P.sig m) from D) = Fin.last _ :=
        Fin.ext (by simp [endF, endH, hi1])
      rw [e1]; exact hT0
    · have e1 : endF (i == 1) (show Zigzag (LL P.sig m) from D) = 0 :=
        Fin.ext (by simp [endF, endH, hi1])
      rw [e1]; exact hS0
  | succ k => exact bdE_typed hL m _ k _ hS0

end Inverse

end Diagram.Typing
