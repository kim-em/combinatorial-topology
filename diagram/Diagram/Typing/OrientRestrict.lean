module

public import Diagram.Typing.OrientBubble

/-!
# Diagram.Typing.OrientRestrict — zero-transforming checked codes without cancellation steps

`zeroG g` swaps the positive and zero orientations of an invertible generator `g`. It does not
commute with the checks of `ops sig`: a cancellation step `g → g⁰` becomes `g⁰ → g`, which is
rejected. Codes built from cones over boundaries without `g` contain no cancellation steps of
`g`, so this does not matter for them. This file makes that precise.

* **The restricted operations** `opsS sig g` reject every level-zero incidence between two
  labels of `g` and agree with `ops sig` otherwise. They compose like `ops sig` in both
  directions (`compExtS`), and accept less (`opsExtS`).
* **Zero-transforming is a context operation over `opsS`** (`ctxS`), when `g` is invertible.
* **Reflection.** A code checked by `ops sig` with no incidence into `⟨g, zero⟩` anywhere
  (`KZ`, `KZR`) is checked by `opsS sig g` (`reflS`). The predicate is structural: one level up
  it asks for it of the source and of every leg and witness (`KS`, `KRS`). It holds for codes
  fixed by a relabelling that moves `⟨g, zero⟩` (`kz_of_fix`), and for cones over such diagrams
  (`kz_coneOver`).
* **Corollaries over `ops sig`.** For such codes, zero-transforming commutes with checking and
  composing (`zero_checkR`, `zero_comp`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

/-! ## The restricted operations -/

section Restrict

variable (sig : Signature) (g : Gen)

/-- Level zero with every incidence between two labels of `g` rejected. -/
def ops0S : LevelOps Cell0 Rew0 :=
  { ops0 sig with
    checkR := fun r c => match r with
      | .step a b _ =>
        if a.gen = g ∧ b.gen = g then raise 0 (.dimensionOrder a.gen b.gen)
        else (ops0 sig).checkR r c
      | .id => (ops0 sig).checkR r c }

/-- The restricted operations at every level. -/
def opsS : (n : Nat) → LevelOps (Diag n) (Rew n)
  | 0 => ops0S sig g
  | n + 1 => succOps (opsS n)

variable {sig g}

theorem ops0S_step {a b c : Cell0} {l : Option FrameLabel} :
    (ops0S sig g).checkR (.step a b l) c =
      if a.gen = g ∧ b.gen = g then raise 0 (.dimensionOrder a.gen b.gen)
      else (ops0 sig).checkR (.step a b l) c := rfl

theorem ops0S_checkR {r : Rew0} {c y : Cell0} (h : (ops0S sig g).checkR r c = .ok y) :
    (ops0 sig).checkR r c = .ok y := by
  cases r with
  | id => exact h
  | step a b l =>
    rw [ops0S_step] at h
    split at h
    · simp [raise] at h
    · exact h

variable (sig g)

/-- The restricted operations compose like the full ones, in both directions. -/
theorem compExtS : ∀ n, CompExt (opsS sig g n) (ops sig n) ∧ CompExt (ops sig n) (opsS sig g n)
  | 0 => ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => h⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => h⟩⟩
  | n + 1 => ⟨(compExtS n).1.succ, (compExtS n).2.succ⟩

/-- The restricted operations accept less. -/
theorem opsExtS : ∀ n, OpsExt (opsS sig g n) (ops sig n)
  | 0 => { toCompExt := (compExtS sig g 0).1, checkD := fun _ h => h,
           checkR := fun _ _ _ h => ops0S_checkR h }
  | n + 1 => (opsExtS n).succ

theorem fwdSound_opsS : ∀ n, FwdSound (opsS sig g n)
  | 0 => fun r d s h => fwdSound_ops0 sig r d s (ops0S_checkR h)
  | n + 1 => fwdSound_succOps (opsS sig g n)

theorem bwd_cod_opsS : ∀ n, BwdComplete (opsS sig g n) ∧ CodOK (opsS sig g n)
  | 0 => ⟨fun r a b h => bwdComplete_ops0 sig r a b (ops0S_checkR h),
      fun r a b ha h => codOK_ops0 sig r a b ha (ops0S_checkR h)⟩
  | n + 1 =>
    letI := instInhabitedDiag n
    ⟨bwdComplete_succOps (opsS sig g n),
      codOK_succOps (fwdSound_opsS sig g n) (bwd_cod_opsS n).1⟩

theorem codOK_opsS (n : Nat) : CodOK (opsS sig g n) := (bwd_cod_opsS sig g n).2

end Restrict

/-! ## Zero-transforming over the restricted operations -/

section Zero

variable {sig : Signature} {g : Gen}

theorem zeroG_gen (g : Gen) (c : Cell0) : (zeroG g c).gen = c.gen := by
  unfold zeroG; split <;> simp_all

theorem zeroG_oriOK (hinv : isInvertible sig g = true) (c : Cell0) :
    oriOK sig (zeroG g c) = oriOK sig c := by
  unfold zeroG
  split
  · rename_i h
    obtain ⟨gc, oc⟩ := c; simp only at h; subst h
    unfold oriOK; simp only [hinv, Bool.or_true]
  · rfl

theorem zeroG_cancel {a b : Cell0} (l : Option FrameLabel) (hab : ¬ (a.gen = g ∧ b.gen = g)) :
    isCancel sig (zeroG g a) (zeroG g b) l = isCancel sig a b l := by
  by_cases hb : b.gen = a.gen
  · have ha : a.gen ≠ g := fun h => hab ⟨h, hb.trans h⟩
    have hb' : b.gen ≠ g := hb ▸ ha
    have e1 : zeroG g a = a := by unfold zeroG; simp [ha]
    have e2 : zeroG g b = b := by unfold zeroG; simp [hb']
    rw [e1, e2]
  · unfold isCancel
    have h1 : ((zeroG g b).gen == (zeroG g a).gen) = false := by
      rw [zeroG_gen, zeroG_gen]; simpa using hb
    have h2 : (b.gen == a.gen) = false := by simpa using hb
    rw [h1, h2]; rfl

/-- **Zero-transforming at level zero** is a context operation over the restricted operations. -/
theorem ctxS_r0 (hinv : isInvertible sig g = true) :
    CtxOK (ops0S sig g) (zeroG g) (r0map (zeroG g)) (fun _ => True) where
  fwd := (ctxF_r0 sig (zeroG_inj g)).fwd
  bwd := (ctxF_r0 sig (zeroG_inj g)).bwd
  checkR r x y _ _ h := by
    cases r with
    | id => simp only [ops0S, ops0, Except.ok.injEq] at h; subst h; rfl
    | step a b l =>
      rw [ops0S_step] at h
      by_cases hab : a.gen = g ∧ b.gen = g
      · simp [hab, raise] at h
      rw [ite_eq_right hab] at h
      obtain ⟨hax, hy⟩ := checkR0_step_ok sig h
      subst x y
      obtain ⟨-, ⟨ea, hea⟩, ⟨eb, heb⟩, oa, ob, k⟩ := checkR_step_iff'.mp h
      show (ops0S sig g).checkR (.step (zeroG g a) (zeroG g b) l) (zeroG g a) = .ok (zeroG g b)
      rw [ops0S_step, zeroG_gen, zeroG_gen, ite_eq_right hab]
      refine checkR_step_iff'.mpr ⟨rfl, ⟨ea, by rw [zeroG_gen]; exact hea⟩,
        ⟨eb, by rw [zeroG_gen]; exact heb⟩, by rw [zeroG_oriOK hinv]; exact oa,
        by rw [zeroG_oriOK hinv]; exact ob, ?_⟩
      rw [zeroG_cancel l hab, zeroG_gen, zeroG_gen]; exact k
  checkD x h _ := by
    obtain ⟨⟨e, he⟩, hx⟩ := checkD0_iff.mp h
    exact checkD0_iff.mpr ⟨⟨e, by rw [zeroG_gen]; exact he⟩, by rw [zeroG_oriOK hinv]; exact hx⟩
  qR _ _ _ _ _ := Iff.rfl
  comp x f h k _ _ hc := by
    cases f with
    | id =>
      cases h <;> (simp only [ops0S, ops0, Except.ok.injEq] at hc; subst hc; rfl)
    | step a b l₁ =>
      cases h with
      | id => simp only [ops0S, ops0, Except.ok.injEq] at hc; subst hc; rfl
      | step b' c l₂ =>
        simp only [ops0S, ops0] at hc ⊢
        by_cases hb : b = b'
        · subst hb
          rcases hl : sig.compose? l₁ b.gen l₂ c.gen with _ | l <;> simp [hl, raise] at hc
          subst hc; simp [hl, r0map, zeroG_gen]
        · simp [hb, raise] at hc
  injR := (ctxF_r0 sig (zeroG_inj g)).injR
  idR := rfl

/-- **Zero-transforming at every level** is a context operation over the restricted
operations. -/
theorem ctxS (hinv : isInvertible sig g = true) :
    ∀ n, CtxOK (opsS sig g n) (rlD (zeroG g) n) (rlR (zeroG g) n) (fun _ => True)
  | 0 => ctxS_r0 hinv
  | n + 1 => (ctxS hinv n).succ (fwdSound_opsS sig g n) (codOK_opsS sig g n)

end Zero

/-! ## Reflection -/

section Refl

variable {D R : Type}

/-- A structural predicate on cone bodies: on every source leg, target leg and witness. -/
def BodyK (KR : R → Prop) (b : ConeBody R) : Prop :=
  (∀ x ∈ b.source, KR x.fwd ∧ KR x.bwd) ∧ KR b.target.fwd ∧ KR b.target.bwd ∧
    (∀ r ∈ b.reg, KR r) ∧ ∀ s ∈ b.sing, KR s

/-- A structural predicate one level up, on diagrams: on the source and every leg. -/
def KS (K : D → Prop) (KR : R → Prop) (d : DiagN D R) : Prop :=
  K d.source ∧ ∀ c ∈ d.cospans, KR c.fwd ∧ KR c.bwd

/-- A structural predicate one level up, on rewrites: on every cone body. -/
def KRS (KR : R → Prop) (cones : List (Cone R)) : Prop := ∀ c ∈ cones, BodyK KR c.body

/-- `o` accepts what `o'` accepts, for objects satisfying `K` and rewrites satisfying `KR`, and
they compose alike. Applying a rewrite satisfying `KR` keeps `K`. -/
structure Refl (o o' : LevelOps D R) (K : D → Prop) (KR : R → Prop) : Prop where
  ext : CompExt o' o
  fwdS : FwdSound o
  checkD : ∀ x, o'.checkD x = .ok () → K x → o.checkD x = .ok ()
  checkR : ∀ r x y, o'.checkD x = .ok () → K x → KR r → o'.checkR r x = .ok y →
    o.checkR r x = .ok y
  kf : ∀ r x y, K x → KR r → o'.fwd r x = .ok y → K y
  kb : ∀ r x y, K x → KR r → o'.bwd r x = .ok y → K y

variable {o o' : LevelOps D R}

theorem spliceFwd_mem : ∀ (pos : Nat) (cones : List (Cone R)) (cs cs' : List (Cospan R)),
    spliceFwd o pos cones cs = .ok cs' → ∀ c ∈ cs', c ∈ cs ∨ ∃ k ∈ cones, c = k.body.target
  | _, [], cs, cs', h, c, hc => by
    simp only [spliceFwd, Except.ok.injEq] at h; subst h; exact Or.inl hc
  | pos, k :: cones, cs, cs', h, c, hc => by
    simp only [spliceFwd] at h
    split at h
    · simp [raise] at h
    split at h
    · simp [raise] at h
    split at h
    · simp [raise] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl (List.mem_of_mem_take hc)
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inr ⟨k, List.mem_cons_self .., rfl⟩
    rcases spliceFwd_mem _ cones _ _ htl c hc with hc | ⟨k', hk', e⟩
    · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_drop hc))
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', e⟩

theorem spliceBwd_mem : ∀ (pos : Nat) (cones : List (Cone R)) (cs cs' : List (Cospan R)),
    spliceBwd o pos cones cs = .ok cs' → ∀ c ∈ cs', c ∈ cs ∨ ∃ k ∈ cones, c ∈ k.body.source
  | _, [], cs, cs', h, c, hc => by
    simp only [spliceBwd, Except.ok.injEq] at h; subst h; exact Or.inl hc
  | pos, k :: cones, cs, cs', h, c, hc => by
    simp only [spliceBwd] at h
    split at h
    · simp [raise] at h
    split at h
    · rename_i t rest hd
      split at h
      · simp [raise] at h
      obtain ⟨tl, htl, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact Or.inl (List.mem_of_mem_take hc)
        · exact Or.inr ⟨k, List.mem_cons_self .., hc⟩
      rcases spliceBwd_mem _ cones _ _ htl c hc with hc | ⟨k', hk', e⟩
      · have : c ∈ cs.drop (k.index - pos) := by rw [hd]; exact List.mem_cons_of_mem _ hc
        exact Or.inl (List.mem_of_mem_drop this)
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', e⟩
    · simp [raise] at h

theorem slices_K {K : D → Prop} {KR : R → Prop}
    (kf : ∀ r x y, K x → KR r → o'.fwd r x = .ok y → K y)
    (kb : ∀ r x y, K x → KR r → o'.bwd r x = .ok y → K y) :
    ∀ (cs : List (Cospan R)) (r : D) (sl : List D), slicesAux o' r cs = .ok sl → K r →
      (∀ c ∈ cs, KR c.fwd ∧ KR c.bwd) → ∀ s ∈ sl, K s
  | [], r, sl, h, hr, _, s, hs => by
    simp only [slicesAux, Except.ok.injEq] at h; subst h
    rw [List.mem_singleton.mp hs]; exact hr
  | c :: cs, r, sl, h, hr, hc, s, hs => by
    simp only [slicesAux] at h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hc0 := hc c (List.mem_cons_self ..)
    have ka := kf _ _ _ hr hc0.1 ha
    have kr' := kb _ _ _ ka hc0.2 hr'
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hr
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ka
    exact slices_K kf kb cs r' tl htl kr' (fun x hx => hc x (List.mem_cons_of_mem _ hx)) s hs

/-- Every slice of a checked diagram is checked. -/
theorem slices_checked [Inhabited D] (hf : FwdSound o') (hc : CodOK o') {d : DiagN D R}
    (hd : (succOps o').checkD d = .ok ()) {sl : List D}
    (hsl : slicesAux o' d.source d.cospans = .ok sl) : ∀ s ∈ sl, o'.checkD s = .ok () := by
  obtain ⟨sl', hsl', hok⟩ := checkD_slices hf hd
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hlen := (slicesAux_spec hsl).1
  intro s hs
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
  have e : sl[idx] = sl.getD idx default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  rw [e]
  obtain ⟨i, rfl | rfl⟩ : ∃ i, idx = 2 * i ∨ idx = 2 * i + 1 := ⟨idx / 2, by omega⟩
  · exact hok.reg_ok i (by omega)
  · exact hc _ _ _ (hok.reg_ok i (by omega)) (hok.fwd_ok i (by omega))

variable {K : D → Prop} {KR : R → Prop}

theorem chain_refl [Inhabited D] (H : Refl o o' K KR) {sl : List D}
    (hg : ∀ s ∈ sl, o'.checkD s = .ok () ∧ K s) {ts : D} :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs : List R}, Chain o' sl ts q cs ss rs →
      (∀ s ∈ ss, KR s) → (∀ r ∈ rs, KR r) → Chain o sl ts q cs ss rs := by
  intro q cs ss rs h
  induction h with
  | nil q r h1 h2 =>
    intro _ hr
    have hm := getD_mem_of_lt h1
    exact .nil q r h1 (H.checkR _ _ _ (hg _ hm).1 (hg _ hm).2 (hr r (List.mem_singleton_self _)) h2)
  | cons q c cs s ss r r' rest h1 h2 h3 h4 h5 _ ih =>
    intro hs hr
    have hm := getD_mem_of_lt (l := sl) (i := 2 * q) (by omega)
    have hm' := getD_mem_of_lt (l := sl) (i := 2 * q + 1) (by omega)
    exact .cons q c cs s ss r r' rest h1
      (H.checkR _ _ _ (hg _ hm).1 (hg _ hm).2 (hr r (List.mem_cons_self ..)) h2)
      (H.checkR _ _ _ (hg _ hm').1 (hg _ hm').2 (hs s (List.mem_cons_self ..)) h3)
      (H.ext.comp _ _ _ _ h4) (H.ext.comp _ _ _ _ h5)
      (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
        (fun x hx => hr x (List.mem_cons_of_mem _ hx)))

theorem checkCone_refl [Inhabited D] (H : Refl o o' K KR) {sl : List D}
    (hg : ∀ s ∈ sl, o'.checkD s = .ok () ∧ K s) {c : Cone R} (hk : BodyK KR c.body)
    (h : checkCone o' sl c = .ok ()) : checkCone o sl c = .ok () := by
  obtain ⟨hid, ts, h1, h2, h3, h4, h5⟩ := checkCone_iff.mp h
  obtain ⟨-, -, l3, l4⟩ := h5.lengths
  have hm := getD_mem_of_lt l4
  have hm' := getD_mem_of_lt l3
  obtain ⟨-, kf, kb, kr, ks⟩ := hk
  exact checkCone_iff.mpr ⟨by rw [← isIdentityBody_ext H.ext]; exact hid, ts,
    H.checkR _ _ _ (hg _ hm).1 (hg _ hm).2 kf h1, H.checkR _ _ _ (hg _ hm').1 (hg _ hm').2 kb h2,
    h3, h4, chain_refl H hg h5 ks kr⟩

theorem checkCones_refl [Inhabited D] (H : Refl o o' K KR) {sl : List D}
    (hg : ∀ s ∈ sl, o'.checkD s = .ok () ∧ K s) :
    ∀ (i : Nat) (cones : List (Cone R)), KRS KR cones → checkCones o' sl i cones = .ok () →
      checkCones o sl i cones = .ok ()
  | _, [], _, _ => rfl
  | i, c :: cs, hk, h => by
    simp only [checkCones] at h
    obtain ⟨⟨⟩, h1, h2⟩ := bind_ok.mp h
    rw [withCtx_ok] at h1
    simp only [checkCones, checkCone_refl H hg (hk c (List.mem_cons_self ..)) h1, withCtx,
      checkCones_refl H hg (i + 1) cs (fun x hx => hk x (List.mem_cons_of_mem _ hx)) h2,
      bind, Except.bind]

/-- **Reflection lifts one level up.** -/
theorem Refl.succ (H : Refl o o' K KR) (hf : FwdSound o') (hc : CodOK o') :
    Refl (succOps o) (succOps o') (KS K KR) (KRS KR) where
  ext := H.ext.succ
  fwdS := fwdSound_succOps o
  checkD x hx hk := by
    let _ : Inhabited D := ⟨x.source⟩
    change (do o'.checkD x.source; walkCheck o' 0 x.source x.cospans) = Except.ok () at hx
    obtain ⟨⟨⟩, hu, hw⟩ := bind_ok.mp hx
    obtain ⟨sl, hsl, hok⟩ := (walk_ok_iff hf 0 x.source x.cospans).mp ⟨hu, hw⟩
    have hks := slices_K H.kf H.kb _ _ _ hsl hk.1 hk.2
    have hlen := (slicesAux_spec hsl).1
    have hreg : ∀ i, i ≤ x.cospans.length → o'.checkD (sl.getD (2 * i) default) = .ok () ∧
        K (sl.getD (2 * i) default) :=
      fun i hi => ⟨hok.reg_ok i hi, hks _ (getD_mem_of_lt (by omega))⟩
    have hok' : SliceOK o sl x.cospans :=
      ⟨fun i hi => H.checkD _ (hreg i hi).1 (hreg i hi).2,
        fun i hi => H.checkR _ _ _ (hreg i (by omega)).1 (hreg i (by omega)).2
          (hk.2 _ (List.getElem_mem hi)).1 (hok.fwd_ok i hi),
        fun i hi => H.checkR _ _ _ (hreg (i + 1) (by omega)).1 (hreg (i + 1) (by omega)).2
          (hk.2 _ (List.getElem_mem hi)).2 (hok.bwd_ok i hi)⟩
    have hsl' : slicesAux o x.source x.cospans = .ok sl := by
      rw [slicesAux_congr H.ext.fwd.symm H.ext.bwd.symm]; exact hsl
    obtain ⟨h1, h2⟩ := (walk_ok_iff H.fwdS 0 x.source x.cospans).mpr ⟨sl, hsl', hok'⟩
    change (do o.checkD x.source; walkCheck o 0 x.source x.cospans) = Except.ok ()
    simp only [h1, h2, bind, Except.bind]
  checkR r x y hx hk hr h := by
    let _ : Inhabited D := ⟨x.source⟩
    obtain ⟨sl, hsl, hcs, hcc, hy⟩ := checkR_parts h
    have hc1 := slices_checked hf hc hx hsl
    have hks := slices_K H.kf H.kb _ _ _ hsl hk.1 hk.2
    have hsl' : slicesAux o x.source x.cospans = .ok sl := by
      rw [slicesAux_congr H.ext.fwd.symm H.ext.bwd.symm]; exact hsl
    have hcs' : spliceFwd o 0 r x.cospans = .ok y.cospans := by
      rw [spliceFwd_congr H.ext.dim.symm]; exact hcs
    rw [hy]
    exact checkR_of_parts hsl' hcs'
      (checkCones_refl H (fun s hs => ⟨hc1 s hs, hks s hs⟩) 0 r hr hcc)
  kf r x y hk hr h := by
    change (do let cs ← spliceFwd o' 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hk.1, fun c hc' => ?_⟩
    rcases spliceFwd_mem 0 r _ _ hcs c hc' with hc' | ⟨k, hk', rfl⟩
    · exact hk.2 c hc'
    · exact (hr k hk').2.1 |> fun a => ⟨a, (hr k hk').2.2.1⟩
  kb r x y hk hr h := by
    change (do let cs ← spliceBwd o' 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hk.1, fun c hc' => ?_⟩
    rcases spliceBwd_mem 0 r _ _ hcs c hc' with hc' | ⟨k, hk', hc'⟩
    · exact hk.2 c hc'
    · exact (hr k hk').1 c hc'

end Refl

/-! ## No incidence into `⟨g, zero⟩` -/

section KZ

variable (g : Gen)

/-- No incidence into `⟨g, zero⟩` anywhere in a rewrite. -/
def KZR : (n : Nat) → Rew n → Prop
  | 0, r => ∀ a b l, (show Rew0 from r) = .step a b l → b ≠ ⟨g, .zero⟩
  | n + 1, r => KRS (KZR n) (show List (Cone (Rew n)) from r)

/-- No incidence into `⟨g, zero⟩` anywhere in a diagram. -/
def KZ : (n : Nat) → Diag n → Prop
  | 0, _ => True
  | n + 1, d => KS (KZ n) (KZR g n) (show DiagN (Diag n) (Rew n) from d)

variable {g} {sig : Signature}

theorem refl0 : Refl (ops0S sig g) (ops0 sig) (KZ g 0) (KZR g 0) where
  ext := (compExtS sig g 0).2
  fwdS := fwdSound_opsS sig g 0
  checkD _ h _ := h
  checkR r x y _ _ hr h := by
    cases r with
    | id => exact h
    | step a b l =>
      rw [ops0S_step]
      by_cases hab : a.gen = g ∧ b.gen = g
      · exfalso
        obtain ⟨hax, hy⟩ := checkR0_step_ok sig h
        subst x y
        obtain ⟨-, -, -, -, -, k⟩ := checkR_step_iff'.mp h
        rcases k with k | ⟨k, -⟩
        · apply hr a b l rfl
          simp only [isCancel, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at k
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := k
          obtain ⟨gb, ob⟩ := b
          simp only at h1 h2 ⊢
          rw [h2, h1, hab.1]
        · rw [hab.1, hab.2] at k; exact Nat.lt_irrefl _ k
      · rw [ite_eq_right hab]; exact h
  kf _ _ _ _ _ _ := trivial
  kb _ _ _ _ _ _ := trivial

/-- **Reflection at every level**: a code checked by `ops sig` with no incidence into
`⟨g, zero⟩` is checked by `opsS sig g`. -/
theorem reflS (sig : Signature) (g : Gen) : ∀ n, Refl (opsS sig g n) (ops sig n) (KZ g n) (KZR g n)
  | 0 => refl0
  | n + 1 => (reflS sig g n).succ (fwdSound_ops sig n) (codOK_ops sig n)

theorem fix_of_liftR {R : Type} {ρ : R → R} {cones : List (Cone R)} (h : liftR ρ cones = cones) :
    ∀ c ∈ cones, bmap ρ c.body = c.body := by
  intro c hc
  have := fix_of_map (f := fun c : Cone R => (⟨c.index, bmap ρ c.body⟩ : Cone R)) h c hc
  exact congrArg Cone.body this

theorem cmap_fix {R : Type} {ρ : R → R} {c : Cospan R} (h : cmap ρ c = c) :
    ρ c.fwd = c.fwd ∧ ρ c.bwd = c.bwd := by
  obtain ⟨f, b⟩ := c
  simp only [cmap, Cospan.mk.injEq] at h
  exact h

/-- **Fixed codes have no incidence into `⟨g, zero⟩`**, for a relabelling moving it. -/
theorem kz_of_fix {ρ : Cell0 → Cell0} (hρ : ρ ⟨g, .zero⟩ ≠ ⟨g, .zero⟩) :
    ∀ n, (∀ r, rlR ρ n r = r → KZR g n r) ∧ (∀ d, rlD ρ n d = d → KZ g n d)
  | 0 => by
    refine ⟨fun r h a b l hr hb => ?_, fun _ _ => trivial⟩
    subst hb
    have h' : r0map ρ (show Rew0 from r) = r := h
    rw [hr] at h'
    simp only [r0map, Rew0.step.injEq] at h'
    exact hρ h'.2.1
  | n + 1 => by
    obtain ⟨ihR, ihD⟩ := kz_of_fix hρ n
    refine ⟨fun r h c hc => ?_, fun d h => ?_⟩
    · have hb := fix_of_liftR (ρ := rlR ρ n) h c hc
      rcases hcb : c.body with ⟨src, ⟨tf, tb⟩, reg, sing⟩
      rw [hcb] at hb
      simp only [bmap, cmap, ConeBody.mk.injEq, Cospan.mk.injEq] at hb
      obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := hb
      refine ⟨fun x hx => ?_, ihR _ h2, ihR _ h3, fun x hx => ihR _ (fix_of_map h4 x hx),
        fun x hx => ihR _ (fix_of_map h5 x hx)⟩
      obtain ⟨e1, e2⟩ := cmap_fix (fix_of_map h1 x hx)
      exact ⟨ihR _ e1, ihR _ e2⟩
    · have h' : phiZ (rlD ρ n) (rlR ρ n) (show DiagN (Diag n) (Rew n) from d) = d := h
      have h1 := congrArg DiagN.source h'
      have h2 := congrArg DiagN.cospans h'
      simp only [phiZ] at h1 h2
      refine ⟨ihD _ h1, fun c hc => ?_⟩
      obtain ⟨e1, e2⟩ := cmap_fix (fix_of_map h2 c hc)
      exact ⟨ihR _ e1, ihR _ e2⟩

theorem coneSlices_mem {D R : Type} {co : D → List Height → Except CoreError R} :
    ∀ (xs : List D) (pre : List Height) (p : Nat) (reg : Bool) (rs : List R),
      coneSlices co xs pre p reg = .ok rs → ∀ r ∈ rs, ∃ x ∈ xs, ∃ pre', co x pre' = .ok r
  | [], _, _, _, rs, h, r, hr => by
    simp only [coneSlices, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hr
  | x :: xs, pre, p, reg, rs, h, r, hr => by
    simp only [coneSlices] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    have ih := coneSlices_mem xs pre (p + 1) reg rest hrest
    split at h
    · obtain ⟨r', hr', h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨x, List.mem_cons_self .., _, hr'⟩
      · obtain ⟨y, hy, q, hq⟩ := ih r hr; exact ⟨y, List.mem_cons_of_mem _ hy, q, hq⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨y, hy, q, hq⟩ := ih r hr; exact ⟨y, List.mem_cons_of_mem _ hy, q, hq⟩

/-- **A cone over a diagram with no incidence into `⟨g, zero⟩` has none.** -/
theorem kz_coneOver (sig₀ : Signature) :
    ∀ (n : Nat) (x : Diag n) (lab : List Height → Except CoreError FrameLabel) (pre : List Height)
      (r : Rew n), KZ g n x → coneOver g lab sig₀ n x pre = .ok r → KZR g n r
  | 0, x, lab, pre, r, _, h => by
    simp only [coneOver] at h
    obtain ⟨l, -, h⟩ := bind_ok.mp h
    obtain rfl := Except.ok.inj h
    intro a b l' hr hb
    cases hr
    cases hb
  | k + 1, x, lab, pre, r, hx, h => by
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
    have hks := slices_K (reflS sig₀ g k).kf (reflS sig₀ g k).kb _ _ _ hsl hx.1 hx.2
    have hco : ∀ r ∈ regs ++ sings, KZR g k r := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨y, hy, q, hq⟩ := coneSlices_mem _ _ _ _ _ hregs r hr
        exact kz_coneOver sig₀ k y lab q r (hks y hy) hq
      · obtain ⟨y, hy, q, hq⟩ := coneSlices_mem _ _ _ _ _ hsings r hr
        exact kz_coneOver sig₀ k y lab q r (hks y hy) hq
    intro c hc
    simp only [Rew.mk, List.mem_singleton] at hc
    subst hc
    exact ⟨hx.2, kz_coneOver sig₀ k _ lab _ tf hx.1 htf,
      kz_coneOver sig₀ k _ lab _ tb (hks _ (List.mem_of_getLast? hlast)) htb,
      fun r hr => hco r (List.mem_append_left _ hr), fun r hr => hco r (List.mem_append_right _ hr)⟩

end KZ

/-! ## Zero-transforming over the full operations -/

section ZeroFull

variable {sig : Signature} {g : Gen}

theorem zero_checkD (hinv : isInvertible sig g = true) {n : Nat} {x : Diag n}
    (hx : (ops sig n).checkD x = .ok ()) (hk : KZ g n x) :
    (ops sig n).checkD (rlD (zeroG g) n x) = .ok () :=
  (opsExtS sig g n).checkD _ ((ctxS hinv n).checkD x ((reflS sig g n).checkD x hx hk) trivial)

/-- **Zero-transforming commutes with checking** a rewrite with no incidence into `⟨g, zero⟩`
out of a diagram with none. -/
theorem zero_checkR (hinv : isInvertible sig g = true) {n : Nat} {x y : Diag n} {r : Rew n}
    (hx : (ops sig n).checkD x = .ok ()) (hk : KZ g n x) (hr : KZR g n r)
    (h : (ops sig n).checkR r x = .ok y) :
    (ops sig n).checkR (rlR (zeroG g) n r) (rlD (zeroG g) n x) = .ok (rlD (zeroG g) n y) :=
  (opsExtS sig g n).checkR _ _ _ ((ctxS hinv n).checkR r x y ((reflS sig g n).checkD x hx hk)
    trivial ((reflS sig g n).checkR r x y hx hk hr h))

/-- **Zero-transforming commutes with composing** out of a checked diagram with no incidence
into `⟨g, zero⟩`. -/
theorem zero_comp (hinv : isInvertible sig g = true) {n : Nat} {x : Diag n} {f e h : Rew n}
    (hx : (ops sig n).checkD x = .ok ()) (hk : KZ g n x) (hc : (ops sig n).comp x f e = .ok h) :
    (ops sig n).comp (rlD (zeroG g) n x) (rlR (zeroG g) n f) (rlR (zeroG g) n e) =
      .ok (rlR (zeroG g) n h) :=
  (compExtS sig g n).1.comp _ _ _ _ ((ctxS hinv n).comp x f e h ((reflS sig g n).checkD x hx hk)
    trivial ((compExtS sig g n).2.comp _ _ _ _ hc))

end ZeroFull

end Diagram.Typing
