module

public import Diagram.Typing.ConeSpec
public import Diagram.Internal.CompCheck

/-!
# Diagram.Typing.CheckExt — checks survive extending the signature

`OpsExt o o'` says the level operations `o'` accept everything `o` accepts, with the same
results, and agree on rewriting. Its part about composites alone is `CompExt o o'`, which also
lifts (`CompExt.succ`): composites read no checks. It lifts one level up (`OpsExt.succ`) through walks, cone checks
and composites (`walkCheck_ext`, `checkCones_ext`, `compS_ext`). At level zero it holds when the
signature only grows (`opsExt0`): generator lookups, label checks and label composition find the
same entries. So a code checked over a signature is checked over every extension (`check_ext`).
In particular, an atomic cone, which is checked when compiled, is checked over the final
signature (`coneOf_check`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Internal

variable {D R : Type}

/-- `o'` composes everything `o` composes, with the same results, and agrees on rewriting.
Composites read no checks, so this is all that `compS_ext` needs. -/
structure CompExt (o o' : LevelOps D R) : Prop where
  dim : o.dim = o'.dim
  fwd : o.fwd = o'.fwd
  bwd : o.bwd = o'.bwd
  idR : o.idR = o'.idR
  comp : ∀ x f g h, o.comp x f g = .ok h → o'.comp x f g = .ok h

/-- `o'` accepts everything `o` accepts, with the same results. -/
structure OpsExt (o o' : LevelOps D R) : Prop extends CompExt o o' where
  checkD : ∀ x, o.checkD x = .ok () → o'.checkD x = .ok ()
  checkR : ∀ r x y, o.checkR r x = .ok y → o'.checkR r x = .ok y

variable {o o' : LevelOps D R}

theorem isIdentityBody_ext (H : CompExt o o') : isIdentityBody o = isIdentityBody o' := by
  funext b
  unfold isIdentityBody
  rw [H.idR]
  congr 1

theorem nthE_ext (H : CompExt o o') {α : Type} : nthE (α := α) (o.dim + 1) = nthE (o'.dim + 1) := by
  rw [H.dim]

/-- Cone chains, checked by `o`, are checked by `o'`. -/
theorem chain_ext [Inhabited D] (H : OpsExt o o') {sl : List D} {ts : D} :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs : List R}, Chain o sl ts q cs ss rs →
      Chain o' sl ts q cs ss rs := by
  intro q cs ss rs h
  induction h with
  | nil q r h1 h2 => exact .nil q r h1 (H.checkR _ _ _ h2)
  | cons q c cs s ss r r' rest h1 h2 h3 h4 h5 _ ih =>
    exact .cons q c cs s ss r r' rest h1 (H.checkR _ _ _ h2) (H.checkR _ _ _ h3)
      (H.comp _ _ _ _ h4) (H.comp _ _ _ _ h5) ih

theorem checkCone_ext [Inhabited D] (H : OpsExt o o') {sl : List D} {c : Cone R}
    (h : checkCone o sl c = .ok ()) : checkCone o' sl c = .ok () := by
  obtain ⟨hid, ts, h1, h2, h3, h4, h5⟩ := checkCone_iff.mp h
  exact checkCone_iff.mpr ⟨by rw [← isIdentityBody_ext H.toCompExt]; exact hid, ts, H.checkR _ _ _ h1,
    H.checkR _ _ _ h2, h3, h4, chain_ext H h5⟩

theorem checkCones_ext [Inhabited D] (H : OpsExt o o') {sl : List D} :
    ∀ (i : Nat) (cones : List (Cone R)), checkCones o sl i cones = .ok () →
      checkCones o' sl i cones = .ok ()
  | _, [], _ => rfl
  | i, c :: cs, h => by
    simp only [checkCones] at h
    obtain ⟨⟨⟩, h1, h2⟩ := bind_ok.mp h
    rw [withCtx_ok] at h1
    simp only [checkCones, checkCone_ext H h1, withCtx, checkCones_ext H (i + 1) cs h2,
      bind, Except.bind]

theorem walkCheck_ext (H : OpsExt o o') :
    ∀ (i : Nat) (r : D) (cs : List (Cospan R)), walkCheck o i r cs = .ok () →
      walkCheck o' i r cs = .ok ()
  | _, _, [], _ => rfl
  | i, r, c :: cs, h => by
    simp only [walkCheck] at h
    obtain ⟨s, h1, h⟩ := bind_ok.mp h
    obtain ⟨r', h2, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
    obtain ⟨s', h4, h⟩ := bind_ok.mp h
    rw [withCtx_ok] at h1 h2 h3 h4
    have hs : ¬ (s' ≠ s) := by
      intro hne; rw [ite_eq_left hne] at h; simp [raise, bind, Except.bind] at h
    rw [ite_eq_right hs] at h
    simp only [walkCheck, withCtx, H.checkR _ _ _ h1, ← H.bwd, h2, H.checkD _ h3,
      H.checkR _ _ _ h4, bind, Except.bind]
    rw [ite_eq_right hs]
    exact walkCheck_ext H _ _ _ h


theorem nthE_ok_ext (H : CompExt o o') {α : Type} {l : List α} {i : Nat} {y : α}
    (h : nthE (o.dim + 1) l i = .ok y) : nthE (o'.dim + 1) l i = .ok y := by
  rw [← H.dim]; exact h

theorem segSing_go_ext (H : CompExt o o') {sl : List D} {q : Nat} {gs : R} :
    ∀ (ss : List R) (u : Nat) (out : List R), segSing.go o sl q gs u ss = .ok out →
      segSing.go o' sl q gs u ss = .ok out
  | [], u, out, h => h
  | s :: ss, u, out, h => by
    simp only [segSing.go] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [segSing.go, nthE_ok_ext H hy, H.comp _ _ _ _ hx,
      segSing_go_ext H ss (u + 1) rest hrest, bind, Except.bind, pure, Except.pure]

theorem segSing_ext (H : CompExt o o') {sl : List D} {q : Nat} {gs : R} {f : Seg R}
    {out : List R} (h : segSing o sl q gs f = .ok out) : segSing o' sl q gs f = .ok out := by
  cases f with
  | keep => exact h
  | cone b => exact segSing_go_ext H b.sing 0 out h

theorem blockSing_ext (H : CompExt o o') {sl : List D} :
    ∀ (fs : List (Seg R)) (q : Nat) (gss out : List R), blockSing o sl q fs gss = .ok out →
      blockSing o' sl q fs gss = .ok out
  | [], q, gss, out, h => by
    match gss, h with
    | [], h => exact h
    | _ :: _, h => simp [blockSing, raise] at h
  | f :: fs, q, gss, out, h => by
    match gss, h with
    | [], h => simp [blockSing, raise] at h
    | g :: gss, h =>
      simp only [blockSing] at h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [blockSing, segSing_ext H ha, blockSing_ext H fs _ gss rest hrest, bind,
        Except.bind]
      exact h

theorem regsOf_ext (H : CompExt o o') {sl : List D} (p : Nat) :
    ∀ (j : Nat) (cs : List (Cospan R)) (ss out : List R), regsOf o sl p j cs ss = .ok out →
      regsOf o' sl p j cs ss = .ok out
  | j, c :: cs, s :: ss, out, h => by
    by_cases hn : cs = [] ∧ ss = []
    · obtain ⟨rfl, rfl⟩ := hn
      simp only [regsOf] at h
      obtain ⟨y, hy, h⟩ := bind_ok.mp h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨y', hy', h⟩ := bind_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_ok.mp h
      simp only [regsOf, nthE_ok_ext H hy, nthE_ok_ext H hy', H.comp _ _ _ _ ha,
        H.comp _ _ _ _ hb, bind, Except.bind]
      exact h
    have hn' : cs = [] → ss = [] → False := fun a b => hn ⟨a, b⟩
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn'] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn']
    simp only [nthE_ok_ext H hy, H.comp _ _ _ _ ha, regsOf_ext H p (j + 1) cs ss rest hrest,
      bind, Except.bind]
    exact h
  | j, [], _, out, h => by simp [regsOf, raise] at h
  | j, _ :: _, [], out, h => by simp [regsOf, raise] at h

theorem mergeSegs_ext (H : CompExt o o') {sl : List D} (cs : List (Cospan R)) :
    ∀ (p : Nat) (fs gs out : List (Seg R)), mergeSegs o sl cs p fs gs = .ok out →
      mergeSegs o' sl cs p fs gs = .ok out
  | p, [], [], out, h => h
  | p, f :: fs, .keep :: gs, out, h => by
    simp only [mergeSegs] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [mergeSegs, mergeSegs_ext H cs (p + f.width) fs gs rest hrest, bind, Except.bind]
    exact h
  | p, fs, .cone b :: gs, out, h => by
    rw [mergeSegs.eq_3] at h ⊢
    by_cases hl : (fs.take b.source.length).length < b.source.length
    · simp only [hl, ↓reduceIte, raise, bind, Except.bind, reduceCtorEq] at h
    simp only [hl, ↓reduceIte, bind, Except.bind] at h ⊢
    rcases hb : blockSing o sl p (fs.take b.source.length) b.sing with e | sing <;>
      simp only [hb] at h
    · cases h
    simp only [blockSing_ext H _ _ _ _ hb, ← isIdentityBody_ext H]
    split at h
    · rename_i hw
      simp only [hw, ↓reduceIte]
      rcases hr : mergeSegs o sl cs (p + segsWidth (fs.take b.source.length))
          (fs.drop b.source.length) gs with e | rest <;> simp only [hr] at h
      · cases h
      simp only [hw] at h hr
      simp only [mergeSegs_ext H cs _ _ gs rest hr]
      exact h
    · rename_i hw
      simp only [hw, ↓reduceIte]
      rcases hg : regsOf o sl p 0 ((cs.drop p).take (segsWidth (fs.take b.source.length))) sing
          with e | reg <;> simp only [hg] at h
      · cases h
      rcases hr : mergeSegs o sl cs (p + segsWidth (fs.take b.source.length))
          (fs.drop b.source.length) gs with e | rest <;> simp only [hr] at h
      · cases h
      simp only [regsOf_ext H p 0 _ _ _ hg, mergeSegs_ext H cs _ _ gs rest hr]
      exact h
  | p, _ :: _, [], out, h => by simp [mergeSegs, raise] at h
  | p, [], .keep :: _, out, h => by simp [mergeSegs, raise] at h

/-- Composites computed by `o` are computed by `o'`. -/
theorem compS_ext (H : CompExt o o') {x : DiagN D R} {f g out : List (Cone R)}
    (h : compS o x f g = .ok out) : compS o' x f g = .ok out := by
  unfold compS at h ⊢
  rw [← slicesAux_congr H.fwd H.bwd, ← H.dim]
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  simp only [hsl, bind, Except.bind] at h ⊢
  rcases hfs : segsOf 0 x.cospans.length f with _ | fs
  · simp [hfs, raise] at h
  simp only [hfs, pure, Except.pure] at h ⊢
  rcases hgs : segsOf 0 fs.length g with _ | gs
  · simp [hgs, raise] at h
  simp only [hgs] at h ⊢
  rcases hm : mergeSegs o sl x.cospans 0 fs gs with e | m
  · simp [hm] at h
  simp only [hm] at h
  simp only [mergeSegs_ext H _ _ _ _ _ hm]
  exact h

/-- Agreement on composites lifts one level up. -/
theorem CompExt.succ (H : CompExt o o') : CompExt (succOps o) (succOps o') where
  dim := by simp only [succOps, H.dim]
  fwd := by simp only [succOps, spliceFwd_congr H.dim]
  bwd := by simp only [succOps, spliceBwd_congr H.dim]
  idR := rfl
  comp x f g h h' := compS_ext H h'

/-- **Extension lifts one level up.** -/
theorem OpsExt.succ (H : OpsExt o o') : OpsExt (succOps o) (succOps o') where
  toCompExt := H.toCompExt.succ
  checkD x h := by
    simp only [succOps] at h ⊢
    obtain ⟨⟨⟩, h1, h2⟩ := bind_ok.mp h
    simp only [H.checkD _ h1, walkCheck_ext H _ _ _ h2, bind, Except.bind]
  checkR r x y h := by
    let _ : Inhabited D := ⟨x.source⟩
    simp only [succOps] at h ⊢
    rw [← slicesAux_congr H.fwd H.bwd, ← spliceFwd_congr H.dim]
    obtain ⟨sl, h1, h⟩ := bind_ok.mp h
    obtain ⟨cs, h2, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
    simp only [h1, h2, checkCones_ext H _ _ h3, bind, Except.bind]
    exact h

section Sig

variable {sig sig' : Signature}

theorem find?_ext (H : SigExt sig sig') {g : Gen} {e : GenEntry} (h : sig.find? g = some e) :
    sig'.find? g = some e := by
  obtain ⟨l, hl⟩ := H.1
  unfold Signature.find? at h ⊢
  rw [← hl, List.find?_append, h]
  rfl

theorem findGen_ext (H : SigExt sig sig') {g : Gen} {e : GenEntry} (h : findGen sig g = .ok e) :
    findGen sig' g = .ok e := by
  unfold findGen at h ⊢
  rcases hf : sig.find? g with _ | e'
  · rw [hf] at h; cases h
  rw [hf] at h
  rw [find?_ext H hf]
  exact h

theorem checkLabel_ext (H : SigExt sig sig') {a b : Gen} {l : Option FrameLabel}
    (h : checkLabel sig a b l = .ok ()) : checkLabel sig' a b l = .ok () := by
  unfold checkLabel at h ⊢
  obtain ⟨e, he, h⟩ := bind_ok.mp h
  rw [findGen_ext H he]
  exact h

theorem compose?_ext (H : SigExt sig sig') {l₁ l₂ : Option FrameLabel} {mid tgt : Gen}
    {l : Option FrameLabel} (h : sig.compose? l₁ mid l₂ tgt = some l) :
    sig'.compose? l₁ mid l₂ tgt = some l := by
  obtain ⟨k, hk⟩ := H.2
  unfold Signature.compose? at h ⊢
  rw [← hk, List.find?_append]
  rcases hf : sig.rules.find? _ with _ | r
  · rw [hf] at h; cases h
  rw [hf] at h
  exact h

theorem isInvertible_ext (H : SigExt sig sig') {g : Gen} (h : ∃ e, findGen sig g = .ok e) :
    isInvertible sig' g = isInvertible sig g := by
  obtain ⟨e, he⟩ := h
  unfold findGen at he
  rcases hf : sig.find? g with _ | e'
  · rw [hf] at he; cases he
  unfold isInvertible; rw [hf, find?_ext H hf]

theorem oriOK_ext (H : SigExt sig sig') {c : Cell0} (h : ∃ e, findGen sig c.gen = .ok e) :
    oriOK sig' c = oriOK sig c := by
  unfold oriOK; rw [isInvertible_ext H h]

theorem isCancel_ext (H : SigExt sig sig') {a b : Cell0} {l : Option FrameLabel}
    (h : ∃ e, findGen sig a.gen = .ok e) : isCancel sig' a b l = isCancel sig a b l := by
  unfold isCancel; rw [isInvertible_ext H h]

/-- **Level zero accepts more over a larger signature.** -/
theorem opsExt0 (H : SigExt sig sig') : OpsExt (ops0 sig) (ops0 sig') where
  dim := rfl
  fwd := rfl
  bwd := rfl
  idR := rfl
  checkD c h := by
    obtain ⟨⟨e, he⟩, ho⟩ := checkD0_iff.mp h
    exact checkD0_iff.mpr ⟨⟨e, findGen_ext H he⟩, by rw [oriOK_ext H ⟨e, he⟩]; exact ho⟩
  checkR r c y h := by
    cases r with
    | id => exact h
    | step a b l =>
      obtain ⟨hac, hy⟩ := checkR0_step_ok sig h
      subst hac hy
      obtain ⟨-, ⟨ea, hea⟩, ⟨eb, heb⟩, oa, ob, k⟩ := checkR_step_iff'.mp h
      refine checkR_step_iff'.mpr ⟨rfl, ⟨ea, findGen_ext H hea⟩, ⟨eb, findGen_ext H heb⟩,
        by rw [oriOK_ext H ⟨ea, hea⟩]; exact oa, by rw [oriOK_ext H ⟨eb, heb⟩]; exact ob, ?_⟩
      rw [isCancel_ext H ⟨ea, hea⟩]
      rcases k with k | ⟨d, k⟩
      · exact Or.inl k
      · exact Or.inr ⟨d, checkLabel_ext H k⟩
  comp x f g h h' := by
    cases f with
    | id => exact h'
    | step a b l₁ =>
      cases g with
      | id => exact h'
      | step b' c l₂ =>
        simp only [ops0] at h' ⊢
        by_cases hb : b ≠ b'
        · simp [hb, raise] at h'
        simp only [hb, ↓reduceIte] at h' ⊢
        by_cases hac : a = c
        · simpa [hac] using h'
        simp only [hac, ↓reduceIte] at h' ⊢
        rcases hc : sig.compose? l₁ b.gen l₂ c.gen with _ | l
        · rw [hc] at h'; cases h'
        rw [hc] at h'
        rw [compose?_ext H hc]
        exact h'

/-- **Checks survive extending the signature**, in every dimension. -/
theorem opsExt (H : SigExt sig sig') : ∀ n, OpsExt (ops sig n) (ops sig' n)
  | 0 => opsExt0 H
  | n + 1 => (opsExt H n).succ

theorem check_ext (H : SigExt sig sig') {n : Nat} {d : Diag n} (h : d.check sig = .ok ()) :
    d.check sig' = .ok () :=
  (opsExt H n).checkD d h

/-- Targets do not read the signature. -/
theorem tgt_sig (sig sig' : Signature) {n : Nat} (d : Diag (n + 1)) :
    d.tgt sig = d.tgt sig' := by
  unfold Diag.tgt; rw [slices_sig sig sig' d]

end Sig

/-- **Atomic cones are checked over the final signature.** -/
theorem coneOf_check {P : CheckedPres} {g : Gen} {n : Nat} {cg : Diag (n + 1)}
    (h : coneOf P g = some ⟨n + 1, cg⟩) : cg.check P.sig = .ok () := by
  obtain ⟨s, t, e, rows, sig₀, hc, hext⟩ := coneOf_succ h
  obtain ⟨-, -, hck, -⟩ := compileCell_inv hc
  exact check_ext hext hck

end Diagram.Typing
