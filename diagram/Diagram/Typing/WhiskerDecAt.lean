module

public import Diagram.Typing.WhiskerAt
public import Diagram.Typing.WhiskerDecL
public import Diagram.Typing.Tensor

/-!
# Diagram.Typing.WhiskerDecAt — whiskering along the `m`-boundary, for codes

Whiskering an `N`-diagram code by an `(m+1)`-diagram code `w` along the `m`-boundary
(`whiskerLA m w N`, `whiskerRA m w N`): at dimension `m + 1` it is composition with `w`; above
it the source is whiskered and every rewrite is shifted by `|w|` at dimension `m + 1` (left) or
left alone (right). Decoding commutes with it (`decD_whiskerLA`, `decD_whiskerRA`): at the first
level by `decD_comp` and `decZM_prepend'`/`decZM_append'`, above it by `LiftHyp.succ`. With the
dense results this gives `localTyped_whiskerLA` and `localTyped_whiskerRA`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Code operations -/

section Ops

variable (m : Nat)

/-- Left whiskering by `w : Diag (m + 1)` along the `m`-boundary, in every dimension. -/
def whiskerLA (w : Diag (m + 1)) : (N : Nat) → Diag N → Diag N
  | 0, d => d
  | N + 1, d =>
    if h : N = m then (by subst h; exact Diag.comp w d)
    else if m < N then Diag.mk (whiskerLA w N d.src)
      (d.cospans.map (Cospan.shift N (innerOffset w.cospans.length (N - m - 1))))
    else d

/-- Right whiskering by `w : Diag (m + 1)` along the `m`-boundary, in every dimension. -/
def whiskerRA (w : Diag (m + 1)) : (N : Nat) → Diag N → Diag N
  | 0, d => d
  | N + 1, d =>
    if h : N = m then (by subst h; exact Diag.comp d w)
    else if m < N then Diag.mk (whiskerRA w N d.src) d.cospans
    else d

theorem whiskerLA_base (w : Diag (m + 1)) (d : Diag (m + 1)) :
    whiskerLA m w (m + 1) d = Diag.comp w d := by simp [whiskerLA]

theorem whiskerLA_succ (w : Diag (m + 1)) {N : Nat} (hN : m + 1 ≤ N) (d : Diag (N + 1)) :
    whiskerLA m w (N + 1) d = Diag.mk (whiskerLA m w N d.src)
      (d.cospans.map (Cospan.shift N (innerOffset w.cospans.length (N - m - 1)))) := by
  simp [whiskerLA, show N ≠ m by omega, show m < N by omega]

theorem whiskerRA_base (w : Diag (m + 1)) (d : Diag (m + 1)) :
    whiskerRA m w (m + 1) d = Diag.comp d w := by simp [whiskerRA]

theorem whiskerRA_succ (w : Diag (m + 1)) {N : Nat} (hN : m + 1 ≤ N) (d : Diag (N + 1)) :
    whiskerRA m w (N + 1) d = Diag.mk (whiskerRA m w N d.src) d.cospans := by
  simp [whiskerRA, show N ≠ m by omega, show m < N by omega]

/-- Side conditions at level `m + 1`, lifted (every slice and leg satisfies them). -/
def upP {L : Level} (P0 : ((L.iter (m + 1)).Obj → Prop) × ((L.iter (m + 1)).Mor → Prop)) :
    (n : Nat) → ((L.iter n).Obj → Prop) × ((L.iter n).Mor → Prop)
  | 0 => (fun _ => True, fun _ => True)
  | n + 1 => if h : n = m then h ▸ P0 else (POz (upP P0 n).1 (upP P0 n).2, PMz (upP P0 n).1 (upP P0 n).2)

theorem upP_base {L : Level} (P0 : ((L.iter (m + 1)).Obj → Prop) × ((L.iter (m + 1)).Mor → Prop)) :
    upP m P0 (m + 1) = P0 := by simp [upP]

theorem upP_succ {L : Level} (P0 : ((L.iter (m + 1)).Obj → Prop) × ((L.iter (m + 1)).Mor → Prop))
    {n : Nat} (hn : m + 1 ≤ n) :
    upP m P0 (n + 1) = (POz (upP m P0 n).1 (upP m P0 n).2, PMz (upP m P0 n).1 (upP m P0 n).2) := by
  simp [upP, show n ≠ m by omega]; rfl

end Ops

theorem Rew.shift_nil : ∀ (n : Nat) (r : Rew n), Rew.shift n [] r = r
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- At dimension `m + 1`, a shift by `[k]` moves every cone up. -/
theorem shift_one_eq (m k : Nat) (r : Rew (m + 1)) :
    Rew.shift (m + 1) (innerOffset k 0) r = shiftC k (show List (Cone (Rew m)) from r) := by
  show (List.map _ (show List (Cone (Rew m)) from r)) = _
  unfold shiftC
  congr 1
  funext c
  obtain ⟨i, ⟨s, t, rg, sg⟩⟩ := c
  have e : (Rew.shift m [] : Rew m → Rew m) = fun x => x := funext (Rew.shift_nil m)
  simp only [e]
  congr
  · exact List.map_id' s
  · exact List.map_id' rg
  · exact List.map_id' sg

/-! ## Facts about codes at one level -/

section Facts

variable {sig : Signature}

theorem src_decD {m : Nat} {x : Diag (m + 1)} {X : (LL sig (m + 1)).Obj}
    (hX : decD sig (m + 1) x = some X) : decD sig m x.src = some (X.reg 0) := by
  let _ := instInhabitedDiag m
  obtain ⟨sl, hsl, -, hreg, -⟩ := decZ_some (o := ops sig m) (L := LL sig m)
    (dO := (dec sig m).1) (dM := (dec sig m).2) (d := (show DiagN (Diag m) (Rew m) from x)) hX
  have e := hreg 0
  simp only [Fin.val_zero, Nat.mul_zero] at e
  rw [slicesAux_head hsl] at e
  exact e

theorem tgt_exists {m : Nat} {x : Diag (m + 1)} {X : (LL sig (m + 1)).Obj}
    (hX : decD sig (m + 1) x = some X) : ∃ t, x.tgt sig = .ok t := by
  let _ := instInhabitedDiag m
  obtain ⟨sl, hsl, -⟩ := decZ_some (o := ops sig m) (L := LL sig m)
    (dO := (dec sig m).1) (dM := (dec sig m).2) (d := (show DiagN (Diag m) (Rew m) from x)) hX
  have hl := (slicesAux_spec hsl).1
  obtain ⟨t, ht⟩ : ∃ t, sl.getLast? = some t := by
    cases h : sl.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at h; subst h; simp at hl
    | some t => exact ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  simp only [Diag.tgt, Diag.slices]
  change (slicesAux (ops sig m) x.src x.cospans >>= _) = _
  have hsl' : slicesAux (ops sig m) x.src x.cospans = .ok sl := hsl
  rw [hsl']
  simp only [bind, Except.bind, ht]
  rfl

/-- The code junction from the dense junction, for checked codes. -/
theorem junction_of_dec (hL : LabelLawful sig) {m : Nat} {w x : Diag (m + 1)}
    (hwc : w.check sig = .ok ()) (hxc : x.check sig = .ok ())
    {W X : (LL sig (m + 1)).Obj} (hw : decD sig (m + 1) w = some W)
    (hx : decD sig (m + 1) x = some X)
    (hj : W.reg (Fin.last _) = X.reg 0) : w.tgt sig = .ok x.src := by
  obtain ⟨t, ht⟩ := tgt_exists hw
  rw [ht]
  congr 1
  refine (sound_ops hL m).injO t x.src (W.reg (Fin.last _)) (check_tgt hwc ht) (check_src hxc)
    (decD_tgt hw ht) ?_
  rw [hj]; exact src_decD hx

/-- Regular components of decoded checked rewrites are identities on their regular slices, so
both ends agree there. -/
theorem decR_reg_eq (hL : LabelLawful sig) {m : Nat} {x y : Diag (m + 1)} {r : Rew (m + 1)}
    (hx : (ops sig (m + 1)).checkD x = .ok ()) (hr : (ops sig (m + 1)).checkR r x = .ok y)
    {f : (LL sig (m + 1)).Mor} (hf : (dec sig (m + 1)).2 x r = some f) (i : Fin (f.cod.len + 1)) :
    f.cod.reg i = f.dom.reg (f.reg i) ∧
      f.regC i = (LL sig m).id (f.dom.reg (f.reg i)) := by
  let _ := instInhabitedDiag m
  obtain ⟨g, hg, hok, -, -⟩ := (sound_ops hL (m + 1)).mor x r y hx hr
  obtain rfl := some_inj_eq hg hf
  obtain ⟨_, _, _, _, _, _, _, _, _, hreg, _, hregC⟩ := decZM_some (o := ops sig m)
    (L := LL sig m) (dO := (dec sig m).1) (dM := (dec sig m).2)
    (d := (show DiagN (Diag m) (Rew m) from x)) hg
  have hok' : ZMap.OK g := hok
  have e := hok'.regC_tgt i
  rw [hregC] at e
  rw [((lawful_labLevel hL).iter m).tgt_id] at e
  refine ⟨e.symm.trans ?_, ?_⟩
  · rw [hreg]
  · rw [hregC, hreg]

end Facts

/-! ## The first level -/

section First

variable {sig : Signature} (m : Nat)

/-- The junction of left whiskering at level `m + 1`, on objects. -/
def POLm (W : Zigzag (LL sig m)) (X : Zigzag (LL sig m)) : Prop := W.reg (Fin.last _) = X.reg 0

/-- The junction on maps, with identity regular components. -/
def PMLm (W : Zigzag (LL sig m)) (f : ZMap (LL sig m)) : Prop :=
  POLm m W f.dom ∧ POLm m W f.cod ∧ ∀ i, f.regC i = (LL sig m).id (f.dom.reg (f.reg i))

/-- The junction of right whiskering at level `m + 1`, on objects. -/
def PORm (W : Zigzag (LL sig m)) (X : Zigzag (LL sig m)) : Prop := X.reg (Fin.last _) = W.reg 0

/-- The junction on maps, with identity regular components. -/
def PMRm (W : Zigzag (LL sig m)) (f : ZMap (LL sig m)) : Prop :=
  PORm m W f.dom ∧ PORm m W f.cod ∧ ∀ i, f.regC i = (LL sig m).id (f.dom.reg (f.reg i))

/-- The slices of a checked code: decoded, with decoded identities on its singular slices. -/
theorem slices_dec (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) :
    ∃ slw, slicesAux (ops sig m) w.src w.cospans = .ok slw ∧ slw.length = 2 * W.len + 1 ∧
      (∀ j : Fin W.len, (dec sig m).1 (slw.getD (2 * j.val + 1) default) = some (W.sing j)) ∧
      (∀ j : Fin W.len, (dec sig m).2 (slw.getD (2 * j.val + 1) default) (ops sig m).idR =
        some ((LL sig m).id (W.sing j))) := by
  let _ := instInhabitedDiag m
  obtain ⟨slw, hslw, hk, -, hsw, -⟩ := decZ_some (o := ops sig m) (L := LL sig m)
    (dO := (dec sig m).1) (dM := (dec sig m).2) (d := (show DiagN (Diag m) (Rew m) from w)) hw
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (fwdSound_ops sig m)
    (d := (show DiagN (Diag m) (Rew m) from w)) hwc
  have hslw' : slicesAux (ops sig m) w.src w.cospans = .ok slw := hslw
  rw [hslw] at hsl'; obtain rfl := Except.ok.inj hsl'
  refine ⟨slw, hslw', by rw [(slicesAux_spec hslw).1, hk], hsw, fun j => ?_⟩
  have hj : j.val < (show DiagN (Diag m) (Rew m) from w).cospans.length := by
    rw [← hk]; exact j.isLt
  exact (sound_ops hL m).decId _ _ (sliceOK_sing (codOK_ops sig m) hok hj) (hsw j)

/-- **Left whiskering at level `m + 1`.** -/
theorem hypLA0 (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) :
    LiftHyp (ops sig (m + 1)) (LL sig (m + 1)) (dec sig (m + 1)).1 (dec sig (m + 1)).2
      (Diag.comp w) (Rew.shift (m + 1) (innerOffset w.cospans.length 0)) (opL W)
      (POLm m W) (PMLm m W) := by
  let _ := instInhabitedDiag m
  have hS0 := sound_ops hL m
  have hglob : ∀ (x : Diag (m + 1)) r y f, (ops sig (m + 1)).checkD x = .ok () →
      (ops sig (m + 1)).checkR r x = .ok y → (dec sig (m + 1)).2 x r = some f →
      f.cod.reg 0 = f.dom.reg 0 := by
    intro x r y f hx hr hf
    have := (decR_reg_eq hL hx hr hf 0).1
    have hf0 : f.reg 0 = 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hreg, _⟩ := decZM_some (o := ops sig m)
        (L := LL sig m) (dO := (dec sig m).1) (dM := (dec sig m).2)
        (d := (show DiagN (Diag m) (Rew m) from x)) hf
      rw [hreg, regDual_zero]
    rw [this, hf0]
  have hjx : ∀ (x : Diag (m + 1)) X, (ops sig (m + 1)).checkD x = .ok () →
      (dec sig (m + 1)).1 x = some X → POLm m W X → w.tgt sig = .ok x.src :=
    fun x X hx hX hj => junction_of_dec hL hwc hx hw hX hj
  exact
  { fwd := fun r x y h => by
      change (succOps (ops sig m)).fwd r x = _ at h
      rw [shift_one_eq]
      change (succOps (ops sig m)).fwd _ (Diag.mk w.src (w.cospans ++ x.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceFwd (ops sig m) 0 _ (w.cospans ++ x.cospans) >>= fun cs =>
        pure ({ source := w.src, cospans := cs } : DiagN (Diag m) (Rew m))) = _
      rw [spliceFwd_prepend (ops sig m) hcs w.cospans]; rfl
    bwd := fun r x y h => by
      change (succOps (ops sig m)).bwd r x = _ at h
      rw [shift_one_eq]
      change (succOps (ops sig m)).bwd _ (Diag.mk w.src (w.cospans ++ x.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceBwd (ops sig m) 0 _ (w.cospans ++ x.cospans) >>= fun cs =>
        pure ({ source := w.src, cospans := cs } : DiagN (Diag m) (Rew m))) = _
      rw [spliceBwd_prepend (ops sig m) hcs w.cospans]; rfl
    obj := fun x X hx hX hj => (decD_comp hw hX (hjx x X hx hX hj)).1
    mor := fun x r y f hx hr hf hj => by
      obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, -⟩ := decZM_some (o := ops sig m)
        (L := LL sig m) (dO := (dec sig m).1) (dM := (dec sig m).2)
        (d := (show DiagN (Diag m) (Rew m) from x)) hf
      have hjc := hjx x _ hx hX hj
      rw [shift_one_eq]
      refine decZM_prepend' (ops sig m) hf (w0 := w.src) (ws := w.cospans)
        (decD_comp hw hX hjc).1 (fun cs'' hcs'' => ?_) (fun sl' hsl' => ?_) ?_
      · rw [hcs] at hcs''
        obtain rfl := Except.ok.inj hcs''
        exact (decD_comp (e := Diag.mk x.src cs') hw hY hjc).1
      · obtain ⟨slw, hslw, hlen, hsw, hid⟩ := slices_dec m hL hwc hw
        obtain ⟨slw', hslw', hlast⟩ := tgt_slices hjc
        rw [hslw] at hslw'; obtain rfl := Except.ok.inj hslw'
        exact ⟨slw, slicesAux_append (ops sig m) hslw hlast hsl', hlen, hsw, hid⟩
      · intro bs' hbs'
        rw [hbs] at hbs'
        obtain rfl := Option.some.inj hbs'
        rw [length_source_of_sparseToDense hbs]
        exact (checkR_wit (fwdSound_ops sig m) (codOK_ops sig m) hS0.idOK
          (d := (show DiagN (Diag m) (Rew m) from x)) hx hr hsl hbs).1
    glob := fun x r y f hx hr hf => by
      change POLm m W f.dom ↔ POLm m W f.cod
      unfold POLm
      rw [hglob x r y f hx hr hf]
    pm := fun x r y f hx hr hf hj =>
      ⟨hj, hj.trans (hglob x r y f hx hr hf).symm, fun i => (decR_reg_eq hL hx hr hf i).2⟩
    idR := rfl
    id := fun A => zmapL_id A W }

/-- **Right whiskering at level `m + 1`.** -/
theorem hypRA0 (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) :
    LiftHyp (ops sig (m + 1)) (LL sig (m + 1)) (dec sig (m + 1)).1 (dec sig (m + 1)).2
      (fun x => Diag.comp x w) (fun r => r) (opR W) (PORm m W) (PMRm m W) := by
  let _ := instInhabitedDiag m
  have hS0 := sound_ops hL m
  have hglob : ∀ (x : Diag (m + 1)) r y f, (ops sig (m + 1)).checkD x = .ok () →
      (ops sig (m + 1)).checkR r x = .ok y → (dec sig (m + 1)).2 x r = some f →
      f.cod.reg (Fin.last _) = f.dom.reg (Fin.last _) := by
    intro x r y f hx hr hf
    have := (decR_reg_eq hL hx hr hf (Fin.last _)).1
    have hf0 : f.reg (Fin.last _) = Fin.last _ := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hreg, _⟩ := decZM_some (o := ops sig m)
        (L := LL sig m) (dO := (dec sig m).1) (dM := (dec sig m).2)
        (d := (show DiagN (Diag m) (Rew m) from x)) hf
      rw [hreg, regDual_last]
    rw [this, hf0]
  have hjx : ∀ (x : Diag (m + 1)) X, (ops sig (m + 1)).checkD x = .ok () →
      (dec sig (m + 1)).1 x = some X → PORm m W X → x.tgt sig = .ok w.src :=
    fun x X hx hX hj => junction_of_dec hL hx hwc hX hw hj
  exact
  { fwd := fun r x y h => by
      change (succOps (ops sig m)).fwd r x = _ at h
      change (succOps (ops sig m)).fwd r (Diag.mk x.src (x.cospans ++ w.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceFwd (ops sig m) 0 r (x.cospans ++ w.cospans) >>= fun cs =>
        pure ({ source := x.source, cospans := cs } : DiagN (Diag m) (Rew m))) = _
      rw [spliceFwd_append (ops sig m) r 0 _ _ _ hcs]; rfl
    bwd := fun r x y h => by
      change (succOps (ops sig m)).bwd r x = _ at h
      change (succOps (ops sig m)).bwd r (Diag.mk x.src (x.cospans ++ w.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceBwd (ops sig m) 0 r (x.cospans ++ w.cospans) >>= fun cs =>
        pure ({ source := x.source, cospans := cs } : DiagN (Diag m) (Rew m))) = _
      rw [spliceBwd_append (ops sig m) r 0 _ _ _ hcs]; rfl
    obj := fun x X hx hX hj => (decD_comp hX hw (hjx x X hx hX hj)).1
    mor := fun x r y f hx hr hf hj => by
      obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, -⟩ := decZM_some (o := ops sig m)
        (L := LL sig m) (dO := (dec sig m).1) (dM := (dec sig m).2)
        (d := (show DiagN (Diag m) (Rew m) from x)) hf
      have hjc := hjx x _ hx hX hj
      refine decZM_append' (ops sig m) hf (decD_comp hX hw hjc).1 (fun cs'' hcs'' => ?_)
        (fun sl' hsl' => ?_) ?_
      · rw [hcs] at hcs''
        obtain rfl := Except.ok.inj hcs''
        obtain ⟨-, hy⟩ := checkR_cod (o := ops sig m) hr
        have hyc : (ops sig (m + 1)).checkD y = .ok () := codOK_ops sig (m + 1) _ _ _ hx hr
        have hy' : y = Diag.mk x.src cs' := by
          rw [hy]; congr 1; exact Except.ok.inj ((checkR_cod (o := ops sig m) hr).1.symm.trans
            hcs)
        subst hy'
        have hjy := hjx _ _ hyc hY ((hglob x r _ f hx hr hf).trans hj)
        exact (decD_comp (d := Diag.mk x.src cs') hY hw hjy).1
      · obtain ⟨slw, hslw, -, hsw, hid⟩ := slices_dec m hL hwc hw
        obtain ⟨sl'', hsl'', hlast⟩ := tgt_slices hjc
        have hsl3 : slicesAux (ops sig m) x.src x.cospans = .ok sl' := hsl'
        rw [hsl3] at hsl''; obtain rfl := Except.ok.inj hsl''
        refine ⟨slw.tail, slicesAux_append (ops sig m) hsl' hlast hslw, fun j => ?_, fun j => ?_⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_tail, ← List.getD_eq_getElem?_getD]
          exact hsw j
        · rw [List.getD_eq_getElem?_getD, List.getElem?_tail, ← List.getD_eq_getElem?_getD]
          exact hid j
      · intro bs' hbs'
        rw [hbs] at hbs'
        obtain rfl := Option.some.inj hbs'
        rw [length_source_of_sparseToDense hbs]
        exact (checkR_wit (fwdSound_ops sig m) (codOK_ops sig m) hS0.idOK
          (d := (show DiagN (Diag m) (Rew m) from x)) hx hr hsl hbs).1
    glob := fun x r y f hx hr hf => by
      change PORm m W f.dom ↔ PORm m W f.cod
      unfold PORm
      rw [hglob x r y f hx hr hf]
    pm := fun x r y f hx hr hf hj =>
      ⟨hj, (hglob x r y f hx hr hf).trans hj, fun i => (decR_reg_eq hL hx hr hf i).2⟩
    idR := rfl
    id := fun A => zmapR_id A W }

end First

/-! ## Every level -/

section Lift

variable {sig : Signature} (m : Nat)

/-- The side conditions of left whiskering, lifted. -/
abbrev PLA (W : Zigzag (LL sig m)) := upP (L := labLevel sig) m (POLm m W, PMLm m W)

/-- The side conditions of right whiskering, lifted. -/
abbrev PRA (W : Zigzag (LL sig m)) := upP (L := labLevel sig) m (PORm m W, PMRm m W)

theorem LiftHyp.of_eq {D R : Type} {o : LevelOps D R} {L : Level} {dO : D → Option L.Obj}
    {dM : D → R → Option L.Mor} {φ : D → D} {ρ : R → R} {F F' : LOp L} {PO PO' : L.Obj → Prop}
    {PM PM' : L.Mor → Prop} (H : LiftHyp o L dO dM φ ρ F PO PM) (h1 : F' = F) (h2 : PO' = PO)
    (h3 : PM' = PM) : LiftHyp o L dO dM φ ρ F' PO' PM' := by
  subst h1 h2 h3; exact H

/-- **Left whiskering decodes, at every level above `m`.** -/
theorem hypLA (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) : ∀ N, m ≤ N →
    LiftHyp (ops sig (N + 1)) (LL sig (N + 1)) (dec sig (N + 1)).1 (dec sig (N + 1)).2
      (whiskerLA m w (N + 1)) (Rew.shift (N + 1) (innerOffset w.cospans.length (N - m)))
      (upOp m (opL W) (N + 1)) (PLA m W (N + 1)).1 (PLA m W (N + 1)).2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Nat.sub_self]
    exact ((hypLA0 m hL hwc hw).congr (fun x => (whiskerLA_base m w x).symm) (fun _ => rfl)).of_eq
      (upOp_base m _) (congrArg Prod.fst (upP_base m _)) (congrArg Prod.snd (upP_base m _))
  | succ N hN ih =>
    let _ := instInhabitedDiag (N + 1)
    refine ((ih.succ (sound_ops hL (N + 1)) (fwdSound_ops sig (N + 1))
      (bwd_cod_ops sig (N + 1)).1 (codOK_ops sig (N + 1))).congr (fun x => ?_) (fun r => ?_)).of_eq
      (upOp_succ m _ (by omega : m + 1 ≤ N + 1))
      (congrArg Prod.fst (upP_succ m _ (by omega : m + 1 ≤ N + 1)))
      (congrArg Prod.snd (upP_succ m _ (by omega : m + 1 ≤ N + 1)))
    · refine Eq.trans ?_ (whiskerLA_succ m w (N := N + 1) (by omega) (x : Diag (N + 2))).symm
      have e : N + 1 - m - 1 = N - m := by omega
      simp only [e]
      rfl
    · rw [show N + 1 - m = (N - m) + 1 by omega]
      rfl

/-- **Right whiskering decodes, at every level above `m`.** -/
theorem hypRA (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) : ∀ N, m ≤ N →
    LiftHyp (ops sig (N + 1)) (LL sig (N + 1)) (dec sig (N + 1)).1 (dec sig (N + 1)).2
      (whiskerRA m w (N + 1)) (fun r => r)
      (upOp m (opR W) (N + 1)) (PRA m W (N + 1)).1 (PRA m W (N + 1)).2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    exact ((hypRA0 m hL hwc hw).congr (fun x => (whiskerRA_base m w x).symm) (fun _ => rfl)).of_eq
      (upOp_base m _) (congrArg Prod.fst (upP_base m _)) (congrArg Prod.snd (upP_base m _))
  | succ N hN ih =>
    let _ := instInhabitedDiag (N + 1)
    refine ((ih.succ (sound_ops hL (N + 1)) (fwdSound_ops sig (N + 1))
      (bwd_cod_ops sig (N + 1)).1 (codOK_ops sig (N + 1))).congr (fun x => ?_) (fun r => ?_)).of_eq
      (upOp_succ m _ (by omega : m + 1 ≤ N + 1))
      (congrArg Prod.fst (upP_succ m _ (by omega : m + 1 ≤ N + 1)))
      (congrArg Prod.snd (upP_succ m _ (by omega : m + 1 ≤ N + 1)))
    · refine Eq.trans ?_ (whiskerRA_succ m w (N := N + 1) (by omega) (x : Diag (N + 2))).symm
      show Diag.mk _ (x.cospans.map (cmap fun r => r)) = _
      rw [map_cmap_id]; rfl
    · exact liftR_id r

/-- **Decoding commutes with left whiskering along the `m`-boundary.** -/
theorem decD_whiskerLA (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) (N : Nat) (hN : m ≤ N)
    {d : Diag (N + 1)} (hd : d.check sig = .ok ()) {X : (LL sig (N + 1)).Obj}
    (hX : decD sig (N + 1) d = some X) (hP : (PLA m W (N + 1)).1 X) :
    decD sig (N + 1) (whiskerLA m w (N + 1) d) = some ((upOp m (opL W) (N + 1)).o X) :=
  (hypLA m hL hwc hw N hN).obj d X hd hX hP

/-- **Decoding commutes with right whiskering along the `m`-boundary.** -/
theorem decD_whiskerRA (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) (N : Nat) (hN : m ≤ N)
    {d : Diag (N + 1)} (hd : d.check sig = .ok ()) {X : (LL sig (N + 1)).Obj}
    (hX : decD sig (N + 1) d = some X) (hP : (PRA m W (N + 1)).1 X) :
    decD sig (N + 1) (whiskerRA m w (N + 1) d) = some ((upOp m (opR W) (N + 1)).o X) :=
  (hypRA m hL hwc hw N hN).obj d X hd hX hP

/-- The code junction of left whiskering: the `m`-dimensional source of `d` starts where `w`
ends. -/
def JLA (sig : Signature) (w : Diag (m + 1)) : (N : Nat) → Diag N → Prop
  | 0, _ => True
  | N + 1, d => if h : N = m then w.tgt sig = .ok (h ▸ d.src) else JLA sig w N d.src

/-- The code junction of right whiskering: the `(m+1)`-dimensional source of `d` ends where `w`
starts. -/
def JRA (sig : Signature) (w : Diag (m + 1)) : (N : Nat) → Diag N → Prop
  | 0, _ => True
  | N + 1, d => if h : N = m then (h ▸ d).tgt sig = .ok w.src else JRA sig w N d.src

theorem JLA_base (w : Diag (m + 1)) (d : Diag (m + 1)) :
    JLA m sig w (m + 1) d ↔ w.tgt sig = .ok d.src := by simp [JLA]

theorem JLA_succ (w : Diag (m + 1)) {N : Nat} (hN : m + 1 ≤ N) (d : Diag (N + 1)) :
    JLA m sig w (N + 1) d ↔ JLA m sig w N d.src := by simp [JLA, show N ≠ m by omega]

theorem JRA_base (w : Diag (m + 1)) (d : Diag (m + 1)) :
    JRA m sig w (m + 1) d ↔ d.tgt sig = .ok w.src := by simp [JRA]

theorem JRA_succ (w : Diag (m + 1)) {N : Nat} (hN : m + 1 ≤ N) (d : Diag (N + 1)) :
    JRA m sig w (N + 1) d ↔ JRA m sig w N d.src := by simp [JRA, show N ≠ m by omega]

theorem check_src' {N : Nat} {d : Diag (N + 1)} (hd : (ops sig (N + 1)).checkD d = .ok ()) :
    (ops sig N).checkD d.src = .ok () := check_src hd

/-- **The side conditions of left whiskering are the code junction.** -/
theorem pla_iff (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) : ∀ N, m ≤ N →
    ∀ {d : Diag (N + 1)}, d.check sig = .ok () → ∀ {X : (LL sig (N + 1)).Obj},
    decD sig (N + 1) d = some X → ((PLA m W (N + 1)).1 X ↔ JLA m sig w (N + 1) d) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd X hX
    refine (Eq.to_iff (congrFun (congrArg Prod.fst (upP_base m _)) X)).trans
      ((Iff.trans ?_ (JLA_base m w d).symm))
    refine ⟨fun hj => junction_of_dec hL hwc hd hw hX hj, fun ht => ?_⟩
    change W.reg (Fin.last _) = X.reg 0
    exact Option.some.inj ((decD_tgt hw ht).symm.trans (src_decD hX))
  | succ N hN ih =>
    intro d hd X hX
    let _ := instInhabitedDiag (N + 1)
    have hw' := (hypLA m hL hwc hw N hN).walk (sound_ops hL (N + 1)) (fwdSound_ops sig (N + 1))
      hd hX
    refine (Eq.to_iff (congrFun (congrArg Prod.fst (upP_succ m _ (by omega : m + 1 ≤ N + 1))) X)).trans
      ((Iff.trans ?_ (JLA_succ m w (by omega) d).symm))
    refine hw'.trans ?_
    exact ih (check_src' hd) (src_decD hX)

/-- **The side conditions of right whiskering are the code junction.** -/
theorem pra_iff (hL : LabelLawful sig) {w : Diag (m + 1)} (hwc : w.check sig = .ok ())
    {W : Zigzag (LL sig m)} (hw : decD sig (m + 1) w = some W) : ∀ N, m ≤ N →
    ∀ {d : Diag (N + 1)}, d.check sig = .ok () → ∀ {X : (LL sig (N + 1)).Obj},
    decD sig (N + 1) d = some X → ((PRA m W (N + 1)).1 X ↔ JRA m sig w (N + 1) d) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd X hX
    refine (Eq.to_iff (congrFun (congrArg Prod.fst (upP_base m _)) X)).trans
      ((Iff.trans ?_ (JRA_base m w d).symm))
    refine ⟨fun hj => junction_of_dec hL hd hwc hX hw hj, fun ht => ?_⟩
    change X.reg (Fin.last _) = W.reg 0
    exact Option.some.inj ((decD_tgt hX ht).symm.trans (src_decD hw))
  | succ N hN ih =>
    intro d hd X hX
    let _ := instInhabitedDiag (N + 1)
    have hw' := (hypRA m hL hwc hw N hN).walk (sound_ops hL (N + 1)) (fwdSound_ops sig (N + 1))
      hd hX
    refine (Eq.to_iff (congrFun (congrArg Prod.fst (upP_succ m _ (by omega : m + 1 ≤ N + 1))) X)).trans
      ((Iff.trans ?_ (JRA_succ m w (by omega) d).symm))
    refine hw'.trans ?_
    exact ih (check_src' hd) (src_decD hX)

end Lift

/-! ## The dense side conditions -/

section Dense

variable {sig : Signature} (m : Nat)

theorem p_id (P0 : ((LL sig (m + 1)).Obj → Prop) × ((LL sig (m + 1)).Mor → Prop))
    (h0 : ∀ A, P0.1 A → P0.2 ((LL sig (m + 1)).id A)) : ∀ n, m + 1 ≤ n →
    ∀ A, (upP (L := labLevel sig) m P0 n).1 A → (upP (L := labLevel sig) m P0 n).2 ((LL sig n).id A) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [upP_base]; exact h0
  | succ n hn ih =>
    rw [upP_succ m P0 hn]
    exact fun A h => ⟨h, h, fun j => ih _ (h.2.1 j), fun _ => rfl⟩

/-- **The dense side conditions** hold for valid diagrams, with valid whiskering, satisfying the
junction conditions. -/
theorem v_of_p (hL : LabelLawful sig) (G : LOp (LL sig (m + 1)))
    (P0 : ((LL sig (m + 1)).Obj → Prop) × ((LL sig (m + 1)).Mor → Prop))
    (V0 : ((LL sig (m + 1)).Obj → Prop) × ((LL sig (m + 1)).Mor → Prop))
    (hid : ∀ n, m + 1 ≤ n → ∀ A, (upOp m G n).m ((LL sig n).id A) = (LL sig n).id ((upOp m G n).o A))
    (hpid : ∀ A, P0.1 A → P0.2 ((LL sig (m + 1)).id A))
    (h0 : (∀ X, (LL sig (m + 1)).ObjOK X → (LL sig (m + 1)).ObjOK (G.o X) → P0.1 X → V0.1 X) ∧
      (∀ f, (LL sig (m + 1)).MorOK f → (LL sig (m + 1)).MorOK (G.m f) → P0.2 f → V0.2 f)) :
    ∀ n, m + 1 ≤ n →
    (∀ X, (LL sig n).ObjOK X → (LL sig n).ObjOK ((upOp m G n).o X) →
      (upP (L := labLevel sig) m P0 n).1 X → (upV m G V0 n).1 X) ∧
    (∀ f, (LL sig n).MorOK f → (LL sig n).MorOK ((upOp m G n).m f) →
      (upP (L := labLevel sig) m P0 n).2 f → (upV m G V0 n).2 f) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [upOp_base, upP_base, upV_base]; exact h0
  | succ n hn ih =>
    obtain ⟨ihO, ihM⟩ := ih
    have hl := (lawful_labLevel hL).iter n
    rw [upP_succ m P0 hn, upV_succ m G V0 hn, upOp_succ m G hn]
    have hO : ∀ X : Zigzag (LL sig n), X.OK → (liftZ (upOp m G n) X).OK →
        POz (upP (L := labLevel sig) m P0 n).1 (upP (L := labLevel sig) m P0 n).2 X →
        VOz (upOp m G n) (upV m G V0 n).1 (upV m G V0 n).2 X :=
      fun X hX hF hP => ⟨hX, hF, fun i => ihO _ (hX.reg_ok i) (hF.reg_ok i) (hP.1 i),
        fun j => ihO _ (hX.sing_ok j) (hF.sing_ok j) (hP.2.1 j),
        fun j => ihM _ (hX.fwd_ok j) (hF.fwd_ok j) (hP.2.2.1 j),
        fun j => ihM _ (hX.bwd_ok j) (hF.bwd_ok j) (hP.2.2.2 j)⟩
    refine ⟨fun X hX hF hP => hO X hX hF hP, fun f hf hF hP => ?_⟩
    have hf' : ZMap.OK f := hf
    have hF' : ZMap.OK (liftZM (upOp m G n) f) := hF
    refine ⟨hf, hF, hO _ hf'.dom_ok hF'.dom_ok hP.1, hO _ hf'.cod_ok hF'.cod_ok hP.2.1,
      fun j => ihM _ (hf'.singC_ok j) (hF'.singC_ok j) (hP.2.2.1 j), fun i => ?_⟩
    rw [hP.2.2.2 i]
    have hA := hf'.dom_ok.reg_ok (f.reg i)
    have hFA := hF'.dom_ok.reg_ok (f.reg i)
    refine ihM _ (hl.id_ok _ hA) ?_ (p_id m P0 hpid n hn _ (hP.1.1 _))
    rw [hid n hn]
    exact hl.id_ok _ hFA

end Dense

/-! ## Codes -/

section Codes

variable {P : CheckedPres} (m : Nat)

/-- **Left whiskering along the `m`-boundary, for codes.** Whiskering a checked code on the
left by a checked typed `(m+1)`-diagram `w`, where its `m`-dimensional source starts where `w`
ends, preserves and reflects local typing (when the whiskered code checks). -/
theorem localTyped_whiskerLA (hL : LabelLawful P.sig) {w : Diag (m + 1)}
    (hw : w.check P.sig = .ok ()) (hwt : LocalTyped P (m + 1) w) (N : Nat) (hN : m ≤ N)
    {d : Diag (N + 1)} (hd : d.check P.sig = .ok ())
    (hφ : (whiskerLA m w (N + 1) d).check P.sig = .ok ()) (hj : JLA m P.sig w (N + 1) d) :
    LocalTyped P (N + 1) (whiskerLA m w (N + 1) d) ↔ LocalTyped P (N + 1) d := by
  obtain ⟨W, hW, hWok⟩ := decD_sound hL (m + 1) hw
  obtain ⟨X, hX, hXok⟩ := decD_sound hL (N + 1) hd
  have hP := (pla_iff m hL hw hW N hN hd hX).mpr hj
  have hdec := decD_whiskerLA m hL hw hW N hN hd hX hP
  obtain ⟨Y, hY, hYok⟩ := decD_sound hL (N + 1) hφ
  rw [hdec] at hY
  obtain rfl := Option.some.inj hY
  have hV := (v_of_p m hL (opL W) (POLm m W, PMLm m W) (VOL W, VML W)
    (fun n hn A => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact (hypLA m hL hw hW n' (by omega)).id A)
    (fun A h => ⟨h, h, fun _ => rfl⟩)
    ⟨fun X hX hF hP => ⟨hX, hF, hP⟩, fun f hf hF hP =>
      ⟨hf, hF, ⟨ZMap.OK.dom_ok hf, ZMap.OK.dom_ok hF, hP.1⟩,
        ⟨ZMap.OK.cod_ok hf, ZMap.OK.cod_ok hF, hP.2.1⟩, hP.2.2⟩⟩ (N + 1) (by omega)).1
    X hXok hYok hP
  rw [localTyped_iff_D P _ hdec, localTyped_iff_D P _ hX]
  exact localTypedD_whiskerL_at hL m hWok ((localTyped_iff_D P _ hW).mp hwt) (N + 1) (by omega) hV

/-- **Right whiskering along the `m`-boundary, for codes.** -/
theorem localTyped_whiskerRA (hL : LabelLawful P.sig) {w : Diag (m + 1)}
    (hw : w.check P.sig = .ok ()) (hwt : LocalTyped P (m + 1) w) (N : Nat) (hN : m ≤ N)
    {d : Diag (N + 1)} (hd : d.check P.sig = .ok ())
    (hφ : (whiskerRA m w (N + 1) d).check P.sig = .ok ()) (hj : JRA m P.sig w (N + 1) d) :
    LocalTyped P (N + 1) (whiskerRA m w (N + 1) d) ↔ LocalTyped P (N + 1) d := by
  obtain ⟨W, hW, hWok⟩ := decD_sound hL (m + 1) hw
  obtain ⟨X, hX, hXok⟩ := decD_sound hL (N + 1) hd
  have hP := (pra_iff m hL hw hW N hN hd hX).mpr hj
  have hdec := decD_whiskerRA m hL hw hW N hN hd hX hP
  obtain ⟨Y, hY, hYok⟩ := decD_sound hL (N + 1) hφ
  rw [hdec] at hY
  obtain rfl := Option.some.inj hY
  have hV := (v_of_p m hL (opR W) (PORm m W, PMRm m W) (VOR W, VMR W)
    (fun n hn A => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact (hypRA m hL hw hW n' (by omega)).id A)
    (fun A h => ⟨h, h, fun _ => rfl⟩)
    ⟨fun X hX hF hP => ⟨hX, hF, hP⟩, fun f hf hF hP =>
      ⟨hf, hF, ⟨ZMap.OK.dom_ok hf, ZMap.OK.dom_ok hF, hP.1⟩,
        ⟨ZMap.OK.cod_ok hf, ZMap.OK.cod_ok hF, hP.2.1⟩, hP.2.2⟩⟩ (N + 1) (by omega)).1
    X hXok hYok hP
  rw [localTyped_iff_D P _ hdec, localTyped_iff_D P _ hX]
  exact localTypedD_whiskerR_at hL m hWok ((localTyped_iff_D P _ hW).mp hwt) (N + 1) (by omega) hV

end Codes

end Diagram.Typing
