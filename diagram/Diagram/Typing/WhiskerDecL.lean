module

public import Diagram.Typing.DecWhiskerL
public import Diagram.Typing.WhiskerDec
public import Diagram.Typing.WhiskerL

/-!
# Diagram.Typing.WhiskerDecL — decoding commutes with left whiskering

Left whiskering a code by a checked 1-diagram `w` (`Diag.whiskerLeft0 w n`) decodes to left
whiskering by its decoding `W` (`opLUp W n`), for checked codes whose 1-dimensional slices all
start where `w` ends (`PL W n`). At the first level this is `decD_comp` and `decZM_prepend`
(`hypL0`), with rewrites moved up by `|w|` (`Rew.shift`); every level above is a lift
(`LiftHyp.succ`, `hypL`). With the dense result `localTypedD_whiskerL` this gives
`localTyped_whiskerLeft0`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

section Id

variable {B : Level}

theorem extSingL_id (A : Zigzag B) (w : Nat) : extSingL (ZMap.id A) w = fun j => j := by
  funext ⟨j, hj⟩
  apply Fin.ext
  simp only [extSingL]
  split
  · rfl
  · rename_i h
    show w + (j - w) = j
    omega

/-- Left whiskering an identity gives an identity. -/
theorem zmapL_id (A W : Zigzag B) : zmapL (ZMap.id A) W = ZMap.id (zappend W A) := by
  have e := extSingL_id A W.len
  unfold zmapL
  rw [e]
  simp only [ZMap.id]
  congr 1
  · exact regDual_id _
  · funext ⟨j, hj⟩
    simp only [zappend]
    split <;> rfl
  · funext i
    exact congrArg (fun g => B.id ((zappend W A).reg (g i))) (regDual_id (W.len + A.len))

end Id

variable {sig : Signature}

/-! ## The side conditions -/

/-- The junction at the first level, on objects. -/
def POL0 (W : Zigzag (labLevel sig)) (X : Zigzag (labLevel sig)) : Prop :=
  W.reg (Fin.last _) = X.reg 0

/-- The junction at the first level, on maps, with identity regular components. -/
def PML0 (W : Zigzag (labLevel sig)) (f : ZMap (labLevel sig)) : Prop :=
  POL0 W f.dom ∧ POL0 W f.cod ∧ ∀ i, f.regC i = (labLevel sig).id (f.dom.reg (f.reg i))

/-- The side conditions of left whiskering, at level `n + 1`. -/
def PL (W : Zigzag (labLevel sig)) : (n : Nat) →
    ((LL sig (n + 1)).Obj → Prop) × ((LL sig (n + 1)).Mor → Prop)
  | 0 => (POL0 W, PML0 W)
  | n + 1 => (POz (PL W n).1 (PL W n).2, PMz (PL W n).1 (PL W n).2)

/-! ## Codes of the first level -/

theorem whiskerLeft0_zero (w x : Diag 1) : Diag.whiskerLeft0 w 0 x = Diag.comp w x := rfl

/-- At the first level, `Rew.shift` moves every cone up. -/
theorem shift1_eq (k : Nat) (r : Rew 1) :
    Rew.shift 1 (innerOffset k 0) r = shiftC k (show List (Cone (Rew 0)) from r) := by
  show (List.map _ (show List (Cone (Rew 0)) from r)) = _
  unfold shiftC
  congr 1
  funext c
  obtain ⟨i, ⟨s, t, rg, sg⟩⟩ := c
  simp only [Rew.shift]
  congr
  · exact List.map_id' s
  · exact List.map_id' rg
  · exact List.map_id' sg

/-- **Objects of the first level.** -/
theorem decD_whiskerL0 {w : Diag 1} {W : Zigzag (labLevel sig)} (hw : decD sig 1 w = some W)
    {x : Diag 1} {X : Zigzag (labLevel sig)} (hx : decD sig 1 x = some X) (hj : POL0 W X) :
    decD sig 1 (Diag.whiskerLeft0 w 0 x) = some (zappend W X) := by
  rw [whiskerLeft0_zero]
  refine (decD_comp hw hx ?_).1
  rw [tgt_of_decD1 hw, src_of_decD1 hx]
  exact congrArg Except.ok hj

/-- The last slice of a decoded 1-diagram. -/
theorem slices_last_of_decD1 {w : Diag 1} {W : Zigzag (labLevel sig)} (hw : decD sig 1 w = some W)
    {sl : List (Diag 0)} (hsl : slicesAux (ops sig 0) w.src w.cospans = .ok sl) :
    sl.getLast? = some (W.reg (Fin.last _)) := by
  have h1 := tgt_of_decD1 hw
  simp only [Diag.tgt, Diag.slices] at h1
  change (slicesAux (ops sig 0) w.src w.cospans >>= _) = _ at h1
  rw [hsl] at h1
  simp only [bind, Except.bind] at h1
  split at h1
  · rename_i t ht; rw [ht]; exact congrArg some (Except.ok.inj h1)
  · cases h1

/-- **Left whiskering at the first level.** -/
theorem hypL0 (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) :
    LiftHyp (ops sig 1) (LL sig 1) (dec sig 1).1 (dec sig 1).2 (Diag.whiskerLeft0 w 0)
      (Rew.shift 1 (innerOffset w.cospans.length 0)) (opLUp W 0) (PL W 0).1 (PL W 0).2 := by
  have hS := sound_ops hL 1
  have hS0 := sound_ops hL 0
  have hglob : ∀ (x : Diag 1) r y f, (ops sig 1).checkD x = .ok () → (ops sig 1).checkR r x = .ok y →
      (dec sig 1).2 x r = some f → f.cod.reg 0 = f.dom.reg 0 := by
    intro x r y f hx hr hf
    obtain ⟨g, hg, hok, -, -⟩ := hS.mor x r y hx hr
    obtain rfl := some_inj_eq hg hf
    obtain ⟨_, _, _, _, _, _, _, _, _, hreg, _, hregC⟩ := decZM_some (o := ops sig 0)
      (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
      (d := (show DiagN (Diag 0) (Rew 0) from x)) hg
    have hok' : ZMap.OK g := hok
    have e := hok'.regC_tgt 0
    rw [hregC] at e
    erw [(lawful_labLevel hL).tgt_id] at e
    rw [hreg, regDual_zero] at e
    exact e.symm
  exact
  { fwd := fun r x y h => by
      change (succOps (ops sig 0)).fwd r x = _ at h
      rw [shift1_eq]
      change (succOps (ops sig 0)).fwd _ (Diag.mk w.src (w.cospans ++ x.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceFwd (ops sig 0) 0 _ (w.cospans ++ x.cospans) >>= fun cs =>
        pure ({ source := w.src, cospans := cs } : DiagN (Diag 0) (Rew 0))) = _
      rw [spliceFwd_prepend (ops sig 0) hcs w.cospans]; rfl
    bwd := fun r x y h => by
      change (succOps (ops sig 0)).bwd r x = _ at h
      rw [shift1_eq]
      change (succOps (ops sig 0)).bwd _ (Diag.mk w.src (w.cospans ++ x.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceBwd (ops sig 0) 0 _ (w.cospans ++ x.cospans) >>= fun cs =>
        pure ({ source := w.src, cospans := cs } : DiagN (Diag 0) (Rew 0))) = _
      rw [spliceBwd_prepend (ops sig 0) hcs w.cospans]; rfl
    obj := fun x X _ hx hj => decD_whiskerL0 hw hx hj
    mor := fun x r y f hx hr hf hj => by
      have hjc : POL0 W f.cod := hj.trans (hglob x r y f hx hr hf).symm
      obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, -⟩ := decZM_some (o := ops sig 0)
        (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
        (d := (show DiagN (Diag 0) (Rew 0) from x)) hf
      rw [shift1_eq]
      refine decZM_prepend (ops sig 0) hf (w0 := w.src) (ws := w.cospans)
        (decD_whiskerL0 hw hX hj) (fun cs'' hcs'' => ?_) (fun sl' hsl' => ?_) ?_ ?_
      · rw [hcs] at hcs''
        obtain rfl := Except.ok.inj hcs''
        exact decD_whiskerL0 (x := Diag.mk x.src cs') hw hY hjc
      · obtain ⟨slw, hslw, hk, -, hsw, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
          (dO := (dec sig 0).1) (dM := (dec sig 0).2)
          (d := (show DiagN (Diag 0) (Rew 0) from w)) hw
        have hlast : slw.getLast? = some (show DiagN (Diag 0) (Rew 0) from x).source := by
          rw [slices_last_of_decD1 hw hslw]
          change _ = some x.src
          rw [src_of_decD1 hX, hj]; rfl
        refine ⟨slw, slicesAux_append (ops sig 0) hslw hlast hsl', ?_, fun j => hsw j⟩
        rw [(slicesAux_spec hslw).1, hk]
      · intro s A h
        change some s = some A at h
        obtain rfl := Option.some.inj h
        rfl
      · intro bs' hbs'
        rw [hbs] at hbs'
        obtain rfl := Option.some.inj hbs'
        rw [length_source_of_sparseToDense hbs]
        exact (checkR_wit (fwdSound_ops sig 0) (codOK_ops sig 0) hS0.idOK
          (d := (show DiagN (Diag 0) (Rew 0) from x)) hx hr hsl hbs).1
    glob := fun x r y f hx hr hf => by
      change POL0 W f.dom ↔ POL0 W f.cod
      unfold POL0
      rw [hglob x r y f hx hr hf]
    pm := fun x r y f hx hr hf hj => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hregC⟩ := decZM_some (o := ops sig 0)
        (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
        (d := (show DiagN (Diag 0) (Rew 0) from x)) hf
      exact ⟨hj, hj.trans (hglob x r y f hx hr hf).symm, hregC⟩
    idR := rfl
    id := fun A => zmapL_id A W }

/-! ## Every level -/

/-- **Left whiskering decodes, at every level.** -/
theorem hypL (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) : ∀ n,
    LiftHyp (ops sig (n + 1)) (LL sig (n + 1)) (dec sig (n + 1)).1 (dec sig (n + 1)).2
      (Diag.whiskerLeft0 w n) (Rew.shift (n + 1) (innerOffset w.cospans.length n)) (opLUp W n)
      (PL W n).1 (PL W n).2
  | 0 => hypL0 hL hw
  | n + 1 => by
    let _ := instInhabitedDiag (n + 1)
    exact ((hypL hL hw n).succ (sound_ops hL (n + 1)) (fwdSound_ops sig (n + 1))
      (bwd_cod_ops sig (n + 1)).1 (codOK_ops sig (n + 1))).congr (fun _ => rfl) (fun _ => rfl)

/-- **Decoding commutes with left whiskering.** -/
theorem decD_whiskerLeft0 (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) (n : Nat) {d : Diag (n + 1)}
    (hd : (ops sig (n + 1)).checkD d = .ok ()) {X : (LL sig (n + 1)).Obj}
    (hX : decD sig (n + 1) d = some X) (hP : (PL W n).1 X) :
    decD sig (n + 1) (Diag.whiskerLeft0 w n d) = some ((opLUp W n).o X) :=
  (hypL hL hw n).obj d X hd hX hP

/-- **Rewrites: decoding commutes with left whiskering** (the rewrite shifted by `|w|` at the
innermost level). -/
theorem decR_whiskerLeft0 (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) (n : Nat) {d e : Diag (n + 1)} {r : Rew (n + 1)}
    (hd : (ops sig (n + 1)).checkD d = .ok ()) (hr : (ops sig (n + 1)).checkR r d = .ok e)
    {f : (LL sig (n + 1)).Mor} (hf : decR sig (n + 1) d r = some f)
    (hP : (PL W n).1 ((LL sig (n + 1)).src f)) :
    decR sig (n + 1) (Diag.whiskerLeft0 w n d)
      (Rew.shift (n + 1) (innerOffset w.cospans.length n) r) = some ((opLUp W n).m f) :=
  (hypL hL hw n).mor d r e f hd hr hf hP

/-- **The side conditions of a checked code** say that its 1-dimensional source starts where
`w` ends. -/
theorem pl_iff (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) : ∀ (n : Nat) {d : Diag (n + 1)},
    (ops sig (n + 1)).checkD d = .ok () → ∀ {X : (LL sig (n + 1)).Obj},
    decD sig (n + 1) d = some X → ((PL W n).1 X ↔ w.tgt sig = .ok (Diag.src1 n d).src)
  | 0, d, _, X, hX => by
    have h1 := src_of_decD1 (sig := sig) (w := d) hX
    simp only [Diag.src1]
    rw [h1, tgt_of_decD1 hw]
    exact ⟨fun h => congrArg _ h, fun h => Except.ok.inj h⟩
  | n + 1, d, hd, X, hX => by
    let _ := instInhabitedDiag (n + 1)
    have hw' := (hypL hL hw n).walk (sound_ops hL (n + 1)) (fwdSound_ops sig (n + 1)) hd hX
    change POz (PL W n).1 (PL W n).2 X ↔ _
    rw [hw']
    obtain ⟨sl, hsl, -, hreg, -⟩ := decZ_some hX
    have e := hreg 0
    simp only [Fin.val_zero, Nat.mul_zero] at e
    rw [slicesAux_head hsl] at e
    have hds : (ops sig (n + 1)).checkD d.src = .ok () := by
      change (do (ops sig (n + 1)).checkD d.src; walkCheck (ops sig (n + 1)) 0 d.src d.cospans) =
        Except.ok () at hd
      obtain ⟨u, hu, -⟩ := bind_ok.mp hd
      cases u; exact hu
    exact pl_iff hL hw n hds e

/-! ## The dense side conditions -/

theorem opLUp_id (W : Zigzag (labLevel sig)) : ∀ k (A : (LL sig (k + 1)).Obj),
    (opLUp W k).m ((LL sig (k + 1)).id A) = (LL sig (k + 1)).id ((opLUp W k).o A)
  | 0, A => zmapL_id A W
  | k + 1, A => liftZM_id (opLUp_id W k) A

theorem pl_id (W : Zigzag (labLevel sig)) : ∀ k (A : (LL sig (k + 1)).Obj),
    (PL W k).1 A → (PL W k).2 ((LL sig (k + 1)).id A)
  | 0, _, h => ⟨h, h, fun _ => rfl⟩
  | k + 1, _, h => ⟨h, h, fun j => pl_id W k _ (h.2.1 j), fun _ => rfl⟩

/-- **The side conditions of left whiskering** hold for valid diagrams, with valid whiskering,
that satisfy the junction conditions. -/
theorem vl_of_pl (hL : LabelLawful sig) (W : Zigzag (labLevel sig)) : ∀ k,
    (∀ X, (LL sig (k + 1)).ObjOK X → (LL sig (k + 1)).ObjOK ((opLUp W k).o X) →
      (PL W k).1 X → (VLUp W k).1 X) ∧
    (∀ f, (LL sig (k + 1)).MorOK f → (LL sig (k + 1)).MorOK ((opLUp W k).m f) →
      (PL W k).2 f → (VLUp W k).2 f)
  | 0 => ⟨fun X hX hF hP => ⟨hX, hF, hP⟩, fun f hf hF hP =>
      ⟨hf, hF, ⟨ZMap.OK.dom_ok hf, ZMap.OK.dom_ok hF, hP.1⟩,
        ⟨ZMap.OK.cod_ok hf, ZMap.OK.cod_ok hF, hP.2.1⟩, hP.2.2⟩⟩
  | k + 1 => by
    obtain ⟨ihO, ihM⟩ := vl_of_pl hL W k
    have hl := (lawful_labLevel hL).iter (k + 1)
    have hO : ∀ X : Zigzag (LL sig (k + 1)), X.OK → (liftZ (opLUp W k) X).OK →
        POz (PL W k).1 (PL W k).2 X → VOz (opLUp W k) (VLUp W k).1 (VLUp W k).2 X :=
      fun X hX hF hP => ⟨hX, hF, fun i => ihO _ (hX.reg_ok i) (hF.reg_ok i) (hP.1 i),
        fun j => ihO _ (hX.sing_ok j) (hF.sing_ok j) (hP.2.1 j),
        fun j => ihM _ (hX.fwd_ok j) (hF.fwd_ok j) (hP.2.2.1 j),
        fun j => ihM _ (hX.bwd_ok j) (hF.bwd_ok j) (hP.2.2.2 j)⟩
    refine ⟨fun X hX hF hP => hO X hX hF hP, fun f hf hF hP => ?_⟩
    have hf' : ZMap.OK f := hf
    have hF' : ZMap.OK (liftZM (opLUp W k) f) := hF
    refine ⟨hf, hF, hO _ hf'.dom_ok hF'.dom_ok hP.1, hO _ hf'.cod_ok hF'.cod_ok hP.2.1,
      fun j => ihM _ (hf'.singC_ok j) (hF'.singC_ok j) (hP.2.2.1 j), fun i => ?_⟩
    rw [hP.2.2.2 i]
    have hA := hf'.dom_ok.reg_ok (f.reg i)
    have hFA := hF'.dom_ok.reg_ok (f.reg i)
    refine ihM _ (hl.id_ok _ hA) ?_ (pl_id W k _ (hP.1.1 _))
    rw [opLUp_id W k]
    exact hl.id_ok _ hFA

/-! ## Codes -/

/-- **Left whiskering, for codes.** Whiskering a checked code on the left by a checked typed
1-diagram `w`, along the 0-boundary where `w` ends, preserves and reflects local typing (when
the whiskered code checks). -/
theorem localTyped_whiskerLeft0 {P : CheckedPres} (hL : LabelLawful P.sig) {w : Diag 1}
    (hw : w.check P.sig = .ok ()) (hwt : LocalTyped P 1 w) (n : Nat) {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hφ : (Diag.whiskerLeft0 w n d).check P.sig = .ok ())
    (hj : w.tgt P.sig = .ok (Diag.src1 n d).src) :
    LocalTyped P (n + 1) (Diag.whiskerLeft0 w n d) ↔ LocalTyped P (n + 1) d := by
  obtain ⟨W, hW, hWok⟩ := decD_sound hL 1 hw
  obtain ⟨X, hX, hXok⟩ := decD_sound hL (n + 1) hd
  have hP := (pl_iff hL hW n hd hX).mpr hj
  have hdec := decD_whiskerLeft0 hL hW n hd hX hP
  obtain ⟨Y, hY, hYok⟩ := decD_sound hL (n + 1) hφ
  rw [hdec] at hY
  obtain rfl := Option.some.inj hY
  have hV := (vl_of_pl hL W n).1 X hXok hYok hP
  rw [localTyped_iff_D P _ hdec, localTyped_iff_D P _ hX]
  exact localTypedD_whiskerL hL hWok ((localTyped_iff_D P _ hW).mp hwt) n hV

end Diagram.Typing
