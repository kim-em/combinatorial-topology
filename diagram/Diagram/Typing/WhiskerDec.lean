module

public import Diagram.Typing.DecLift
public import Diagram.Typing.ConstDeg
public import Diagram.Typing.Whisker

/-!
# Diagram.Typing.WhiskerDec — decoding commutes with right whiskering

Right whiskering a code by a checked 1-diagram `w` (`Diag.whiskerRight0 w n`) decodes to right
whiskering by its decoding `W` (`opRUp W n`), for checked codes whose 1-dimensional slices all
end where `w` starts (`POR W n`). At the first level this is `decD_comp` and `decZM_append`
(`hypR0`); every level above is a lift (`LiftHyp.succ`, `hypR`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

section Id

variable {B : Level}

theorem extSing_id (A : Zigzag B) (w : Nat) : extSing (ZMap.id A) w = fun j => j := by
  funext ⟨j, hj⟩
  apply Fin.ext
  simp only [extSing]
  split
  · rfl
  · rename_i h
    change ¬ j < A.len at h
    show j - A.len + A.len = j
    omega

/-- Whiskering an identity gives an identity. -/
theorem zmapR_id (A W : Zigzag B) : zmapR (ZMap.id A) W = ZMap.id (zappend A W) := by
  have e := extSing_id A W.len
  unfold zmapR
  rw [e]
  simp only [ZMap.id]
  congr 1
  · exact regDual_id _
  · funext ⟨j, hj⟩
    simp only [zappend]
    split <;> rename_i h <;> simp only [h, ↓reduceDIte]
  · funext i
    exact congrArg (fun g => B.id ((zappend A W).reg (g i))) (regDual_id (A.len + W.len))

end Id

variable {sig : Signature}

/-! ## The side conditions -/

/-- The junction at the first level, on objects. -/
def POR0 (W : Zigzag (labLevel sig)) (X : Zigzag (labLevel sig)) : Prop :=
  X.reg (Fin.last _) = W.reg 0

/-- The junction at the first level, on maps, with identity regular components. -/
def PMR0 (W : Zigzag (labLevel sig)) (f : ZMap (labLevel sig)) : Prop :=
  POR0 W f.dom ∧ POR0 W f.cod ∧ ∀ i, f.regC i = (labLevel sig).id (f.dom.reg (f.reg i))

/-- The side conditions of right whiskering, at level `n + 1`. -/
def PR (W : Zigzag (labLevel sig)) : (n : Nat) →
    ((LL sig (n + 1)).Obj → Prop) × ((LL sig (n + 1)).Mor → Prop)
  | 0 => (POR0 W, PMR0 W)
  | n + 1 => (POz (PR W n).1 (PR W n).2, PMz (PR W n).1 (PR W n).2)

/-! ## Codes of the first level -/

theorem tgt_of_decD1 {x : Diag 1} {X : Zigzag (labLevel sig)} (h : decD sig 1 x = some X) :
    x.tgt sig = .ok (X.reg (Fin.last _)) := by
  obtain ⟨sl, hsl, hk, hreg, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := (show DiagN (Diag 0) (Rew 0) from x)) h
  have hl := (slicesAux_spec hsl).1
  have e := hreg (Fin.last _)
  simp only [Fin.val_last] at e
  change some _ = some _ at e
  simp only [Diag.tgt, Diag.slices]
  rw [hsl]
  simp only [bind, Except.bind]
  rw [List.getLast?_eq_getElem?, hl, ← hk]
  simp only [Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * X.len < sl.length by
    omega), Option.getD_some] at e
  simp only [pure, Except.pure]
  exact congrArg Except.ok (Option.some.inj e)

theorem src_of_decD1 {w : Diag 1} {W : Zigzag (labLevel sig)} (h : decD sig 1 w = some W) :
    w.src = W.reg 0 := by
  obtain ⟨sl, hsl, -, hreg, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := (show DiagN (Diag 0) (Rew 0) from w)) h
  have e := hreg 0
  simp only [Fin.val_zero, Nat.mul_zero] at e
  rw [slicesAux_head hsl] at e
  exact Option.some.inj e

theorem whiskerRight0_zero (w x : Diag 1) : Diag.whiskerRight0 w 0 x = Diag.comp x w := rfl

/-- **Objects of the first level.** -/
theorem decD_whiskerR0 {w : Diag 1} {W : Zigzag (labLevel sig)} (hw : decD sig 1 w = some W)
    {x : Diag 1} {X : Zigzag (labLevel sig)} (hx : decD sig 1 x = some X) (hj : POR0 W X) :
    decD sig 1 (Diag.whiskerRight0 w 0 x) = some (zappend X W) := by
  rw [whiskerRight0_zero]
  refine (decD_comp hx hw ?_).1
  rw [tgt_of_decD1 hx, src_of_decD1 hw]
  exact congrArg Except.ok hj

theorem length_source_of_sparseToDense {R : Type} {idR : R} {dom : List (Cospan R)}
    {cones : List (Cone R)} {bs : List (ConeBody R)} (h : sparseToDense idR dom cones = some bs) :
    (bs.flatMap ConeBody.source).length = dom.length := by
  unfold sparseToDense at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have := segsOf_width hs
  rw [length_flatMap_source_expandSegs _ _ _ (by omega)]; omega

/-- **Right whiskering at the first level.** -/
theorem hypR0 (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) :
    LiftHyp (ops sig 1) (LL sig 1) (dec sig 1).1 (dec sig 1).2 (Diag.whiskerRight0 w 0)
      (fun r => r) (opRUp W 0) (PR W 0).1 (PR W 0).2 := by
  have hS := sound_ops hL 1
  have hS0 := sound_ops hL 0
  have hglob : ∀ (x : Diag 1) r y f, (ops sig 1).checkD x = .ok () → (ops sig 1).checkR r x = .ok y →
      (dec sig 1).2 x r = some f → f.cod.reg (Fin.last _) = f.dom.reg (Fin.last _) := by
    intro x r y f hx hr hf
    obtain ⟨g, hg, hok, -, -⟩ := hS.mor x r y hx hr
    obtain rfl := some_inj_eq hg hf
    obtain ⟨_, _, _, _, _, _, _, _, _, hreg, _, hregC⟩ := decZM_some (o := ops sig 0)
      (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
      (d := (show DiagN (Diag 0) (Rew 0) from x)) hg
    have hok' : ZMap.OK g := hok
    have e := hok'.regC_tgt (Fin.last _)
    rw [hregC] at e
    erw [(lawful_labLevel hL).tgt_id] at e
    rw [hreg, regDual_last] at e
    exact e.symm
  exact
  { fwd := fun r x y h => by
      change (succOps (ops sig 0)).fwd r x = _ at h
      change (succOps (ops sig 0)).fwd r (Diag.mk x.src (x.cospans ++ w.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceFwd (ops sig 0) 0 r (x.cospans ++ w.cospans) >>= fun cs =>
        pure ({ source := x.source, cospans := cs } : DiagN (Diag 0) (Rew 0))) = _
      rw [spliceFwd_append (ops sig 0) r 0 _ _ _ hcs]; rfl
    bwd := fun r x y h => by
      change (succOps (ops sig 0)).bwd r x = _ at h
      change (succOps (ops sig 0)).bwd r (Diag.mk x.src (x.cospans ++ w.cospans)) = _
      simp only [succOps] at h ⊢
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure] at h
      obtain rfl := Except.ok.inj h
      change (spliceBwd (ops sig 0) 0 r (x.cospans ++ w.cospans) >>= fun cs =>
        pure ({ source := x.source, cospans := cs } : DiagN (Diag 0) (Rew 0))) = _
      rw [spliceBwd_append (ops sig 0) r 0 _ _ _ hcs]; rfl
    obj := fun x X _ hx hj => decD_whiskerR0 hw hx hj
    mor := fun x r y f hx hr hf hj => by
      have hjc : POR0 W f.cod := (hglob x r y f hx hr hf).trans hj
      obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, -⟩ := decZM_some (o := ops sig 0)
        (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
        (d := (show DiagN (Diag 0) (Rew 0) from x)) hf
      refine decZM_append (ops sig 0) hf (decD_whiskerR0 hw hX hj)
        (fun cs'' hcs'' => ?_) (fun sl' hsl' => ?_) ?_ ?_
      · rw [hcs] at hcs''
        obtain rfl := Except.ok.inj hcs''
        exact decD_whiskerR0 (x := Diag.mk x.src cs') hw hY hjc
      · obtain ⟨slw, hslw, -, -, hsw, -⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
          (dO := (dec sig 0).1) (dM := (dec sig 0).2)
          (d := (show DiagN (Diag 0) (Rew 0) from w)) hw
        have hlast : sl'.getLast? = some (show DiagN (Diag 0) (Rew 0) from w).source := by
          have h1 := tgt_of_decD1 hX
          simp only [Diag.tgt, Diag.slices] at h1
          change (slicesAux (ops sig 0) x.src x.cospans >>= _) = _ at h1
          have hsl'' : slicesAux (ops sig 0) x.src x.cospans = .ok sl' := hsl'
          rw [hsl''] at h1
          simp only [bind, Except.bind] at h1
          change _ = some w.src
          rw [src_of_decD1 hw, ← hj]
          split at h1
          · rename_i t ht; rw [ht]; exact congrArg some (Except.ok.inj h1)
          · cases h1
        refine ⟨slw.tail, slicesAux_append (ops sig 0) hsl' hlast hslw, fun j => ?_⟩
        have := hsw j
        rw [List.getD_eq_getElem?_getD, List.getElem?_tail, ← List.getD_eq_getElem?_getD]
        exact this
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
      change POR0 W f.dom ↔ POR0 W f.cod
      unfold POR0
      rw [hglob x r y f hx hr hf]
    pm := fun x r y f hx hr hf hj => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hregC⟩ := decZM_some (o := ops sig 0)
        (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
        (d := (show DiagN (Diag 0) (Rew 0) from x)) hf
      exact ⟨hj, (hglob x r y f hx hr hf).trans hj, hregC⟩
    idR := rfl
    id := fun A => zmapR_id A W }

/-! ## Every level -/

/-- **Right whiskering decodes, at every level.** -/
theorem hypR (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) : ∀ n,
    LiftHyp (ops sig (n + 1)) (LL sig (n + 1)) (dec sig (n + 1)).1 (dec sig (n + 1)).2
      (Diag.whiskerRight0 w n) (fun r => r) (opRUp W n) (PR W n).1 (PR W n).2
  | 0 => hypR0 hL hw
  | n + 1 => by
    let _ := instInhabitedDiag (n + 1)
    exact ((hypR hL hw n).succ (sound_ops hL (n + 1)) (fwdSound_ops sig (n + 1))
      (bwd_cod_ops sig (n + 1)).1 (codOK_ops sig (n + 1))).congr
      (fun d => by simp only [phiZ, map_cmap_id]; rfl) liftR_id

/-- **Decoding commutes with right whiskering.** -/
theorem decD_whiskerRight0 (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) (n : Nat) {d : Diag (n + 1)}
    (hd : (ops sig (n + 1)).checkD d = .ok ()) {X : (LL sig (n + 1)).Obj}
    (hX : decD sig (n + 1) d = some X) (hP : (PR W n).1 X) :
    decD sig (n + 1) (Diag.whiskerRight0 w n d) = some ((opRUp W n).o X) :=
  (hypR hL hw n).obj d X hd hX hP

/-- **Rewrites: decoding commutes with right whiskering.** -/
theorem decR_whiskerRight0 (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) (n : Nat) {d e : Diag (n + 1)} {r : Rew (n + 1)}
    (hd : (ops sig (n + 1)).checkD d = .ok ()) (hr : (ops sig (n + 1)).checkR r d = .ok e)
    {f : (LL sig (n + 1)).Mor} (hf : decR sig (n + 1) d r = some f)
    (hP : (PR W n).1 ((LL sig (n + 1)).src f)) :
    decR sig (n + 1) (Diag.whiskerRight0 w n d) r = some ((opRUp W n).m f) :=
  (hypR hL hw n).mor d r e f hd hr hf hP

/-- The 1-dimensional source of a code: its iterated source. -/
def Diag.src1 : (n : Nat) → Diag (n + 1) → Diag 1
  | 0, d => d
  | n + 1, d => Diag.src1 n d.src

/-- **The side conditions of a checked code** say that its 1-dimensional source ends where `w`
starts. -/
theorem pr_iff (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) : ∀ (n : Nat) {d : Diag (n + 1)},
    (ops sig (n + 1)).checkD d = .ok () → ∀ {X : (LL sig (n + 1)).Obj},
    decD sig (n + 1) d = some X → ((PR W n).1 X ↔ (Diag.src1 n d).tgt sig = .ok w.src)
  | 0, d, _, X, hX => by
    have h1 := tgt_of_decD1 (sig := sig) (x := d) hX
    simp only [Diag.src1]
    rw [h1, src_of_decD1 hw]
    exact ⟨fun h => congrArg _ h, fun h => Except.ok.inj h⟩
  | n + 1, d, hd, X, hX => by
    let _ := instInhabitedDiag (n + 1)
    have hw' := (hypR hL hw n).walk (sound_ops hL (n + 1)) (fwdSound_ops sig (n + 1)) hd hX
    change POz (PR W n).1 (PR W n).2 X ↔ _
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
    exact pr_iff hL hw n hds e

/-! ## The dense side conditions -/

theorem liftZM_id {L : Level} {F : LOp L} (hid : ∀ A, F.m (L.id A) = L.id (F.o A))
    (X : Zigzag L) : liftZM F (ZMap.id X) = ZMap.id (liftZ F X) := by
  simp only [liftZM, ZMap.id, hid]
  rfl

theorem opRUp_id (W : Zigzag (labLevel sig)) : ∀ k (A : (LL sig (k + 1)).Obj),
    (opRUp W k).m ((LL sig (k + 1)).id A) = (LL sig (k + 1)).id ((opRUp W k).o A)
  | 0, A => zmapR_id A W
  | k + 1, A => liftZM_id (opRUp_id W k) A

theorem pr_id (W : Zigzag (labLevel sig)) : ∀ k (A : (LL sig (k + 1)).Obj),
    (PR W k).1 A → (PR W k).2 ((LL sig (k + 1)).id A)
  | 0, _, h => ⟨h, h, fun _ => rfl⟩
  | k + 1, _, h => ⟨h, h, fun j => pr_id W k _ (h.2.1 j), fun _ => rfl⟩

/-- **The side conditions of whiskering** hold for valid diagrams, with valid whiskering, that
satisfy the junction conditions. -/
theorem vr_of_pr (hL : LabelLawful sig) (W : Zigzag (labLevel sig)) : ∀ k,
    (∀ X, (LL sig (k + 1)).ObjOK X → (LL sig (k + 1)).ObjOK ((opRUp W k).o X) →
      (PR W k).1 X → (VRUp W k).1 X) ∧
    (∀ f, (LL sig (k + 1)).MorOK f → (LL sig (k + 1)).MorOK ((opRUp W k).m f) →
      (PR W k).2 f → (VRUp W k).2 f)
  | 0 => ⟨fun X hX hF hP => ⟨hX, hF, hP⟩, fun f hf hF hP =>
      ⟨hf, hF, ⟨ZMap.OK.dom_ok hf, ZMap.OK.dom_ok hF, hP.1⟩,
        ⟨ZMap.OK.cod_ok hf, ZMap.OK.cod_ok hF, hP.2.1⟩, hP.2.2⟩⟩
  | k + 1 => by
    obtain ⟨ihO, ihM⟩ := vr_of_pr hL W k
    have hl := (lawful_labLevel hL).iter (k + 1)
    have hO : ∀ X : Zigzag (LL sig (k + 1)), X.OK → (liftZ (opRUp W k) X).OK →
        POz (PR W k).1 (PR W k).2 X → VOz (opRUp W k) (VRUp W k).1 (VRUp W k).2 X :=
      fun X hX hF hP => ⟨hX, hF, fun i => ihO _ (hX.reg_ok i) (hF.reg_ok i) (hP.1 i),
        fun j => ihO _ (hX.sing_ok j) (hF.sing_ok j) (hP.2.1 j),
        fun j => ihM _ (hX.fwd_ok j) (hF.fwd_ok j) (hP.2.2.1 j),
        fun j => ihM _ (hX.bwd_ok j) (hF.bwd_ok j) (hP.2.2.2 j)⟩
    refine ⟨fun X hX hF hP => hO X hX hF hP, fun f hf hF hP => ?_⟩
    have hf' : ZMap.OK f := hf
    have hF' : ZMap.OK (liftZM (opRUp W k) f) := hF
    refine ⟨hf, hF, hO _ hf'.dom_ok hF'.dom_ok hP.1, hO _ hf'.cod_ok hF'.cod_ok hP.2.1,
      fun j => ihM _ (hf'.singC_ok j) (hF'.singC_ok j) (hP.2.2.1 j), fun i => ?_⟩
    rw [hP.2.2.2 i]
    have hA := hf'.dom_ok.reg_ok (f.reg i)
    have hFA := hF'.dom_ok.reg_ok (f.reg i)
    refine ihM _ (hl.id_ok _ hA) ?_ (pr_id W k _ (hP.1.1 _))
    rw [opRUp_id W k]
    exact hl.id_ok _ hFA

/-! ## Codes -/

/-- **Right whiskering, for codes.** Whiskering a checked code by a checked typed 1-diagram `w`,
along the 0-boundary where `w` starts, preserves and reflects local typing (when the whiskered
code checks). -/
theorem localTyped_whiskerRight0 {P : CheckedPres} (hL : LabelLawful P.sig) {w : Diag 1}
    (hw : w.check P.sig = .ok ()) (hwt : LocalTyped P 1 w) (n : Nat) {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hφ : (Diag.whiskerRight0 w n d).check P.sig = .ok ())
    (hj : (Diag.src1 n d).tgt P.sig = .ok w.src) :
    LocalTyped P (n + 1) (Diag.whiskerRight0 w n d) ↔ LocalTyped P (n + 1) d := by
  obtain ⟨W, hW, hWok⟩ := decD_sound hL 1 hw
  obtain ⟨X, hX, hXok⟩ := decD_sound hL (n + 1) hd
  have hP := (pr_iff hL hW n hd hX).mpr hj
  have hdec := decD_whiskerRight0 hL hW n hd hX hP
  obtain ⟨Y, hY, hYok⟩ := decD_sound hL (n + 1) hφ
  rw [hdec] at hY
  obtain rfl := Option.some.inj hY
  have hV := (vr_of_pr hL W n).1 X hXok hYok hP
  rw [localTyped_iff_D P _ hdec, localTyped_iff_D P _ hX]
  exact localTypedD_whiskerR hL hWok ((localTyped_iff_D P _ hW).mp hwt) n hV

end Diagram.Typing
