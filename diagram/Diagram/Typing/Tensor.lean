module

public import Diagram.Typing.WhiskerDecL

/-!
# Diagram.Typing.Tensor — the horizontal composite of 2-diagrams

`Diag.tensor2 d e` is `(d ▷ src e) ; (tgt d ◁ e)`. By composition (`localTyped_comp`) and the
two whiskerings (`localTyped_whiskerRight0`, `localTyped_whiskerLeft0`) it is typed iff `d`
and `e` are, given that the whiskering 1-diagrams are typed (`localTyped_tensor2`).

Along the way: the target of a code is its last slice (`tgt_slices`), it decodes to the last
regular slice (`decD_tgt`) and is checked (`check_tgt`), and right whiskering commutes with
taking the target (`tgt_whiskerRight0_one`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-! ## Boundaries of codes -/

theorem tgt_slices {n : Nat} {d : Diag (n + 1)} {t : Diag n} (h : d.tgt sig = .ok t) :
    ∃ sl, slicesAux (ops sig n) d.src d.cospans = .ok sl ∧ sl.getLast? = some t := by
  simp only [Diag.tgt, Diag.slices] at h
  change (slicesAux (ops sig n) d.src d.cospans >>= _) = _ at h
  rcases hsl : slicesAux (ops sig n) d.src d.cospans with e | sl
  · rw [hsl] at h; cases h
  · rw [hsl] at h
    simp only [bind, Except.bind] at h
    refine ⟨sl, rfl, ?_⟩
    split at h
    · rename_i t' ht; rw [ht]; exact congrArg some (Except.ok.inj h)
    · cases h

theorem getD_last_of_getLast? {α : Type} [Inhabited α] {l : List α} {t : α} {k : Nat}
    (hl : l.length = k + 1) (h : l.getLast? = some t) : l.getD k default = t := by
  rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel] at h
  rw [List.getD_eq_getElem?_getD, h]; rfl

/-- **The target of a code decodes to the last regular slice.** -/
theorem decD_tgt {n : Nat} {d : Diag (n + 1)} {X : (LL sig (n + 1)).Obj}
    (hX : decD sig (n + 1) d = some X) {t : Diag n} (ht : d.tgt sig = .ok t) :
    decD sig n t = some (X.reg (Fin.last _)) := by
  let _ := instInhabitedDiag n
  obtain ⟨sl, hsl, hk, hreg, -⟩ := decZ_some (o := ops sig n) (L := LL sig n)
    (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) hX
  obtain ⟨sl', hsl', hlast⟩ := tgt_slices ht
  have hsl'' : slicesAux (ops sig n) d.src d.cospans = .ok sl := hsl
  rw [hsl''] at hsl'; obtain rfl := Except.ok.inj hsl'
  have hl := (slicesAux_spec hsl).1
  have e := hreg (Fin.last _)
  simp only [Fin.val_last] at e
  rw [getD_last_of_getLast? (by rw [hl, ← hk]) hlast] at e
  exact e

/-- **The target of a checked code is checked.** -/
theorem check_tgt {n : Nat} {d : Diag (n + 1)} (hd : d.check sig = .ok ()) {t : Diag n}
    (ht : d.tgt sig = .ok t) : t.check sig = .ok () := by
  let _ := instInhabitedDiag n
  obtain ⟨sl, hsl, hok⟩ := checkD_slices (fwdSound_ops sig n)
    (d := (show DiagN (Diag n) (Rew n) from d)) hd
  obtain ⟨sl', hsl', hlast⟩ := tgt_slices ht
  have hsl'' : slicesAux (ops sig n) d.src d.cospans = .ok sl := hsl
  rw [hsl''] at hsl'; obtain rfl := Except.ok.inj hsl'
  have hl := (slicesAux_spec hsl).1
  have := hok.reg_ok _ le_rfl
  rw [getD_last_of_getLast? hl hlast] at this
  exact this

/-- **The source of a checked code is checked.** -/
theorem check_src {n : Nat} {d : Diag (n + 1)} (hd : d.check sig = .ok ()) :
    d.src.check sig = .ok () := by
  change (do (ops sig n).checkD d.src; walkCheck (ops sig n) 0 d.src d.cospans) =
    Except.ok () at hd
  obtain ⟨u, hu, -⟩ := bind_ok.mp hd
  cases u; exact hu

/-- **Right whiskering commutes with the target.** -/
theorem tgt_whiskerRight0_one (hL : LabelLawful sig) {w : Diag 1} {W : Zigzag (labLevel sig)}
    (hw : decD sig 1 w = some W) {d : Diag 2} {t : Diag 1} (ht : d.tgt sig = .ok t) :
    (Diag.whiskerRight0 w 1 d).tgt sig = .ok (Diag.comp t w) := by
  obtain ⟨sl, hsl, hlast⟩ := tgt_slices ht
  have H := hypR0 hL hw
  have hm := slicesAux_map H.fwd H.bwd d.cospans d.src sl hsl
  rw [map_cmap_id] at hm
  simp only [Diag.tgt, Diag.slices]
  change (slicesAux (ops sig 1) (Diag.whiskerRight0 w 0 d.src) d.cospans >>= _) = _
  rw [hm]
  simp only [bind, Except.bind, List.getLast?_map, hlast, Option.map_some]
  rfl

/-! ## The horizontal composite -/

theorem tensor2_eq {d e : Diag 2} {t : Diag 1} (ht : d.tgt sig = .ok t) :
    Diag.tensor2 sig d e =
      .ok (Diag.comp (Diag.whiskerRight0 e.src 1 d) (Diag.whiskerLeft0 t 1 e)) := by
  simp only [Diag.tensor2, ht]; rfl

/-- **The horizontal composite of 2-diagrams.** For checked `d` and `e` glued along the
0-boundary (`tgt (src d) = src (src e)`), with typed whiskering 1-diagrams `src e` and `tgt d`
and checked whiskered codes, `d ⊗ e` is typed iff `d` and `e` are. -/
theorem localTyped_tensor2 {P : CheckedPres} (hL : LabelLawful P.sig) {d e : Diag 2}
    (hd : d.check P.sig = .ok ()) (he : e.check P.sig = .ok ()) {t : Diag 1}
    (ht : d.tgt P.sig = .ok t) (hj : d.src.tgt P.sig = .ok e.src.src)
    (hEs : LocalTyped P 1 e.src) (hTd : LocalTyped P 1 t)
    (hA : (Diag.whiskerRight0 e.src 1 d).check P.sig = .ok ())
    (hB : (Diag.whiskerLeft0 t 1 e).check P.sig = .ok ()) {de : Diag 2}
    (hde : Diag.tensor2 P.sig d e = .ok de) :
    LocalTyped P 2 de ↔ LocalTyped P 2 d ∧ LocalTyped P 2 e := by
  rw [tensor2_eq ht] at hde
  obtain rfl := (Except.ok.inj hde).symm
  have hEsc := check_src he
  have htc := check_tgt hd ht
  obtain ⟨W, hW, -⟩ := decD_sound hL 1 hEsc
  obtain ⟨T, hT, -⟩ := decD_sound hL 1 htc
  obtain ⟨X, hX, -⟩ := decD_sound hL 2 hd
  obtain ⟨Y, hY, -⟩ := decD_sound hL 2 he
  have hP : (PR W 1).1 X := (pr_iff hL hW 1 hd hX).mpr hj
  have hjL : t.tgt P.sig = .ok (Diag.src1 1 e).src := by
    have e1 := decD_tgt hX ht
    rw [hT] at e1
    obtain rfl := Option.some.inj e1
    rw [tgt_of_decD1 hT]
    show _ = Except.ok e.src.src
    rw [src_of_decD1 hW]
    exact congrArg Except.ok (hP.1 (Fin.last _))
  have hPL : (PL T 1).1 Y := (pl_iff hL hT 1 he hY).mpr hjL
  rw [localTyped_comp (decD_whiskerRight0 hL hW 1 hd hX hP) (decD_whiskerLeft0 hL hT 1 he hY hPL)
      (tgt_whiskerRight0_one hL hW ht),
    localTyped_whiskerRight0 hL hEsc hEs 1 hd hA hj,
    localTyped_whiskerLeft0 hL htc hTd 1 he hB hjL]

end Diagram.Typing
