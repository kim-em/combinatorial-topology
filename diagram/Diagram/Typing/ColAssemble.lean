module

public import Diagram.Typing.ColDense
public import Diagram.Typing.CompWin

/-!
# Diagram.Typing.ColAssemble — the windows of a cone at one column, assembled (K2, MergeCover)

* `comp_win'`: `comp_win` with the segment list of the composite produced.
* `unhit_win`: at a source height where the source leg's window decodes to an identity, the
  windows of the regular witness and of the singular witness agree.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **`comp_win`**, producing the segment list of the composite. -/
theorem comp_win' (hL : LabelLawful sig) {X Y Z : DiagN Cell0 Rew0} {sl : List (Diag 0)}
    (hX : Diag.check (n := 1) sig X = .ok ())
    (hsl : slicesAux (ops sig 0) X.source X.cospans = .ok sl)
    {f g r : List (Cone Rew0)} (hf : (ops sig 1).checkR f X = .ok Y)
    (hg : (ops sig 1).checkR g Y = .ok Z) (hc : (ops sig 1).comp X f g = .ok r)
    {fsf fsg : List (Seg Rew0)} (hfs : segsOf 0 X.cospans.length f = some fsf)
    (hgs : segsOf 0 Y.cospans.length g = some fsg) {v : Nat} (hv : v < fsg.length) :
    ∃ fsr : List (Seg Rew0), segsOf 0 X.cospans.length r = some fsr ∧ v < fsr.length ∧
      winW fsr v 1 = winW fsf (segStart fsg v) (winW fsg v 1) ∧
      (ops sig 1).comp (winD X sl fsf (segStart fsg v) (winW fsg v 1))
        (winC fsf (segStart fsg v) (winW fsg v 1)) (winC fsg v 1) = .ok (winC fsr v 1) := by
  obtain ⟨h, hh, hhc⟩ := (sound_ops hL 1).compOK _ _ _ _ _ hX hf hg
  rw [hc] at hh
  obtain rfl := Except.ok.inj hh
  obtain ⟨-, fsr, -, hfsr, -⟩ := checkR_segsOK hhc
  obtain ⟨slf, fsf', hslf, hfsf', hsegf, -⟩ := checkR_segsOK hf
  obtain rfl := Option.some.inj (hfs.symm.trans hfsf')
  have hlen : fsf.length = Y.cospans.length := hsegf.length.symm
  have hgs' : segsOf 0 fsf.length g = some fsg := by rw [hlen]; exact hgs
  obtain ⟨h1, -, h3, h4⟩ := comp_win hX hsl hf hg hc hfs hgs' hfsr hv
  exact ⟨fsr, hfsr, h1, h3, h4⟩

/-- **An identity window of the source leg**: the regular witness and the singular witness have
the same window, of the same width, and the source leg's window has no cones. -/
theorem unhit_win (hL : LabelLawful sig) {X Y Z : DiagN Cell0 Rew0} {sl : List (Diag 0)}
    (hX : Diag.check (n := 1) sig X = .ok ())
    (hsl : slicesAux (ops sig 0) X.source X.cospans = .ok sl)
    {f g r : List (Cone Rew0)} (hf : (ops sig 1).checkR f X = .ok Y)
    (hg : (ops sig 1).checkR g Y = .ok Z) (hc : (ops sig 1).comp X f g = .ok r)
    {fsf fsg : List (Seg Rew0)} (hfs : segsOf 0 X.cospans.length f = some fsf)
    (hgs : segsOf 0 Y.cospans.length g = some fsg) {v : Nat} (hv : v < fsg.length)
    {W : Zigzag (labLevel sig)} {GS : ZMap (labLevel sig)}
    (hWF : WinPart sig X f (segStart fsg v) (winW fsg v 1) (ZMap.id W))
    (hWS : WinPart sig Y g v 1 GS) (hW : GS.dom = W) :
    ∃ fsr : List (Seg Rew0), segsOf 0 X.cospans.length r = some fsr ∧ v < fsr.length ∧
      winC fsr v 1 = winC fsg v 1 ∧ winW fsr v 1 = winW fsg v 1 ∧
      winC fsf (segStart fsg v) (winW fsg v 1) = [] ∧
      winW fsf (segStart fsg v) (winW fsg v 1) = winW fsg v 1 := by
  obtain ⟨fsr, hfsr, hvr, hwr, hcr⟩ := comp_win' hL hX hsl hf hg hc hfs hgs hv
  obtain ⟨X1, cX1, rX1, dX1, -, -, lX1, -, -⟩ := winPart_unpack hWF hfs hsl
  obtain ⟨slY, hslY, -⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0)
    (codOK_ops sig 1 _ _ _ hX hf)
  obtain ⟨Y1, cY1, rY1, dY1, -, -, lY1, -, -⟩ := winPart_unpack hWS hgs hslY
  have e0 : winC fsf (segStart fsg v) (winW fsg v 1) = [] := id_code hL cX1 rX1 dX1
  -- the two windows decode to the same diagram
  obtain ⟨-, -, -, -, -, -, hdX, -⟩ := decRS_facts (n := 0) rX1 dX1
  obtain ⟨-, -, -, -, -, -, hdY, -⟩ := decRS_facts (n := 0) rY1 dY1
  have eW : winD X sl fsf (segStart fsg v) (winW fsg v 1) = winD Y slY fsg v 1 := by
    refine (sound_ops hL 1).injO _ _ W cX1 cY1 ?_ ?_
    · exact hdX
    · rw [← hW]; exact hdY
  have hcomp : (ops sig 1).comp (winD X sl fsf (segStart fsg v) (winW fsg v 1))
      (winC fsf (segStart fsg v) (winW fsg v 1)) (winC fsg v 1) = .ok (winC fsg v 1) := by
    have key : ∀ (a : DiagN Cell0 Rew0) (x : List (Cone Rew0)), a = winD Y slY fsg v 1 → x = [] →
        (ops sig 1).comp a x (winC fsg v 1) = .ok (winC fsg v 1) := by
      rintro a x rfl rfl; exact comp_nil_left cY1 rY1
    exact key _ _ eW e0
  obtain e1 := (Except.ok.inj (hcr.symm.trans hcomp))
  have ew : winW fsf (segStart fsg v) (winW fsg v 1) = winW fsg v 1 := by
    exact lX1.symm.trans ((congrArg (fun a : DiagN Cell0 Rew0 => a.cospans.length) eW).trans lY1)
  exact ⟨fsr, hfsr, hvr, e1, hwr.trans ew, e0, ew⟩

end Diagram.Typing
