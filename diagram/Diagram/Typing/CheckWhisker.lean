module

public import Diagram.Typing.CheckLift

/-!
# Diagram.Typing.CheckWhisker — whiskered codes are checked

Whiskering a checked 2-diagram by a checked 1-diagram along the 0-boundary, where the two
meet, gives a checked code (`check_whiskerRight0_one`, `check_whiskerLeft0_one`). The checks
of the 2-diagram's rewrites only read the slices their cones reach (`CheckLift`), so they hold
in the wider context.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

section Generic

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

/-- **Right context, generically.** -/
theorem checkD_whiskR (hf : FwdSound o) (hb : BwdComplete o) {w : DiagN D R}
    (hw : (succOps o).checkD w = .ok ()) {d : DiagN (DiagN D R) (List (Cone R))}
    (hd : (succOps (succOps o)).checkD d = .ok ())
    (hj : walkEnd o d.source.source d.source.cospans = .ok w.source) :
    (succOps (succOps o)).checkD ⟨⟨d.source.source, d.source.cospans ++ w.cospans⟩, d.cospans⟩ =
      .ok () := by
  obtain ⟨slw, hslw, -⟩ := checkD_slices hf hw
  have := checkD_map (o := succOps o) (φ := fun x => ⟨x.source, x.cospans ++ w.cospans⟩)
    (ρ := fun r => r) (Q := fun x => walkEnd o x.source x.cospans = .ok w.source)
    (fun r x y _ hq hr => by
      obtain ⟨-, -, -, -, hy⟩ := checkR_parts hr
      rw [hy]
      exact checkR_append hr hq hslw)
    (fun r x y _ hr => by
      show _ ↔ walkEnd o y.source y.cospans = _
      rw [walkEnd_checkR hf hb hr])
    (fun r x y h => bwd_append h w.cospans)
    (fun x hx hq => checkD_append hf hx hq hw) hd hj
  rwa [map_cmap_id] at this

/-- **Left context, generically**: the rewrites move up past `w`. -/
theorem checkD_whiskL (hf : FwdSound o) {w : DiagN D R}
    (hw : (succOps o).checkD w = .ok ()) {d : DiagN (DiagN D R) (List (Cone R))}
    (hd : (succOps (succOps o)).checkD d = .ok ())
    (hj : walkEnd o w.source w.cospans = .ok d.source.source) :
    (succOps (succOps o)).checkD ⟨⟨w.source, w.cospans ++ d.source.cospans⟩,
      d.cospans.map (cmap (shiftC w.cospans.length))⟩ = .ok () :=
  checkD_map (o := succOps o) (φ := fun x => ⟨w.source, w.cospans ++ x.cospans⟩)
    (ρ := shiftC w.cospans.length) (Q := fun x => walkEnd o w.source w.cospans = .ok x.source)
    (fun r x y _ hq hr => checkR_prepend hr hq)
    (fun r x y _ hr => by
      obtain ⟨-, -, -, -, hy⟩ := checkR_parts hr
      show _ ↔ _ = Except.ok y.source
      rw [hy])
    (fun r x y h => bwd_prepend h w.source w.cospans)
    (fun x hx hq => checkD_append hf hw hq hx) hd hj

end Generic

variable {sig : Signature}

/-- **Right whiskering keeps codes checked**, in dimension 2. -/
theorem check_whiskerRight0_one {w : Diag 1} (hw : w.check sig = .ok ()) {d : Diag 2}
    (hd : d.check sig = .ok ()) (hj : d.src.tgt sig = .ok w.src) :
    (Diag.whiskerRight0 w 1 d).check sig = .ok () := by
  let _ := instInhabitedDiag 0
  rw [Diag.tgt_eq_walkEnd] at hj
  exact checkD_whiskR (o := ops sig 0) (fwdSound_ops sig 0) (bwd_cod_ops sig 0).1 hw hd hj

/-- **Left whiskering keeps codes checked**, in dimension 2. -/
theorem check_whiskerLeft0_one {w : Diag 1} (hw : w.check sig = .ok ()) {d : Diag 2}
    (hd : d.check sig = .ok ()) (hj : w.tgt sig = .ok d.src.src) :
    (Diag.whiskerLeft0 w 1 d).check sig = .ok () := by
  let _ := instInhabitedDiag 0
  rw [Diag.tgt_eq_walkEnd] at hj
  have h := checkD_whiskL (o := ops sig 0) (fwdSound_ops sig 0) hw hd hj
  have e : ∀ c : Cospan (Rew 1), Cospan.shift 1 (innerOffset (Diag.cospans w).length 0) c =
      cmap (R := List (Cone (Rew 0))) (shiftC (Diag.cospans w).length) c := fun c => by
    show Cospan.mk _ _ = Cospan.mk _ _
    rw [shift1_eq, shift1_eq]
  show (ops sig 2).checkD (Diag.mk (Diag.whiskerLeft0 w 0 d.src)
    ((Diag.cospans d).map (Cospan.shift 1 (innerOffset (Diag.cospans w).length 0)))) = _
  rw [List.map_congr_left (fun c _ => e c)]
  exact h

end Diagram.Typing
