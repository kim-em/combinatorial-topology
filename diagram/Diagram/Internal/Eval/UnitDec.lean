module

public import Diagram.Internal.Eval.Unit2

/-!
# Diagram.Internal.Eval.UnitDec — a unit strand is a degeneracy (PLAN §7.1 K1, §7.2 N4)

Deleting a unit strand from a 2-code does not change the normal form of its decoding: the
decoding `D` of the code is the target of a degeneracy out of the decoding `D₀` of the code with
the strand deleted, whose components insert the weak unit into every slice.

* `marked_topDeg`: in one 1-diagram, inserting a weak unit is a top-level degeneracy (`insDeg`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {sig : Signature}

/-- **In one 1-diagram, inserting a weak unit is a top-level degeneracy.** -/
theorem marked_topDeg (hL : LabelLawful sig) {r r₀ : Diag 1} {p : Nat} (hm : Marked r r₀ p)
    (hr : (ops sig 1).checkD r = .ok ()) {R R₀ : Zigzag (labLevel sig)}
    (hR : decD sig 1 r = some R) (hR₀ : decD sig 1 r₀ = some R₀) :
    ∃ hlen : R.len = R₀.len + 1, p ≤ R₀.len ∧ TopDeg (insDeg (labLevel sig) R₀ R hlen p) := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨src, a, b, e1, e2, rfl⟩ := hm
  change r = (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) at e1
  change r₀ = (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) at e2
  subst e1 e2
  have hr₀ := checkD_drop (o := ops sig 0) fwd0_u0 bwd0_u0 (Diagram.Internal.fwdSound_ops0 sig) hr
  change (do (ops sig 0).checkD src; walkCheck (ops sig 0) 0 src (a ++ u0 :: b)) =
    Except.ok () at hr
  obtain ⟨w, hsrc, hw⟩ := bind_ok.mp hr
  cases w
  obtain ⟨sl, hsl, hok⟩ := (walk_ok_iff (fwdSound_ops sig 0) 0 src _).mp ⟨hsrc, hw⟩
  obtain ⟨sl₀, hsl₀⟩ := slicesAux_mark_inv (D := Diag 0) (o := ops sig 0) u0 fwd0_u0 bwd0_u0 a b src sl hsl
  have e := slicesAux_mark (D := Diag 0) (o := ops sig 0) u0 fwd0_u0 bwd0_u0 a b src sl₀ hsl₀
  rw [hsl] at e
  obtain rfl := Except.ok.inj e
  have hlen₀ : sl₀.length = 2 * (a.length + b.length) + 1 := by
    rw [(slicesAux_spec hsl₀).1]; simp
  obtain ⟨sl', hsl', hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops sig 0)
    (L := labLevel sig) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
    (d := (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0)) hR
  obtain ⟨sl'', hsl'', hk₀, hreg₀, hsing₀, hfwd₀, hbwd₀⟩ := decZ_some (o := ops sig 0)
    (L := labLevel sig) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
    (d := (⟨src, a ++ b⟩ : DiagN Cell0 Rew0)) hR₀
  obtain rfl := Except.ok.inj (hsl'.symm.trans hsl)
  have e₀ : sl'' = sl₀ := Except.ok.inj (hsl''.symm.trans hsl₀)
  subst sl''
  have hkD : R.len = a.length + b.length + 1 := by
    have : R.len = (a ++ u0 :: b).length := hk
    simp only [List.length_append, List.length_cons] at this; omega
  have hkD₀ : R₀.len = a.length + b.length := by
    have : R₀.len = (a ++ b).length := hk₀
    simp only [List.length_append] at this; omega
  have hm : R.len = R₀.len + 1 := by omega
  have hp : 2 * a.length + 1 ≤ sl₀.length := by omega
  have hS := sound_ops hL 0
  have hLL := lawful_labLevel hL
  obtain ⟨X, hX, h⟩ := (sound_ops hL 1).obj (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) hr
  have eX : X = R := Option.some.inj (hX.symm.trans hR)
  subst X
  obtain ⟨X₀, hX₀, h₀⟩ := (sound_ops hL 1).obj (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) hr₀
  have eX₀ : X₀ = R₀ := Option.some.inj (hX₀.symm.trans hR₀)
  subst X₀
  refine ⟨hm, by omega, ?_⟩
  refine insDeg_topDeg (L := labLevel sig) hLL (D₀ := R₀) (D := R) (hm := hm)
    (k := a.length) h₀ h (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact some_congr2 (f := fun x (_ : Unit) => (dec sig 0).1 x) (b := ()) (b' := ()) (hreg i)
      (hreg₀ ⟨underAt a.length i.val, by have := i.isLt; unfold underAt; split <;> omega⟩)
      (ins2_reg sl₀ a.length hp i.val) rfl
  · intro j
    exact some_congr2 (f := fun x (_ : Unit) => (dec sig 0).1 x) (b := ()) (b' := ()) (hsing _)
      (hsing₀ j) (ins2_sing sl₀ a.length hp j.val) rfl
  · intro j
    exact some_congr2 (hfwd _) (hfwd₀ j) (ins2_fwd sl₀ a.length hp j.val)
      (congrArg Cospan.fwd (getElem_del a b u0 j.val (by simp; omega)).symm)
  · intro j
    exact some_congr2 (hbwd _) (hbwd₀ j) (ins2_bwd sl₀ a.length hp j.val)
      (congrArg Cospan.bwd (getElem_del a b u0 j.val (by simp; omega)).symm)
  · have eI : (a ++ u0 :: b)[a.length] = u0 := by simp
    exact some_congr2 (hfwd ⟨a.length, by omega⟩)
      (hS.decId _ _ (hok.reg_ok a.length (by simp)) (hreg ⟨a.length, by omega⟩)) rfl
      (congrArg Cospan.fwd eI)
  · have eI : (a ++ u0 :: b)[a.length] = u0 := by simp
    exact some_congr2 (hbwd ⟨a.length, by omega⟩)
      (hS.decId _ _ (hok.reg_ok (a.length + 1) (by simp)) (hreg ⟨a.length + 1, by omega⟩)) rfl
      (congrArg Cospan.bwd eI)

/-! ## The square: a rewrite commutes with inserting the unit -/

section Square

variable {L : Level}

/-- **A rewrite that carries the inserted unit commutes with the insertions.** If `F` restricts
to `F₀` away from the inserted units (singular map and witnesses), then inserting the unit before
`F₀` is inserting it after `F`. -/
theorem comp_ins_square (hL : Lawful L) {F₀ F : ZMap L} (hF₀ : F₀.OK) (hF : F.OK)
    (hg₀ : ∀ i, F₀.regC i = L.id (F₀.dom.reg (F₀.reg i)))
    (hg : ∀ i, F.regC i = L.id (F.dom.reg (F.reg i)))
    (hmR : F.dom.len = F₀.dom.len + 1) (hmS : F.cod.len = F₀.cod.len + 1) {p q : Nat}
    (hTR : TopDeg (insDeg L F₀.dom F.dom hmR p)) (hTS : TopDeg (insDeg L F₀.cod F.cod hmS q))
    (hsing : ∀ j, F.sing (skipAt F₀.dom.len p F.dom.len hmR j) =
      skipAt F₀.cod.len q F.cod.len hmS (F₀.sing j))
    (hsingC : ∀ j, F.singC (skipAt F₀.dom.len p F.dom.len hmR j) = F₀.singC j) :
    ZMap.comp F₀ (insDeg L F₀.cod F.cod hmS q) = ZMap.comp (insDeg L F₀.dom F.dom hmR p) F := by
  unfold ZMap.comp
  rw [dif_pos (show F₀.cod.len = (insDeg L F₀.cod F.cod hmS q).dom.len from rfl),
    dif_pos (show (insDeg L F₀.dom F.dom hmR p).cod.len = F.dom.len from rfl)]
  simp only [insDeg, Fin.cast_eq_self]
  have hs : (fun j => skipAt F₀.cod.len q F.cod.len hmS (F₀.sing j)) =
      fun j => F.sing (skipAt F₀.dom.len p F.dom.len hmR j) := funext fun j => (hsing j).symm
  congr 1
  · funext i
    rw [hF₀.reg_eq, hF.reg_eq]
    rw [← regDual_comp (skipAt_strictMono _ _ _ _).monotone, ← regDual_comp hF.mono, hs]
  · funext j
    rw [hsingC j]
    have h1 := hL.comp_id _ (hF₀.singC_ok j)
    rw [hF₀.singC_tgt] at h1
    have h2 := hL.id_comp _ (hF₀.singC_ok j)
    rw [hF₀.singC_src] at h2
    rw [h1, h2]
  · funext i
    have eA := hF₀.regC_tgt (regDual (skipAt F₀.cod.len q F.cod.len hmS) i)
    rw [hg₀, hL.tgt_id] at eA
    have eS := hTS.reg_eq hL i
    have eR := hTR.reg_eq hL (F.reg i)
    have eD := hF.regC_tgt i
    rw [hg, hL.tgt_id] at eD
    simp only [insDeg] at eS eR
    rw [hg₀, hg, eA, ← eS, ← eR, eD]

end Square

end Diagram.Internal.Eval
