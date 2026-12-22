module

public import Diagram.Typing.OrientBubble

/-!
# Diagram.Typing.OrientRestrict — zero-transforming checked codes

`zeroG g` swaps the positive and zero orientations of an invertible generator `g`. It is an
injective relabelling that keeps generators, and the checks of `ops sig` read only generators,
whether a point's orientation is allowed, and (for a cancellation step) whether the two
orientations differ (`isCancel_inj`). So zero-transforming is a context operation over
`ops sig` (`ctxZ`): it commutes with checking and composing (`zero_checkD`, `zero_checkR`,
`zero_comp`).

Before cancellation steps were admitted between any two orientations (homotopy-rs
`colimit_base`), only steps into the zero orientation were, `zeroG` broke them, and this file
restricted the operations and reflected codes without such steps into them.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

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

/-- **Zero-transforming at every level** is a context operation, when `g` is invertible. -/
theorem ctxZ (hinv : isInvertible sig g = true) :
    ∀ n, CtxOK (ops sig n) (rlD (zeroG g) n) (rlR (zeroG g) n) (fun _ => True) :=
  ctxOK_rl sig (zeroG_gen g) (zeroG_inj g) (fun c _ => zeroG_oriOK hinv c)
    (fun a b l _ => isCancel_inj (zeroG_gen g) (zeroG_inj g) a b l)

theorem zero_checkD (hinv : isInvertible sig g = true) {n : Nat} {x : Diag n}
    (hx : (ops sig n).checkD x = .ok ()) :
    (ops sig n).checkD (rlD (zeroG g) n x) = .ok () :=
  (ctxZ hinv n).checkD x hx trivial

/-- **Zero-transforming commutes with checking.** -/
theorem zero_checkR (hinv : isInvertible sig g = true) {n : Nat} {x y : Diag n} {r : Rew n}
    (hx : (ops sig n).checkD x = .ok ()) (h : (ops sig n).checkR r x = .ok y) :
    (ops sig n).checkR (rlR (zeroG g) n r) (rlD (zeroG g) n x) = .ok (rlD (zeroG g) n y) :=
  (ctxZ hinv n).checkR r x y hx trivial h

/-- **Zero-transforming commutes with composing** out of a checked diagram. -/
theorem zero_comp (hinv : isInvertible sig g = true) {n : Nat} {x : Diag n} {f e h : Rew n}
    (hx : (ops sig n).checkD x = .ok ()) (hc : (ops sig n).comp x f e = .ok h) :
    (ops sig n).comp (rlD (zeroG g) n x) (rlR (zeroG g) n f) (rlR (zeroG g) n e) =
      .ok (rlR (zeroG g) n h) :=
  (ctxZ hinv n).comp x f e h hx trivial hc

end Zero

section Slices

variable {D R : Type} {o' : LevelOps D R}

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

end Slices

end Diagram.Typing
