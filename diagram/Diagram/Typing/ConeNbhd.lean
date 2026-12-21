module

public import Diagram.Typing.Words
public import Diagram.Typing.Pullback

/-!
# Diagram.Typing.ConeNbhd — neighbourhoods of singular points of 2-diagrams

At level one the base operations restrict and pull back along points only, so a restriction
of a 1-diagram is a window of it (`restrictZ_base`), and a pullback of a 1-diagram map along a
window records the domain window over it and the components of the map there
(`pullbackZ_base`). The restricted neighbourhood of a point `[sⱼ, sₜ]` of a 2-diagram is the
one-cospan diagram of the two pullbacks of the legs of cospan `j` along the window `[t, t+1]`
of the singular slice (`nbRes2_sing`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- The window `[lo, lo + n]` of a 1-diagram. -/
def winZ (X : Zigzag (labLevel sig)) (lo n : Nat) (h : lo + n ≤ X.len) :
    Zigzag (labLevel sig) where
  len := n
  reg i := X.reg ⟨lo + i.val, by omega⟩
  sing j := X.sing ⟨lo + j.val, by omega⟩
  fwd j := X.fwd ⟨lo + j.val, by omega⟩
  bwd j := X.bwd ⟨lo + j.val, by omega⟩

theorem restrict_base_eq {a b : Cell0} {e : Emb}
    (h : (NbOps.base (labLevel sig)).restrict a e = some b) : b = a := by
  cases e with
  | pt => exact (Option.some.inj h).symm
  | win => cases h

theorem pullback_base_eq {f g : LMor} {e e' : Emb}
    (h : (NbOps.base (labLevel sig)).pullback f e = some (e', g)) : g = f := by
  cases e with
  | pt => exact (congrArg Prod.snd (Option.some.inj h)).symm
  | win => cases h

/-- A restriction of a 1-diagram is a window. -/
theorem restrictZ_base {X Y : Zigzag (labLevel sig)} {lo hi : Nat} {ss : List Emb}
    (h : restrictZ (NbOps.base (labLevel sig)) X (.win lo hi ss) = some Y) :
    ∃ hh : lo + (hi - lo) ≤ X.len, Y = winZ X lo (hi - lo) hh := by
  obtain ⟨hlh, hhi, -, hN, hR, hS⟩ := restrictZ_spec _ h
  refine ⟨by omega, Zigzag.ext' hN (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)⟩
  · obtain ⟨hx, e, -, he⟩ := hR i.val (by omega)
    exact restrict_base_eq he
  · obtain ⟨hx, e, -, he, -, -⟩ := hS j.val j.isLt
    exact restrict_base_eq he
  · obtain ⟨hx, e, -, -, ⟨e', he⟩, -⟩ := hS j.val j.isLt
    exact pullback_base_eq he
  · obtain ⟨hx, e, -, -, -, ⟨e', he⟩⟩ := hS j.val j.isLt
    exact pullback_base_eq he

/-- **A pullback of a 1-diagram map along a window**: the domain window over it, the
codomain window, and the components of the map there. -/
theorem pullbackZ_base {f g : ZMap (labLevel sig)} {lo hi : Nat} {ss : List Emb} {E' : Emb}
    (h : pullbackZ (NbOps.base (labLevel sig)) f (.win lo hi ss) = some (E', g)) :
    ∃ (hlo : lo < f.cod.len + 1) (hhi : hi < f.cod.len + 1),
      (∃ hh, g.dom = winZ f.dom (f.reg ⟨lo, hlo⟩).val
        ((f.reg ⟨hi, hhi⟩).val - (f.reg ⟨lo, hlo⟩).val) hh) ∧
      (∃ hh, g.cod = winZ f.cod lo (hi - lo) hh) ∧ g.reg = regDual g.sing ∧
      (∀ j : Fin g.dom.len, ∃ hp : (f.reg ⟨lo, hlo⟩).val + j.val < f.dom.len,
        (f.sing ⟨_, hp⟩).val = lo + (g.sing j).val ∧ g.singC j = f.singC ⟨_, hp⟩) ∧
      (∀ k : Fin (g.cod.len + 1), ∃ hk : lo + k.val < f.cod.len + 1,
        g.regC k = f.regC ⟨_, hk⟩) := by
  obtain ⟨hlo, hhi, D, rfl, hX, hY, hreg, hS, hR⟩ := pullbackZ_inv _ h
  refine ⟨hlo, hhi, restrictZ_base hX, restrictZ_base hY, hreg, fun j => ?_, fun k => ?_⟩
  · obtain ⟨hp, e₀, e₁, h1, -, -, h2⟩ := hS j
    exact ⟨hp, h1, pullback_base_eq h2⟩
  · obtain ⟨hk, e₀, e₁, -, h2⟩ := hR k
    exact ⟨hk, pullback_base_eq h2⟩

/-- **The restricted neighbourhood of a singular point of a 2-diagram**: the one-cospan
diagram of the pullbacks of the legs along the window `[t, t+1]` of the singular slice. -/
theorem nbRes2_sing {P : CheckedPres} {D : Zigzag (LL P.sig 1)} {j t : Nat}
    {N : (LL P.sig 2).Obj} (hD : D.OK) (h : nbRes P 2 D [.singular j, .singular t] = some N) :
    ∃ (hj : j < D.len) (eA eB : Emb) (pA pB : ZMap (labLevel P.sig)),
      pullbackZ (NbOps.base (labLevel P.sig)) (D.fwd ⟨j, hj⟩) (.win t (t + 1) [.pt, .pt, .pt]) =
        some (eA, pA) ∧
      pullbackZ (NbOps.base (labLevel P.sig)) (D.bwd ⟨j, hj⟩) (.win t (t + 1) [.pt, .pt, .pt]) =
        some (eB, pB) ∧ pB.cod = pA.cod ∧
      N = ({ len := 1, reg := fun i => if i.val = 0 then pA.dom else pB.dom,
             sing := fun _ => pA.cod, fwd := fun _ => pA, bwd := fun _ => pB } :
             Zigzag (LL P.sig 1)) := by
  by_cases hj : j < D.len
  swap
  · simp [nbRes, NbOps.iter, NbOps.zz, nbhdZ, hj] at h
    cases h
  rw [nbRes_sing' (n := 1) D ⟨j, hj⟩ [.singular t]] at h
  unfold resSing at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨eA, pA⟩, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨eB, pB⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨RA, hRA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨SS, hSS, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨RB, hRB, hN⟩ := Option.map_eq_some_iff.mp h
  have he' : e = .win t (t + 1) [.pt, .pt, .pt] := by
    change nbhdZ (NbOps.base (labLevel P.sig)) (D.sing ⟨j, hj⟩) [.singular t] = some e at he
    by_cases ht : t < (D.sing ⟨j, hj⟩).len
    · simp [nbhdZ, ht, NbOps.base] at he; exact he.symm
    · simp [nbhdZ, ht] at he
  subst he'
  replace hA : pullbackZ (NbOps.base (labLevel P.sig)) (D.fwd ⟨j, hj⟩)
      (.win t (t + 1) [.pt, .pt, .pt]) = some (eA, pA) := hA
  replace hB : pullbackZ (NbOps.base (labLevel P.sig)) (D.bwd ⟨j, hj⟩)
      (.win t (t + 1) [.pt, .pt, .pt]) = some (eB, pB) := hB
  replace hRA : restrictZ (NbOps.base (labLevel P.sig)) (D.reg (⟨j, hj⟩ : Fin D.len).castSucc) eA = some RA := hRA
  replace hRB : restrictZ (NbOps.base (labLevel P.sig)) (D.reg (⟨j, hj⟩ : Fin D.len).succ) eB = some RB := hRB
  replace hSS : restrictZ (NbOps.base (labLevel P.sig)) (D.sing ⟨j, hj⟩)
      (.win t (t + 1) [.pt, .pt, .pt]) = some SS := hSS
  obtain ⟨_, _, DA, hEA, hXA, hYA, -⟩ := pullbackZ_inv _ hA
  obtain ⟨_, _, DB, hEB, hXB, hYB, -⟩ := pullbackZ_inv _ hB
  subst hEA hEB
  have s1 : (D.fwd ⟨j, hj⟩).dom = D.reg (⟨j, hj⟩ : Fin D.len).castSucc := hD.fwd_src _
  have s2 : (D.bwd ⟨j, hj⟩).dom = D.reg (⟨j, hj⟩ : Fin D.len).succ := hD.bwd_src _
  have s3 : (D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hD.fwd_tgt _
  obtain rfl : RA = pA.dom := Option.some.inj (hRA.symm.trans (by rw [← s1]; exact hXA))
  obtain rfl : RB = pB.dom := Option.some.inj (hRB.symm.trans (by rw [← s2]; exact hXB))
  obtain rfl : SS = pA.cod := Option.some.inj (hSS.symm.trans (by rw [← s3]; exact hYA))
  refine ⟨hj, _, _, pA, pB, hA, hB, ?_, hN.symm⟩
  have e1 : (D.fwd ⟨j, hj⟩).cod = (D.bwd ⟨j, hj⟩).cod :=
    (hD.fwd_tgt ⟨j, hj⟩).trans (hD.bwd_tgt ⟨j, hj⟩).symm
  rw [e1, hYB] at hYA
  exact (Option.some.inj hYA)

end Diagram.Typing
