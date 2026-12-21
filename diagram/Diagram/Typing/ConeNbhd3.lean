module

public import Diagram.Typing.PointKind

/-!
# Diagram.Typing.ConeNbhd3 — neighbourhoods of singular points of 3-diagrams

The restricted neighbourhood of a point `sⱼ :: q` of a valid diagram of dimension `n + 2` is
the one-cospan diagram `legsN pA pB` of the pullbacks of the two legs of cospan `j` along the
neighbourhood embedding of `q` in the singular slice (`nbRes_sing_legs`). This is
`nbRes2_sing` in every dimension.

At level one, a restriction of a 2-diagram along a window cuts every slice to a window of it
and every leg to a pullback of the leg along that window (`restrictZ_one`). At a point
`[sⱼ, sₜ, sᵤ]` of a 3-diagram the embedding in the singular slice is the cospan window
`[t, t+1]` whose singular slice is cut to `[u, u+1]` (`nbhd3_sing`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- The one-cospan diagram of two legs, one level up. -/
def legsN {n : Nat} (pA pB : ZMap (LL sig n)) : Zigzag (LL sig (n + 1)) where
  len := 1
  reg i := if i.val = 0 then pA.dom else pB.dom
  sing _ := pA.cod
  fwd _ := pA
  bwd _ := pB

theorem legsN_zero (pA pB : ZMap (labLevel sig)) : legsN (n := 0) pA pB = legsZ pA pB := rfl

/-- A pullback at a successor level restricts the domain along the pulled-back embedding. -/
theorem pullbackZ_dom {L : Level} {O : NbOps L} {f g : ZMap L} {E E' : Emb}
    (h : pullbackZ O f E = some (E', g)) :
    restrictZ O f.dom E' = some g.dom ∧ restrictZ O f.cod E = some g.cod := by
  cases E with
  | pt => cases h
  | win lo hi ss =>
    obtain ⟨_, _, D, -, hX, hY, -⟩ := pullbackZ_inv _ h
    exact ⟨hX, hY⟩

/-- **A restriction of a 2-diagram along a window**: every slice is cut to a window, and every
leg to its pullback along the window of the singular slice. -/
theorem restrictZ_one {X N : Zigzag (LL sig 1)} {lo hi : Nat} {ss : List Emb}
    (h : restrictZ (NbOps.iter (labLevel sig) 1) X (.win lo hi ss) = some N) :
    lo ≤ hi ∧ hi ≤ X.len ∧ ss.length = 2 * (hi - lo) + 1 ∧ ∃ _ : N.len = hi - lo,
      (∀ i (hi' : i < N.len + 1), ∃ (hx : lo + i < X.len + 1) (a b : Nat) (s : List Emb),
        ss[2 * i]? = some (.win a b s) ∧
        ∃ hh, N.reg ⟨i, hi'⟩ = winZ (X.reg ⟨lo + i, hx⟩) a (b - a) hh) ∧
      (∀ j (hj : j < N.len), ∃ (hx : lo + j < X.len) (a b : Nat) (s : List Emb),
        ss[2 * j + 1]? = some (.win a b s) ∧
        (∃ hh, N.sing ⟨j, hj⟩ = winZ (X.sing ⟨lo + j, hx⟩) a (b - a) hh) ∧
        (∃ e', pullbackZ (NbOps.base (labLevel sig)) (X.fwd ⟨lo + j, hx⟩) (.win a b s) =
          some (e', N.fwd ⟨j, hj⟩)) ∧
        (∃ e', pullbackZ (NbOps.base (labLevel sig)) (X.bwd ⟨lo + j, hx⟩) (.win a b s) =
          some (e', N.bwd ⟨j, hj⟩))) := by
  obtain ⟨h1, h2, h3, hN, hR, hS⟩ := restrictZ_spec _ h
  refine ⟨h1, h2, h3, hN, fun i hi' => ?_, fun j hj => ?_⟩
  · obtain ⟨hx, e, he, hr⟩ := hR i hi'
    cases e with
    | pt => cases hr
    | win a b s =>
      obtain ⟨hh, hw⟩ := restrictZ_base hr
      exact ⟨hx, a, b, s, he, hh, hw⟩
  · obtain ⟨hx, e, he, hr, hf, hb⟩ := hS j hj
    cases e with
    | pt => cases hr
    | win a b s =>
      obtain ⟨hh, hw⟩ := restrictZ_base hr
      exact ⟨hx, a, b, s, he, ⟨hh, hw⟩, hf, hb⟩

variable {P : CheckedPres}

/-- **The restricted neighbourhood of a singular point**, in every dimension `n + 2`: the
one-cospan diagram of the pullbacks of the legs along the neighbourhood of the rest of the
point in the singular slice. -/
theorem nbRes_sing_legs {n : Nat} {D : Zigzag (LL P.sig (n + 1))} {j : Nat} {q : List Height}
    {N : (LL P.sig (n + 2)).Obj} (hD : D.OK) (h : nbRes P (n + 2) D (.singular j :: q) = some N) :
    ∃ (hj : j < D.len) (E eA eB : Emb) (pA pB : ZMap (LL P.sig n)),
      (NbOps.iter (labLevel P.sig) (n + 1)).nbhd (D.sing ⟨j, hj⟩) q = some E ∧
      pullbackZ (NbOps.iter (labLevel P.sig) n) (D.fwd ⟨j, hj⟩) E = some (eA, pA) ∧
      pullbackZ (NbOps.iter (labLevel P.sig) n) (D.bwd ⟨j, hj⟩) E = some (eB, pB) ∧
      pB.cod = pA.cod ∧ N = legsN pA pB := by
  by_cases hj : j < D.len
  swap
  · simp [nbRes, NbOps.iter, NbOps.zz, nbhdZ, hj] at h
    cases h
  rw [nbRes_sing' (n := n + 1) D ⟨j, hj⟩ q] at h
  unfold resSing at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨eA, pA⟩, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨eB, pB⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨RA, hRA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨SS, hSS, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨RB, hRB, hN⟩ := Option.map_eq_some_iff.mp h
  replace hA : pullbackZ (NbOps.iter (labLevel P.sig) n) (D.fwd ⟨j, hj⟩) e = some (eA, pA) := hA
  replace hB : pullbackZ (NbOps.iter (labLevel P.sig) n) (D.bwd ⟨j, hj⟩) e = some (eB, pB) := hB
  replace hRA : restrictZ (NbOps.iter (labLevel P.sig) n)
      (D.reg (⟨j, hj⟩ : Fin D.len).castSucc) eA = some RA := hRA
  replace hRB : restrictZ (NbOps.iter (labLevel P.sig) n)
      (D.reg (⟨j, hj⟩ : Fin D.len).succ) eB = some RB := hRB
  replace hSS : restrictZ (NbOps.iter (labLevel P.sig) n) (D.sing ⟨j, hj⟩) e = some SS := hSS
  obtain ⟨hXA, hYA⟩ := pullbackZ_dom hA
  obtain ⟨hXB, hYB⟩ := pullbackZ_dom hB
  have s1 : (D.fwd ⟨j, hj⟩).dom = D.reg (⟨j, hj⟩ : Fin D.len).castSucc := hD.fwd_src _
  have s2 : (D.bwd ⟨j, hj⟩).dom = D.reg (⟨j, hj⟩ : Fin D.len).succ := hD.bwd_src _
  have s3 : (D.fwd ⟨j, hj⟩).cod = D.sing ⟨j, hj⟩ := hD.fwd_tgt _
  obtain rfl : RA = pA.dom := Option.some.inj (hRA.symm.trans (by rw [← s1]; exact hXA))
  obtain rfl : RB = pB.dom := Option.some.inj (hRB.symm.trans (by rw [← s2]; exact hXB))
  obtain rfl : SS = pA.cod := Option.some.inj (hSS.symm.trans (by rw [← s3]; exact hYA))
  refine ⟨hj, e, eA, eB, pA, pB, he, hA, hB, ?_, hN.symm⟩
  have e1 : (D.fwd ⟨j, hj⟩).cod = (D.bwd ⟨j, hj⟩).cod :=
    (hD.fwd_tgt ⟨j, hj⟩).trans (hD.bwd_tgt ⟨j, hj⟩).symm
  rw [e1, hYB] at hYA
  exact Option.some.inj hYA

/-- **The neighbourhood embedding of `[sₜ, sᵤ]` in a 2-diagram**: the cospan window `[t, t+1]`
whose singular slice is cut to `[u, u+1]`, with the pullbacks of that window along the legs. -/
theorem nbhd2_sing {S : Zigzag (LL P.sig 1)} {t u : Nat} {E : Emb}
    (h : (NbOps.iter (labLevel P.sig) 2).nbhd S [.singular t, .singular u] = some E) :
    ∃ (ht : t < S.len) (_ : u < (S.sing ⟨t, ht⟩).len) (eA eB : Emb) (gA gB : ZMap (labLevel P.sig)),
      pullbackZ (NbOps.base (labLevel P.sig)) (S.fwd ⟨t, ht⟩) (.win u (u + 1) [.pt, .pt, .pt]) =
        some (eA, gA) ∧
      pullbackZ (NbOps.base (labLevel P.sig)) (S.bwd ⟨t, ht⟩) (.win u (u + 1) [.pt, .pt, .pt]) =
        some (eB, gB) ∧
      E = .win t (t + 1) [eA, .win u (u + 1) [.pt, .pt, .pt], eB] := by
  change nbhdZ (NbOps.iter (labLevel P.sig) 1) S [.singular t, .singular u] = some E at h
  by_cases ht : t < S.len
  swap
  · simp [nbhdZ, ht] at h
  simp only [nbhdZ, ht, dite_true, Option.bind_eq_bind] at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  change nbhdZ (NbOps.base (labLevel P.sig)) (S.sing ⟨t, ht⟩) [.singular u] = some e at he
  by_cases hu : u < (S.sing ⟨t, ht⟩).len
  swap
  · simp [nbhdZ, hu] at he
  have he' : e = .win u (u + 1) [.pt, .pt, .pt] := by
    simp [nbhdZ, hu, NbOps.base] at he; exact he.symm
  subst he'
  obtain ⟨⟨eA, gA⟩, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨eB, gB⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ht, hu, eA, eB, gA, gB, hA, hB, (Option.some.inj h).symm⟩

end Diagram.Typing
