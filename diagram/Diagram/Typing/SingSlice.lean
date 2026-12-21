module

public import Diagram.Typing.KeepDim3

/-!
# Diagram.Typing.SingSlice — singular slices of typed diagrams

A decoded leg has identity regular components, so every regular slice of its target is a
regular slice of its source (`cod_reg_of_glob`). The regular slices of a singular slice of a
decoded diagram are therefore regular slices of regular slices, and in a locally typed diagram
they are typed (`localTypedD_sing_reg`). A point `[sⱼ, rᵢ, …]` of a typed `(n+2)`-diagram is
labelled in dimension at most `n` (`lab_sing_reg_dim`).

**Coverage.** `cone_atomic3` assumes that its cone is covered by one column `u` (`Cov3 u`):
outside `u`, the target legs, the singular witnesses and the source legs are `keep`. The atomic
case is a cone whose target legs are `keep` outside `u`; the rest of the coverage is the
statement that the columns outside `u` are passive, `PassiveCov`. With it, `cone_atomic3T` needs
only the target legs. `PassiveCovTyped` proves it from typing (`passiveCov_of_typed`), without
normal forms: see that file. The rest of this paragraph records the first, more pessimistic
analysis. Outside `u` the target height of the singular slice `S` is a
height of a regular 1-slice of `S` (the target legs keep it), so its points are wires
(`lab_sing_reg_dim`, dimension at most 1). A witness cone at such a column has source points of
dimension at least 1 (no weak units) and its singular witnesses cannot raise dimension, so it is
a contraction of parallel wires, or the insertion of a wire. Labels alone do not exclude these:
they are checked cones at level 0. They are excluded by typing at the point `[sⱼ, sₜ, sᵥ]`,
whose label is a wire, so its neighbourhood normalises to an identity; showing that a
neighbourhood containing a wire contraction does not, when its restricted slices may have weak
units, needs the normal form of non-unit-free neighbourhoods. Given the witnesses, the source
legs follow from `cone_atomic` in dimension 2 (a cone of a typed 2-slice raises a 2-cell, which
a kept witness would carry to a wire). See K2-typing.md §4.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **A valid map with identity regular components**: every regular slice of its target is the
regular slice of its source at the dual height. -/
theorem cod_reg_of_glob {L : Level} (hL : Lawful L) {f : ZMap L} (hf : f.OK)
    (hC : ∀ i, f.regC i = L.id (f.dom.reg (f.reg i))) (i : Fin (f.cod.len + 1)) :
    f.cod.reg i = f.dom.reg (f.reg i) := by
  have h := hf.regC_tgt i
  rw [hC i, hL.tgt_id] at h
  exact h.symm

/-- Decoded rewrites have identity regular components. -/
theorem regC_of_decR {n : Nat} {r : Diag (n + 1)} {cones : Rew (n + 1)} {f : ZMap (LL sig n)}
    (hf : decR sig (n + 1) r cones = some f) (i : Fin (f.cod.len + 1)) :
    f.regC i = (LL sig n).id (f.dom.reg (f.reg i)) := by
  let _ := instInhabitedDiag n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hC⟩ := decZM_some (o := ops sig n) (L := LL sig n)
    (dO := (dec sig n).1) (dM := (dec sig n).2)
    (d := (show DiagN (Diag n) (Rew n) from r)) (cones := cones) hf
  exact hC i

/-- The legs of a decoded diagram have identity regular components. -/
theorem legs_glob {n : Nat} {d : Diag (n + 2)} {D : Zigzag (LL sig (n + 1))}
    (hD : decD sig (n + 2) d = some D) (j : Fin D.len) :
    (∀ i, (D.fwd j).regC i = (LL sig n).id ((D.fwd j).dom.reg ((D.fwd j).reg i))) ∧
      ∀ i, (D.bwd j).regC i = (LL sig n).id ((D.bwd j).dom.reg ((D.bwd j).reg i)) := by
  let _ := instInhabitedDiag (n + 1)
  obtain ⟨sl, hsl, hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops sig (n + 1))
    (L := LL sig (n + 1)) (dO := (dec sig (n + 1)).1) (dM := (dec sig (n + 1)).2)
    (d := (show DiagN (Diag (n + 1)) (Rew (n + 1)) from d)) hD
  exact ⟨regC_of_decR (hfwd j), regC_of_decR (hbwd j)⟩

variable {P : CheckedPres}

/-- **Regular slices of the target of a typed globular map are typed**: they are regular slices
of the source. -/
theorem localTypedD_cod_reg (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {f : ZMap (LL P.sig n)} (hf : f.OK) (hC : ∀ i, f.regC i = (LL P.sig n).id (f.dom.reg (f.reg i)))
    (hT : LocalTypedD P (n + 1) f.dom) (i : Fin (f.cod.len + 1)) :
    LocalTypedD P n (f.cod.reg i) := by
  rw [cod_reg_of_glob ((lawful_labLevel hL).iter n) hf hC i]
  exact localTypedD_reg hN hT _

/-- **Regular slices of singular slices of a typed decoded diagram are typed.** -/
theorem localTypedD_sing_reg (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {d : Diag (n + 2)} {D : Zigzag (LL P.sig (n + 1))} (hD : decD P.sig (n + 2) d = some D)
    (hDok : D.OK) (hT : LocalTypedD P (n + 2) D) (j : Fin D.len) :
    ∀ i, LocalTypedD P n ((D.sing j).reg i) := by
  have e : (D.fwd j).cod = D.sing j := hDok.fwd_tgt j
  rw [← e]
  intro i
  refine localTypedD_cod_reg hL hN (hDok.fwd_ok j) (legs_glob hD j).1 ?_ i
  have e' : (D.fwd j).dom = D.reg j.castSucc := hDok.fwd_src j
  rw [e']
  exact localTypedD_reg hN hT _

/-- **Points `[sⱼ, rᵢ, …]` of a typed decoded `(n+2)`-diagram are labelled in dimension at most
`n`.** -/
theorem lab_sing_reg_dim (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {d : Diag (n + 2)} {D : Zigzag (LL P.sig (n + 1))} (hD : decD P.sig (n + 2) d = some D)
    (hDok : D.OK) (hT : LocalTypedD P (n + 2) D) {j i : Nat}
    {q : List Height} {c : Cell0}
    (hl : labD P.sig (n + 2) D (.singular j :: .regular i :: q) = some c) : c.gen.dim ≤ n := by
  have hle := le_of_labD (P := P) (n + 2) D _ hl
  obtain ⟨hj, hle'⟩ := (le_sing_iff (P := P) D j _).mp hle
  obtain ⟨hi, -⟩ := (le_reg_iff (P := P) _ i q).mp hle'
  rw [labD_sing' (P := P) D ⟨j, hj⟩, labD_reg' (P := P) _ ⟨i, hi⟩] at hl
  exact lab_dim_le (localTypedD_sing_reg hL hN hD hDok hT ⟨j, hj⟩ ⟨i, hi⟩) hl

/-- **Points `[sⱼ, rᵢ, …]` of a checked, locally typed `(n+2)`-code** are labelled in
dimension at most `n`. -/
theorem lab_sing_reg_dim' (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {d : Diag (n + 2)} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P (n + 2) d)
    {D : (LL P.sig (n + 2)).Obj} (hD : decD P.sig (n + 2) d = some D) {j i : Nat}
    {q : List Height} {c : Cell0}
    (hl : labD P.sig (n + 2) D (.singular j :: .regular i :: q) = some c) : c.gen.dim ≤ n := by
  obtain ⟨D', hD', hDok⟩ := decD_sound hL (n + 2) hd
  rw [hD] at hD'
  obtain rfl := Option.some.inj hD'
  exact lab_sing_reg_dim hL hN hD hDok ((localTyped_iff_D P _ hD).mp ht) hl

/-! ## Coverage -/

/-- **Passive columns.** In every leg of every cospan of the 3-code `d`, a
cone whose target legs are `keep` outside the column `u` is covered by `u`: its singular
witnesses are `keep` outside `u`, and the legs of its source cospans outside the source window
of `u`. This is the part of "singular slices of typed diagrams are typed" that coverage needs.
It holds for typed unit-free codes (`passiveCov_of_typed`, `PassiveCovTyped`). -/
def PassiveCov (P : CheckedPres) (d : Diag 3) : Prop :=
  ∀ sl, d.slices P.sig = .ok sl → ∀ (j : Nat) (c : Cospan (Rew 2)),
    (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c → ∀ (b : Bool)
    (fs : List (Seg (Rew 1))),
    segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs →
    ∀ (t : Nat) (body : ConeBody (Rew 1)), fs[t]? = some (.cone body) → ∀ u : Nat,
      KeepOutR u 1 (show List (Cone Rew0) from body.target.fwd) →
      KeepOutR u 1 (show List (Cone Rew0) from body.target.bwd) → Cov3 u body

/-- **Atomic cones of typed 3-diagrams, coverage from passive columns.** `cone_atomic3`, with the
coverage of both cones replaced by `PassiveCov` and the atomic hypothesis: the target legs of
the forward cone are `keep` outside the column `u`. -/
theorem cone_atomic3T (hL : LabelLawful P.sig) (hC : ConesNormal P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d) (hPC : PassiveCov P d)
    {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c)
    {fsA fsB : List (Seg (Rew 1))}
    (hfA : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from c.fwd) = some fsA)
    (hfB : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (2 * (j + 1)) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from c.bwd) = some fsB)
    {t : Nat} {b b' : ConeBody (Rew 1)} (htA : fsA[t]? = some (.cone b))
    (htB : fsB[t]? = some (.cone b')) {u : Nat}
    (hkf : KeepOutR u 1 (show List (Cone Rew0) from b.target.fwd))
    (hkb : KeepOutR u 1 (show List (Cone Rew0) from b.target.bwd))
    (hu : ∀ sl1, slicesAux (ops P.sig 1)
      (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) (instInhabitedDiag 2).default).source
      (show DiagN (Diag 1) (Rew 1) from sl.getD (2 * j + 1) (instInhabitedDiag 2).default).cospans
        = .ok sl1 →
      u < (show DiagN Cell0 Rew0 from sl1.getD (2 * t + 1) (instInhabitedDiag 1).default).cospans.length) :
    ∃ (D : (LL P.sig 3).Obj) (g : Cell0) (a : Diag 3) (fa ba : Rew 2),
      decD P.sig 3 d = some D ∧
      labD P.sig 3 D [.singular j, .singular t, .singular u] = some g ∧ g.ori = .pos ∧
      coneOf P g.gen = some ⟨3, a⟩ ∧
      (show DiagN (Diag 2) (Rew 2) from a).cospans = [⟨fa, ba⟩] ∧
      Rew.shift 2 [segStart fsA t, u] fa = Rew.mk [⟨segStart fsA t, b⟩] ∧
      Rew.shift 2 [segStart fsB t, u] ba = Rew.mk [⟨segStart fsB t, b'⟩] := by
  let _ := instInhabitedDiag 2
  -- the two cones have the same target
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have e : sl' = sl := Except.ok.inj (hsl'.symm.trans hsl)
  subst e
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hfA' : (ops P.sig 2).checkR c.fwd (sl'.getD (2 * j) default) =
      .ok (sl'.getD (2 * j + 1) default) := by
    have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
  have hfB' : (ops P.sig 2).checkR c.bwd (sl'.getD (2 * (j + 1)) default) =
      .ok (sl'.getD (2 * j + 1) default) := by
    have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
  obtain ⟨slA, fsA', hslA, hfsA, hsA, -⟩ := checkR_segsOK hfA'
  obtain ⟨slB, fsB', hslB, hfsB, hsB, -⟩ := checkR_segsOK hfB'
  rw [hfA] at hfsA
  obtain rfl := Option.some.inj hfsA
  rw [hfB] at hfsB
  obtain rfl := Option.some.inj hfsB
  have et : b'.target = b.target := cone_cone_target hsB hsA htB htA
  have hcA := hPC sl' hsl j c hc false fsA hfA t b htA u hkf hkb
  have hcB := hPC sl' hsl j c hc true fsB hfB t b' htB u (et ▸ hkf) (et ▸ hkb)
  exact cone_atomic3 hL hC hd ht hU hsl hc hfA hfB htA htB hcA hcB hu

end Diagram.Typing
