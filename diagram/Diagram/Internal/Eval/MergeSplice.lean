module

public import Diagram.Internal.Eval.ColItem
public import Diagram.Internal.Eval.HeightSplice
public import Diagram.Typing.CompWin
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ConeAtomic3
public import Diagram.Internal.Eval.MergeSplice5

/-!
# Diagram.Internal.Eval.MergeSplice — a cone whose active columns are items is a merge cone (K2)

A cone of a leg of a checked 3-code without weak units in its slices, covered by its active
columns (`CovSet`), with an item at each active column (`ColItem`), is a disjoint merge cone
whose code is the cone (`merge_of_items`). The leg's source slice is checked and unit-free, so
`cone_segs` reads the cone's segment lists and `merge_of_segs` assembles the merge cone.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **A cone covered by its active columns, each an item, is a disjoint merge cone.** -/
theorem merge_of_items (hL : LabelLawful P.sig) {d : Diag 3} (hd : d.check P.sig = .ok ())
    (hU : UF3 P d) {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {j : Nat}
    {c : Cospan (Rew 2)} (hc : (show DiagN (Diag 2) (Rew 2) from d).cospans[j]? = some c)
    (b : Bool) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans.length
      (show List (Cone (Rew 1)) from if b then c.bwd else c.fwd) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body))
    {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from
      sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).source
      (show DiagN (Diag 1) (Rew 1) from
        sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default).cospans = .ok sA)
    (hcov : CovSet (actCols (R := Rew0) body.target) body)
    (hit : ∀ v, actCols (R := Rew0) body.target v →
      ∃ it, ColItem P d j t b sA (segStart fs t) body v it) :
    ∃ m : MergeG, m.back = b ∧ m.cone P = some ⟨segStart fs t, body⟩ ∧ m.Disjoint P ∧
      (m.gens ≠ [] → ∃ D v g, decD P.sig 3 d = some D ∧
        labD P.sig 3 D [.singular j, .singular t, .singular v] = some g ∧ 3 ≤ g.gen.dim) := by
  let _ := instInhabitedDiag 2
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  clear hL
  have hsl0 := hsl
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  change slicesAux (ops P.sig 2) _ _ = _ at hsl
  obtain rfl := Except.ok.inj (hsl.symm.trans hsl')
  have hlen := (slicesAux_spec hsl).1
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hA : (ops P.sig 2).checkD
      (sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default) = .ok () := by
    cases b
    · exact hok.reg_ok j (Nat.le_of_lt hjl)
    · exact hok.reg_ok (j + 1) hjl
  have hleg : (ops P.sig 2).checkR (if b then c.bwd else c.fwd)
      (sl.getD (if b then 2 * (j + 1) else 2 * j) (instInhabitedDiag 2).default) =
        .ok (sl.getD (2 * j + 1) (instInhabitedDiag 2).default) := by
    cases b
    · have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
    · have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
  obtain ⟨X, hX1, hX2⟩ : ∃ X, sl.length = 2 * X + 1 ∧ j < X := ⟨_, hlen, hjl⟩
  have hUFA := (hU sl hsl0 _ (getD_mem (l := sl) (i := if b then 2 * (j + 1) else 2 * j)
    (by cases b <;> simp <;> omega))).1
  obtain ⟨hmemA, hl2, hl1, NC, fsT, fsTB, fsR, fsW, fsF, fsB, hS⟩ :=
    cone_segs hA hleg hfs htb hsA hcov
  exact merge_of_segs hS hl2 hl1 (fun k hk => hUFA _ (hmemA k hk)) hit

end Diagram.Typing
