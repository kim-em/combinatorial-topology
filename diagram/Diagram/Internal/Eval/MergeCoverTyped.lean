module

public import Diagram.Internal.Eval.ColItemTyped
public import Diagram.Internal.Eval.MergeSplice
public import Diagram.Typing.KeepDim3
public import Diagram.Typing.ConeApex

/-!
# Diagram.Internal.Eval.MergeCoverTyped — cones of typed 3-diagrams are merge cones (K2)

`mergeCover_of_typed` discharges the named hypothesis `MergeCover` of `cone3_classify`. Every cone
of a checked, locally typed 3-code without weak units in its slices (`UF3`) is covered by its
active columns (`covSet_typed`). Each active column is an item of a merge cone
(`colItem_of_typed`), and the items splice to the cone (`merge_of_items`).

The hypotheses are lawful labels, normal and unit-free atomic cones (`ConesNormal`, `ConesUF`),
and declared boundaries for 3-generators with atomic cones (`hB3`). `ConesUF` and `hB3` are
decidable presentation properties (`conesUF?`).

* `cone3_classify_typed`: K1-eval's `ConeClassified` under these hypotheses alone.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **Every cone of a typed 3-code is a disjoint merge cone** (`MergeCover`). -/
theorem mergeCover_of_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) (hCU : ConesUF P)
    (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome)
    (hS : Bd3Single P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d) : MergeCover P d := by
  let _ := instInhabitedDiag 2
  intro j c b q k hc hk
  obtain ⟨sl, hsl, hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have hsl' : d.slices P.sig = .ok sl := hsl
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hleg : (ops P.sig 2).checkR (if b then c.bwd else c.fwd)
      (sl.getD (if b then 2 * (j + 1) else 2 * j) default) =
      .ok (sl.getD (2 * j + 1) default) := by
    cases b
    · have := hok.fwd_ok j hjl; rw [hcj] at this; exact this
    · have := hok.bwd_ok j hjl; rw [hcj] at this; exact this
  obtain ⟨sA, fs, hsA, hfs, -, -⟩ := checkR_segsOK hleg
  have hk' : (conesOf 0 fs)[q]? = some k := by rw [conesOf_segsOf hfs]; exact hk
  obtain ⟨t, htl, hft, hidx, hnc⟩ := (conesOf_getElem? 0 fs q k).mp hk'
  have htb : fs[t]? = some (.cone k.body) := by rw [List.getElem?_eq_getElem htl, hft]
  have hcov := covSet_typed hL hC hd ht hU hsl' hc b hfs htb
  obtain ⟨m, hb, hm, hdis, hg⟩ := merge_of_items hL hd hU hsl' hc b hfs htb hsA hcov
    (fun v hv => colItem_of_typed hL hC hCU hB3 hS hd ht hU hsl' hc b hfs htb hsA hv)
  have hkt : tgtHt (legCones (if b then c.bwd else c.fwd)) q = t := by
    refine (tgtHt_eq hk).trans ?_
    have := segStart_excess 0 fs t (Nat.le_of_lt htl)
    rw [hnc, conesOf_segsOf hfs] at this
    rw [hidx, Nat.zero_add]
    exact (sub_eq_iff_eq_add.mpr this)
  refine ⟨m, hb, ?_, hdis, fun hne t' et => ?_⟩
  · rw [hm, ← Nat.zero_add (segStart fs t), ← hidx]
  · obtain rfl : t' = t := by have := et.symm.trans hkt; omega
    exact hg hne

/-- **Cones of typed 3-diagrams are classified**, with `MergeCover` discharged: K1-eval's
`ConeClassified` for checked, locally typed 3-codes without weak units in their slices, over a
presentation with lawful labels, normal and unit-free atomic cones, and declared boundaries for
its 3-generators. -/
theorem cone3_classify_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) (hCU : ConesUF P)
    (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome)
    (hS : Bd3Single P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d) :
    ConeClassified P d :=
  cone3_classify hL (conesNondeg_of_lawful hL) hC hB3 hd ht hU
    (mergeCover_of_typed hL hC hCU hB3 hS hd ht hU)

end Diagram.Typing
