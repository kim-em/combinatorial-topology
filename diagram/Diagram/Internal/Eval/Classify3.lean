module

public import Diagram.Internal.Eval.ResolveTyped3
public import Diagram.Typing.SingSlice

/-!
# Diagram.Internal.Eval.Classify3 — cones of typed 3-diagrams are classified (K2, `cone3_classify`)

`ConeClassified P d` (K1-eval, `ResolveTyped3`) says that every cone of every cospan of `d` is a
disjoint merge cone. Either the opposite leg has a cone with the same target at the same target
height, or it has no cone there and the merge cone has no 3-cells.

`cone3_classify` proves the positional half from typing, and takes the merge decomposition as
the named hypothesis `MergeCover`.

* **Partner** (`partner3`): two cones at one target height have the same target. A height kept
  by one leg leaves a passive column, where every point `[sⱼ, sₜ, …]` has dimension at most 2
  (`keep_dim3`).
* **No 3-cells opposite a keep**: `MergeCover` places each 3-cell item of a merge cone at a
  point `[sⱼ, sₜ, sᵥ]` of the cone's target height that is labelled in dimension 3. In a passive
  column there is no such point, so `m.gens = []`.

`MergeCover` is the remaining content of the classification: every cone of a typed 3-diagram is
the code of a disjoint merge cone, whose 3-cells sit at 3-dimensional points of its target
height. The atomic case (one 3-cell, no passive events) is `cone_atomic3T`, under `PassiveCov`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

/-- K1-eval's target height is the index less the excess of the earlier cones. -/
theorem tgtHt_eq {r : List (Cone (Rew 1))} {q : Nat} {k : Cone (Rew 1)} (hk : r[q]? = some k) :
    tgtHt r q = (k.index : Int) - coneExcess (r.take q) := by
  simp [tgtHt, hk, coneExcess]

/-- **The merge decomposition of the cones of a 3-code** (named hypothesis). Every cone `k` of a
leg of a cospan `j` of `d`, at target height `t`, is the code of a disjoint merge cone of that
leg. If the merge cone has a 3-cell, a point `[sⱼ, sₜ, sᵥ]` is labelled in dimension 3. -/
def MergeCover (P : CheckedPres) (d : Diag 3) : Prop :=
  ∀ (j : Nat) (c : Cospan (Rew 2)) (b : Bool) (q : Nat) (k : Cone (Rew 1)),
    (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c →
    (legCones (if b then c.bwd else c.fwd))[q]? = some k →
    ∃ m : MergeG, m.back = b ∧ m.cone P = some k ∧ m.Disjoint P ∧
      (m.gens ≠ [] → ∀ t : Nat, tgtHt (if b then c.bwd else c.fwd) q = t →
        ∃ D v g, decD P.sig 3 d = some D ∧
          labD P.sig 3 D [.singular j, .singular t, .singular v] = some g ∧ 3 ≤ g.gen.dim)

variable {P : CheckedPres}

/-- **Cones of typed 3-diagrams are classified.** In a checked, locally typed 3-diagram over a
presentation with lawful labels and non-degenerate cones, with a merge decomposition of its
cones, every cone is a disjoint merge cone. Its partner is at the same target height, with the
same target. If there is no partner, the merge cone is a pure contraction. `hC`, `hB3` and `hU`
are the agreed interface hypotheses: they are what proving `MergeCover` needs (`cone_atomic3T`)
and they are not used here. -/
theorem cone3_classify (hL : LabelLawful P.sig) (hN : ConesNondeg P) (_hC : ConesNormal P)
    (_hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (_hU : UF3 P d)
    (hM : MergeCover P d) : ConeClassified P d := by
  intro j c b q k hc hk
  obtain ⟨m, hb, hm, hdis, hg⟩ := hM j c b q k hc hk
  refine ⟨m, hb, hm, hdis, ?_⟩
  obtain ⟨t, et, hp⟩ := partner3 hL hN hd ht hc b hk
  have eq : tgtHt (if b then c.bwd else c.fwd) q = t := (tgtHt_eq hk).trans et
  rcases hp with ⟨q', k', hk', htg, et'⟩ | ⟨hne, hdim⟩
  · left
    exact ⟨q', k', hk', htg, ((tgtHt_eq hk').trans et').trans eq.symm⟩
  · right
    refine ⟨?_, fun q' k' hk' e => hne q' k' hk' ?_⟩
    · by_contra hgn
      obtain ⟨D, v, g, hD, hl, h3⟩ := hg hgn t eq
      have := hdim D hD [.singular v] g hl
      omega
    · exact (tgtHt_eq hk').symm.trans (e.trans eq)

end Diagram.Typing
