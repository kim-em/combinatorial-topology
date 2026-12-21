module

public import Diagram.Internal.Eval.MergeVal

/-!
# Diagram.Internal.Eval.ResolveTyped3 — toward the resolution theorem in dimension 3 (PLAN §7.1 K1)

`ConeClassified P d`: every cone of every cospan of the 3-code `d` is a disjoint merge cone of
its leg. At its target height (`tgtHt`) the other leg has a cone with the same target, or no
cone, and then the cone is a pure contraction (a contraction opposite a keep). This
is the conclusion of K2's `cone3_classify` for checked, locally typed 3-diagrams with no weak
units in their slices (`UF3`). It is taken here as a hypothesis until that lemma lands.

* `ConeClassified.merge`: the merge cone of a cone.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-- The cones of a leg. -/
abbrev legCones (r : Rew 2) : List (Cone (Rew 1)) := r

/-- The height of the target of the `q`-th cone of a leg in the singular slice: its index, less
`n - 1` for each earlier cone with `n` source heights. -/
def tgtHt (r : List (Cone (Rew 1))) (q : Nat) : Int :=
  ((r[q]?.map (·.index)).getD 0 : Int) -
    ((r.take q).map fun k => (k.body.source.length : Int) - 1).sum

/-- **Every cone of the 3-code `d` is a disjoint merge cone.** The opposite leg either has a cone
with the same target at the same singular height, or none at that height, and then the cone is
a pure contraction (no 3-cells). This is the conclusion of K2's `cone3_classify`. -/
def ConeClassified (P : CheckedPres) (d : Diag 3) : Prop :=
  ∀ (j : Nat) (c : Cospan (Rew 2)) (b : Bool) (q : Nat) (k : Cone (Rew 1)),
    (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c →
    (legCones (if b then c.bwd else c.fwd))[q]? = some k →
    ∃ m : MergeG, m.back = b ∧ m.cone P = some k ∧ m.Disjoint P ∧
      ((∃ q' k', (legCones (if b then c.fwd else c.bwd))[q']? = some k' ∧
          k'.body.target = k.body.target ∧
          tgtHt (if b then c.fwd else c.bwd) q' = tgtHt (if b then c.bwd else c.fwd) q) ∨
        (m.gens = [] ∧ ∀ q' k', (legCones (if b then c.fwd else c.bwd))[q']? = some k' →
          tgtHt (if b then c.fwd else c.bwd) q' ≠ tgtHt (if b then c.bwd else c.fwd) q))

namespace ConeClassified

variable {P : CheckedPres} {d : Diag 3} (h : ConeClassified P d) {j : Nat} {c : Cospan (Rew 2)}
  {b : Bool} {q : Nat} {k : Cone (Rew 1)}
include h

/-- A cone of a classified 3-code is a disjoint merge cone of its leg. -/
theorem merge (hc : (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c)
    (hk : (legCones (if b then c.bwd else c.fwd))[q]? = some k) :
    ∃ m : MergeG, m.back = b ∧ m.cone P = some k ∧ m.Disjoint P := by
  obtain ⟨m, h1, h2, h3, -⟩ := h j c b q k hc hk
  exact ⟨m, h1, h2, h3⟩

end ConeClassified

end Diagram.Internal.Eval
