module

public import Diagram.Typing.PointKind

/-!
# Diagram.Typing.ColAtomic — per-column atomicity of typed 3-diagrams (statement)

`ColAtomic P d` is the per-column form of typing at the points `[sⱼ, sₜ, sᵥ]` of a 3-diagram.
The restricted neighbourhood `N` of such a point is a degeneracy image of a unit-free diagram
`N'` (`N` with its weak units stripped). `N'` is either the decoded atomic cone of the point's
label or an identity.

It is the named hypothesis that `MergeCover` is built on. `PassiveCov` does not need it. The
reason it is needed: a merge cone's target legs keep every wire column and are atomic at every
2-cell column. A cone whose witness contracts parallel wires (`x x → x`, every component an
identity) is checked at level 0 and passes `UF3`. Only the neighbourhood of the point sees that
it is not typed, and that neighbourhood has weak units in its restricted slices. By `nf_deg` and
`nf_of_uf`, `nf N = N'`, so typing of the point is equivalent to the dichotomy below
(`point_dichotomy`). What is to be proved is the stripping: a degeneracy `N' → N` with `N'`
unit-free.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

/-- **Per-column atomicity** (named hypothesis). At every point `[sⱼ, sₜ, sᵥ]` of the decoded
3-diagram, the restricted neighbourhood `N` is the target of a degeneracy `δ` out of a unit-free
diagram. That diagram is the decoded atomic cone of the point's label, or an identity. -/
def ColAtomic (P : CheckedPres) (d : Diag 3) : Prop :=
  ∀ D, decD P.sig 3 d = some D → ∀ j t v : Nat,
    (PtOps.iter (labLevel P.sig) 3).le D [.singular j, .singular t, .singular v]
      [.singular j, .singular t, .singular v] →
    ∃ (N : (LL P.sig 3).Obj) (δ : (LL P.sig 3).Mor),
      nbRes P 3 D [.singular j, .singular t, .singular v] = some N ∧
      ((labOps P.sig).iter 3).Deg δ ∧ (LL P.sig 3).tgt δ = N ∧
      UF (labLevel P.sig) 3 ((LL P.sig 3).src δ) ∧
      ((∃ c a, labD P.sig 3 D [.singular j, .singular t, .singular v] = some c ∧
          coneOf P c.gen = some ⟨3, a⟩ ∧ decD P.sig 3 a = some ((LL P.sig 3).src δ)) ∨
        ∃ A : (LL P.sig 2).Obj, (LL P.sig 3).src δ = (Zigzag.identity A : (LL P.sig 3).Obj))

end Diagram.Typing
