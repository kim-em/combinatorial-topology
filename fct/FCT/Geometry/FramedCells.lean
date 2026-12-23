module

public import FCT.Geometry.FramedContraction
public import FCT.Geometry.TrussGradient
public import FCT.Geometry.BlockCells

/-!
# Framed regular cell complexes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.3.  A framed regular cell complex
(DD Def 1.251, Def 1.224 for cells) is a combinatorial regular cell complex, given by its cellular poset `X`, together
with an `n`-framing of its underlying simplicial complex, the unordered nerve of `X`, whose
restriction to each closed cell `X^{≥ x}` is combinatorially flat (`FCT.Geometry.FramedContraction`; DD asks
for a flat framing there).  Following the PL route of DD §3.2, the
poset is taken **PL cellular** (Def 1.219): the strict upper closure of every element realizes to
a standard PL sphere.  The framing carries its own ordering of the simplices, in general different
from the nerve order (Notn 1.225).

* `IsPLCellular`, `OrdComplex.induce`, `Framing.induce` (Def 1.138).
* `FrCellComplex n`: `n`-framed regular cell complexes; `FrCellComplex.IsCell` (framed regular
  cells, Def 1.224) and `FrCellComplex.IsCombFlat` (compare DD's flat complexes, Term 1.252).
* The truss side of the gradient construction: the top poset of a fibrewise closed truss over a
  point is PL cellular (**`STower.isPLCellular`**, from DD Lemma 3.27), and the faces of its
  ordered nerve are exactly its nonempty chains (**`STower.isFace_cplx_iff`**), so its gradient
  framing is a framing of the underlying simplicial complex of the cellular poset.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

/-- A finite poset is **PL cellular** (DD Def 1.219) when the realization of the strict upper
closure of every element is a standard PL sphere. -/
def IsPLCellular (X : Type u) [PartialOrder X] : Prop :=
  ∀ x : X, ∃ r : ℕ, StandardSpherePair (spanned (Ioi x)) ∅ r 0

namespace OrdComplex

variable {V : Type u} (K : OrdComplex V)

/-- The **full subcomplex** on a set of vertices. -/
def induce (S : Set V) : OrdComplex S where
  IsSimplex x := K.IsSimplex (Subtype.val ∘ x)
  injective h := fun _ _ e => (K.injective h) (congrArg Subtype.val e)
  face h f := K.face h f
  vertex v := K.vertex v.1
  ordered {m x y} hx hy e := by
    have : Subtype.val ∘ x = Subtype.val ∘ y :=
      K.ordered hx hy (by rw [range_comp, range_comp, e])
    exact funext fun a => Subtype.ext (congrFun this a)

end OrdComplex

/-- The **restriction of a framing** to the full subcomplex on a set of vertices (DD Def 1.138). -/
def Framing.induce {V : Type u} {K : OrdComplex V} {n : ℕ} (F : Framing K n) (S : Set V) :
    Framing (K.induce S) n where
  fr x hx := F.fr (Subtype.val ∘ x) hx
  restrict x hx f := F.restrict (Subtype.val ∘ x) hx f

/-- An **`n`-framed regular cell complex** (DD Def 1.251, with combinatorially flat in place of flat): a finite PL cellular poset with an
`n`-framing of its underlying simplicial complex (an ordering of its nonempty chains with
compatible frames), combinatorially flat on every closed cell. -/
structure FrCellComplex (n : ℕ) : Type (u + 1) where
  /-- The cellular poset. -/
  X : Type u
  [order : PartialOrder X]
  [finite : Finite X]
  plCellular : IsPLCellular X
  /-- The underlying simplicial complex, ordered by the framing. -/
  K : OrdComplex X
  isFace_iff : ∀ σ : Set X, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ
  /-- The framing. -/
  F : Framing K n
  cell : ∀ x : X, IsCombFlat (F.induce (Ici x))

attribute [instance] FrCellComplex.order FrCellComplex.finite

namespace FrCellComplex

variable {n : ℕ} (C : FrCellComplex.{u} n)

/-- A **framed regular cell** (DD Def 1.224): a framed complex with a top cell. -/
def IsCell : Prop := ∃ x : C.X, ∀ y, x ≤ y

/-- A **combinatorially flat** framed regular cell complex (compare DD's flat complexes, Term 1.252). -/
def IsCombFlat : Prop := FCT.Geometry.IsCombFlat C.F

end FrCellComplex

end FCT.Geometry

namespace FCT.Truss.STower

open FCT.Geometry Set

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B]

/-- **The top poset of a closed truss is PL cellular** (DD Lemma 3.27). -/
theorem isPLCellular {n : ℕ} {F : PartOrd.{u}} (T : FCT.Truss.STower B n F) (hT : T.IsFibClosed) :
    IsPLCellular F :=
  fun x => ⟨_, standardSpherePair_boundary T hT x⟩

/-- **The faces of the ordered nerve of a truss are its nonempty chains.** -/
theorem isFace_cplx_iff {n : ℕ} {F : PartOrd.{u}} (T : FCT.Truss.STower B n F) (σ : Set F) :
    T.cplx.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ := by
  have := T.finite_top
  rw [cplx, OrdComplex.isFace_ofOrient_iff (hsub := fun h h' => h.mono h')]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, toFinite σ, h.2⟩⟩

end FCT.Truss.STower
