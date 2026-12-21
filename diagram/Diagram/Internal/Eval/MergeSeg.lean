module

public import Diagram.Internal.Eval.MergeVal

/-!
# Diagram.Internal.Eval.MergeSeg — cospans with several merge cones per leg (PLAN §7.1 K1)

A cospan of a typed 3-diagram has a list of merge cones in each leg (`Eval.CtrG`), in the order
of their indices. Each cone merges consecutive heights of its regular slice into one height of
the singular slice. Cones of the two legs whose targets are at the same singular height form a
*segment*. A height of the singular slice that is the target of a cone in one leg only is kept by
the other leg: the cone is then a pure contraction (no 3-cells), and its partner is its *keep*,
the one-height cone of the merged height (`MergeG.keep`).

* `MergeG.keep`: the keep partner of a merge cone. It has one source height, carrying the
  items of the cone as passive events at their offsets.
* `pairCones F B dF dB`: the segments of a cospan whose legs are `F` and `B`, bottom to top. The
  singular height of a cone is its index less `n - 1` for each earlier cone of its leg with `n`
  source heights (as `tgtHt` in `Eval.ResolveTyped3`); `dF` and `dB` accumulate these. The
  position of a forward keep in the regular slice below is its singular height plus `dF`.
* `MStep`: a cospan step, its two legs as lists of merge cones. `MStep.segs`: its segments, top
  to bottom. `MStep.code`: its cospan. `MStep.next`, `MStep.OK`: the heights after the step, and
  its typing. The segments are processed from the top down, so that the position of each
  forward cone is its index: the heights below it have not moved.
* `Gens3.segsVal`, `Gens3.mstepVal`: **the value of a cospan step**, the vertical composite of
  the values of its segments (`Gens3.mergeVal`), from the top down.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

/-! ## Segments -/

/-- **The keep partner** of a merge cone with no 3-cells: one source height carrying the items of
the cone as passive events at their offsets, at position `j`, in the leg `back`. -/
def MergeG.keep (j : Nat) (back : Bool) (m : MergeG) : MergeG :=
  ⟨j, 1, back, m.items.map fun it => .ev it.off it.gen 0⟩

/-- Pair the forward cone `m` with the backward cones `B`, then continue with `k`. `dF` and `dB`
are the shifts of the singular heights of the two legs (`Σ (n - 1)` over earlier cones, as
integers: a cone with no source height adds a height). -/
def pairGo (m : MergeG) (k : List MergeG → Int → Int → List (MergeG × MergeG)) :
    List MergeG → Int → Int → List (MergeG × MergeG)
  | [], dF, dB => (m, m.keep 0 true) :: k [] (dF + ((m.n : Int) - 1)) dB
  | m' :: B, dF, dB =>
    if (m.j : Int) - dF = (m'.j : Int) - dB then
      (m, m') :: k B (dF + ((m.n : Int) - 1)) (dB + ((m'.n : Int) - 1))
    else if (m.j : Int) - dF < (m'.j : Int) - dB then
      (m, m.keep 0 true) :: k (m' :: B) (dF + ((m.n : Int) - 1)) dB
    else (m'.keep ((m'.j : Int) - dB + dF).toNat false, m') ::
      pairGo m k B dF (dB + ((m'.n : Int) - 1))

/-- The backward cones with no forward partner, each with its forward keep. -/
def pairBwd : List MergeG → Int → Int → List (MergeG × MergeG)
  | [], _, _ => []
  | m' :: B, dF, dB =>
    (m'.keep ((m'.j : Int) - dB + dF).toNat false, m') :: pairBwd B dF (dB + ((m'.n : Int) - 1))

/-- **The segments of a cospan** whose legs are the cones `F` and `B`, bottom to top: cones at
the same singular height are paired, and a cone with no partner is paired with its keep. -/
def pairCones : List MergeG → List MergeG → Int → Int → List (MergeG × MergeG)
  | [], B, dF, dB => pairBwd B dF dB
  | m :: F, B, dF, dB => pairGo m (pairCones F) B dF dB

/-- A cospan step: the merge cones of its two legs, in the order of their indices. -/
structure MStep where
  /-- The cones of the forward leg. -/
  fwd : List MergeG
  /-- The cones of the backward leg. -/
  bwd : List MergeG
  deriving DecidableEq, Repr

section Segs

variable (P : CheckedPres)

/-- The heights after segments, processed in order. -/
def segsNext : List (List Event) → List (MergeG × MergeG) → List (List Event)
  | hs, [] => hs
  | hs, (m, m') :: r => segsNext (mNext P m m' hs) r

/-- Are the segments typed from the heights `hs`, processed in order? -/
def SegsOK (a b : Nat) (w : Word) : List (List Event) → List (MergeG × MergeG) → Prop
  | hs, [] => seqOK P a b w (flat hs)
  | hs, (m, m') :: r => MCospOK P a b w hs m m' ∧ SegsOK a b w (mNext P m m' hs) r

instance (a b : Nat) (w : Word) : (hs : List (List Event)) → (L : List (MergeG × MergeG)) →
    Decidable (SegsOK P a b w hs L)
  | hs, [] => inferInstanceAs (Decidable (seqOK P a b w (flat hs)))
  | hs, (m, m') :: r =>
    have := instDecidableSegsOK a b w (mNext P m m' hs) r
    inferInstanceAs (Decidable (_ ∧ _))

namespace MStep

variable (s : MStep)

/-- The segments of a step, top to bottom. -/
def segs : List (MergeG × MergeG) := (pairCones s.fwd s.bwd 0 0).reverse

/-- The heights after a step. -/
def next (hs : List (List Event)) : List (List Event) := segsNext P hs s.segs

/-- Is the step typed on the heights `hs`? Every segment is a typed merge cospan, from the top
down. -/
def OK (a b : Nat) (w : Word) (hs : List (List Event)) : Prop := SegsOK P a b w hs s.segs

instance (a b : Nat) (w : Word) (hs : List (List Event)) : Decidable (s.OK P a b w hs) :=
  inferInstanceAs (Decidable (SegsOK P a b w hs s.segs))

/-- The cospan of a step: the codes of its cones. -/
def code : Option (Cospan (Rew 2)) :=
  match s.fwd.mapM (·.cone P), s.bwd.mapM (·.cone P) with
  | some F, some B => some ⟨Rew.mk F, Rew.mk B⟩
  | _, _ => none

end MStep

end Segs

/-! ## Typing -/

section Typing

variable {P : CheckedPres} {a b : Nat} {w : Word}

theorem SegsOK.ok : {hs : List (List Event)} → {L : List (MergeG × MergeG)} →
    SegsOK P a b w hs L → seqOK P a b w (flat hs)
  | _, [], h => h
  | _, _ :: _, h => h.1.ok

theorem SegsOK.next_ok : {hs : List (List Event)} → {L : List (MergeG × MergeG)} →
    SegsOK P a b w hs L → seqOK P a b w (flat (segsNext P hs L))
  | _, [], h => h
  | hs, (m, m') :: r, h => SegsOK.next_ok (hs := mNext P m m' hs) (L := r) h.2

theorem SegsOK.next_tgt : {hs : List (List Event)} → {L : List (MergeG × MergeG)} →
    SegsOK P a b w hs L → seqApply P w (flat (segsNext P hs L)) = seqApply P w (flat hs)
  | _, [], _ => rfl
  | hs, (m, m') :: r, h => (SegsOK.next_tgt (hs := mNext P m m' hs) (L := r) h.2).trans h.1.tgt

theorem MStep.OK.ok {s : MStep} {hs : List (List Event)} (h : s.OK P a b w hs) :
    seqOK P a b w (flat hs) := SegsOK.ok h

theorem MStep.OK.next_ok {s : MStep} {hs : List (List Event)} (h : s.OK P a b w hs) :
    seqOK P a b w (flat (s.next P hs)) := SegsOK.next_ok h

theorem MStep.OK.next_tgt {s : MStep} {hs : List (List Event)} (h : s.OK P a b w hs) :
    seqApply P w (flat (s.next P hs)) = seqApply P w (flat hs) := SegsOK.next_tgt h

end Typing

/-! ## One cone in each leg -/

/-- Two cones at the same index form one segment. -/
theorem pairCones_single {m m' : MergeG} (h : m.j = m'.j) :
    pairCones [m] [m'] 0 0 = [(m, m')] := by
  simp [pairCones, pairGo, pairBwd, h]

/-- A forward cone alone is paired with its keep. -/
theorem pairCones_fwd (m : MergeG) : pairCones [m] [] 0 0 = [(m, m.keep 0 true)] := by
  simp [pairCones, pairGo, pairBwd]

/-- A backward cone alone is paired with its keep. -/
theorem pairCones_bwd (m' : MergeG) : pairCones [] [m'] 0 0 = [(m'.keep m'.j false, m')] := by
  simp [pairCones, pairBwd]

/-- A step of one cone in each leg has the code of the merge cospan. -/
theorem MStep.code_single (P : CheckedPres) (m m' : MergeG) :
    (MStep.mk [m] [m']).code P = mCode P m m' := by
  simp only [MStep.code, mCode, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind]
  rcases m.cone P with _ | k <;> rcases m'.cone P with _ | k' <;> rfl

/-! ## Values -/

namespace Gens3

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens3 P B) {a b : Nat} {w F : Word}

/-- The value of typed segments: the vertical composite of their values, in order. -/
noncomputable def segsVal : (hs : List (List Event)) → (L : List (MergeG × MergeG)) →
    (h : SegsOK P a b w hs L) → (hF : seqApply P w (flat hs) = F) →
    (G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (segsNext P hs L)) h.next_ok (h.next_tgt.trans hF))
  | _, [], _, _ => 𝟙 _
  | hs, (m, m') :: r, h, hF => G.mergeVal h.1 hF ≫ segsVal (mNext P m m' hs) r h.2 (h.1.tgt.trans hF)

/-- **The value of a cospan step**: the values of its segments, from the top down. -/
noncomputable def mstepVal {hs : List (List Event)} (s : MStep) (h : s.OK P a b w hs)
    (hF : seqApply P w (flat hs) = F) :
    G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (s.next P hs)) h.next_ok (h.next_tgt.trans hF) :=
  G.segsVal hs s.segs h hF

end Gens3

end Diagram.Internal.Eval
