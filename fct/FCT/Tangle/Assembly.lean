module

public import FCT.Tangle.Slabs
public import FCT.Geometry.Singularity

/-!
# Assembly from normal singularities and empty pieces (Wei's thesis Thm 4.12)

**Assembly** (`LSTower.assembly`, Wei Thm 4.12, TT `SingularityAssembly.assembly`): every
fibrewise-open `(m, n)`-tangle over a point is derived by binary gluing (`LSTower.Pasted`) from
pieces (`LSTower.Piece m (n - m)`), each of which refines to a shift of a normal singularity of
codimension `n - m` or to the empty tangle, by a normalising coarsening.

The proof reads each leaf of the binary reassembly (`LSTower.reassembly_point`, Prop 4.9) as the
local brace at its top cell, and applies the local normal forms (Prop 3.33).
* A tower with a top cell coarsens onto its local brace at that cell, rebased to the full base
  (`STower.isCoarsening_toLocalBrace`, `LSTower.toLocalBrace`).
* A leaf `V` of `A` embeds onto the cells below a maximal cell `x`, so its top cell maps to `x`
  and its local brace coarsens onto that of `x` (`LSTower.LowerEmb.localBraceOver`).
* At a marked `x` the normal form of the local brace is a shift of a normal singularity
  (`LSTower.exists_reducedBrace_isSingularity`); at an unmarked `x` the leaf is unmarked and
  collapses onto the empty tangle (`LSTower.isTop_collapse`).
* A coarsening into a normal tower is terminal (`LSTower.isTop_iff_isNormal_tgt`), so every
  refinement is normalising.

## Main declarations

* `STower.isCoarsening_toLocalBrace`, `LSTower.toLocalBrace`.
* `LSTower.Piece`, `LSTower.piece_of_marked`, `LSTower.piece_of_unmarked`.
* **`LSTower.assembly`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Set

universe u

/-- The principal down-set of a top element is the whole poset. -/
def _root_.OrderIso.iicOfIsTop {X : Type*} [PartialOrder X] {b : X} (hb : IsTop b) :
    Set.Iic b ≃o X where
  toFun := Subtype.val
  invFun y := ⟨y, hb y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The inclusion of a poset with a top element into the principal down-set of the top. -/
def _root_.OrderHom.toIic {X : Type*} [PartialOrder X] {x : X} (hx : IsTop x) : X →o Set.Iic x :=
  ⟨fun y => ⟨y, hx y⟩, fun _ _ h => h⟩

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F] (q : Bundle E F)

/-- Bundles send top elements to top elements. -/
lemma isTop_proj {x : F} (hx : IsTop x) : IsTop (q.proj x) := fun e => by
  obtain ⟨y, rfl⟩ := q.proj_surjective e
  exact q.proj.monotone (hx y)

/-- The restriction of a bundle to the cells below a top cell, as a map from the bundle. -/
def HomOver.toRestrict {x : F} (hx : IsTop x) :
    HomOver q (q.restrict x) (OrderHom.toIic (q.isTop_proj hx)) where
  toFun := OrderHom.toIic hx
  proj_toFun _ := rfl
  frame_mono _ _ _ h := h

lemma HomOver.isCoarsening_toRestrict {x : F} (hx : IsTop x) :
    (HomOver.toRestrict q hx).IsCoarsening := by
  rw [isCoarsening_iff]
  refine ⟨fun _ h => h, fun w t ht => ⟨t.1, congrArg Subtype.val ht, rfl⟩⟩

/-- At the bottom level, the map into the rebased restriction. -/
def HomOver.toRestrictBase {x : F} (hx : IsTop x) :
    HomOver q ((q.restrict x).rebase (OrderIso.iicOfIsTop (q.isTop_proj hx))) OrderHom.id where
  toFun := OrderHom.toIic hx
  proj_toFun _ := rfl
  frame_mono _ _ _ h := h

lemma HomOver.isCoarsening_toRestrictBase {x : F} (hx : IsTop x) :
    (HomOver.toRestrictBase q hx).IsCoarsening := by
  rw [isCoarsening_iff]
  refine ⟨fun _ h => by rw [rebase_dim]; exact h, fun w t ht => ⟨t.1, ht, rfl⟩⟩

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **A tower with a top cell coarsens onto its local brace at it**, rebased to the full base. -/
theorem isCoarsening_toLocalBrace {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) {x : F}
    (hx : IsTop x) (b : B) (hb : T.proj x = b) (hbt : IsTop b) :
    T.IsCoarsening (rebase (OrderIso.iicOfIsTop hbt) (T.localBraceOver x b hb))
      (OrderHom.toIic hx) := by
  subst hb
  induction n generalizing F with
  | zero =>
    cases T with | snoc T q =>
    cases T
    exact ⟨OrderHom.id, rfl, Bundle.HomOver.toRestrictBase q hx, rfl,
      Bundle.HomOver.isCoarsening_toRestrictBase q hx⟩
  | succ n ih =>
    cases T with | snoc T q =>
    exact ⟨_, ih T (q.isTop_proj hx) hbt, Bundle.HomOver.toRestrict q hx, rfl,
      Bundle.HomOver.isCoarsening_toRestrict q hx⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type*} [Category C]

/-- **A labelled tower with a top cell coarsens onto its local brace at it**, rebased. -/
def toLocalBrace (A : LSTower B (n + 1) C) {x : A.top} (hx : IsTop x) (b : B)
    (hb : A.tower.proj x = b) (hbt : IsTop b) :
    Coarsening A ((A.localBraceOver x b hb).rebase (OrderIso.iicOfIsTop hbt)) where
  toFun := OrderHom.toIic hx
  isCoarsening := A.tower.isCoarsening_toLocalBrace hx b hb hbt
  label := rfl

/-- A coarsening into a normal tower is normalising. -/
lemma isTop_of_isNormal {A D : LSTower B n C} (q : Coarsening A D) (hD : D.IsNormal) :
    IsTop (⟨D, q⟩ : Out A) :=
  (isTop_iff_isNormal_tgt _).2 hD

end LSTower

/-! ### Pieces and assembly -/

namespace LSTower

variable {B : PartOrd.{0}}

/-- **Pieces of codimension `c` in a tangle of dimension `m`** (Wei's thesis Thm 4.12, TT
`SingularityAssembly.Piece`): towers with a normalising coarsening onto a shift of a normal
`j`-singularity of height `j + c` over a point, rebased, or onto the empty tangle of height
`m + c`. -/
inductive Piece (m c : ℕ) : {N : ℕ} → LSTower B N Bool → Prop
  | singular {d k j : ℕ} {V : LSTower B (d + k + 1) Bool} {P : PartOrd.{0}} (e : P ≃o B)
      (U : LSTower P (d + 1) Bool) (bound : j ≤ m) (codim : d + 1 = j + c)
      (shiftCount : k + j = m) (hN : U.IsNormal) (hS : U.IsSingularity j)
      (q : Coarsening V ((U.shift k).rebase e)) (hq : IsTop (⟨_, q⟩ : Out V)) : Piece m c V
  | empty {N : ℕ} {V : LSTower B N Bool} (height : m + c = N)
      (q : Coarsening V (LSTower.empty B N)) (hq : IsTop (⟨_, q⟩ : Out V)) : Piece m c V

/-- **An unmarked tower with a top cell is a piece**: it collapses onto the empty tangle. -/
theorem piece_of_unmarked {m N : ℕ} (hm : m < N) {V : LSTower B N Bool} {v : V.top}
    (hv : IsTop v) (hl : V.label.obj v = false) : Piece m (N - m) V :=
  have hK : V.tower.proj.monotone.functor ⋙ (Functor.const _).obj false = V.label :=
    CategoryTheory.Functor.ext (fun y => (V.label_eq_false_of_le (hv y) hl).symm)
      fun _ _ _ => Subsingleton.elim _ _
  .empty (by omega) (V.collapse _ hK) (isTop_collapse _ _ _)

/-- **A marked leaf is a piece**: a tower with a top cell `v`, lower-embedded in a fibrewise-open
tangle over a point with `v` marked of total transverse dimension `k`, refines to the `k`-fold
shift of a normal singularity. -/
theorem piece_of_marked [Finite B] [Subsingleton B] {m n k : ℕ} {A : LSTower B (n + k + 1) Bool}
    (hA : A.tower.IsFibOpen) (hT : A.IsTangle m) {V : LSTower B (n + k + 1) Bool}
    (q : LowerEmb V A) {v : V.top} (hv : IsTop v) (hl : A.label.obj (q.toFun v) = true)
    (hk : totalDim (A.tdimSig (q.toFun v)) = k) : Piece m (n + k + 1 - m) V := by
  obtain ⟨U, c, -, hU, hS, -⟩ := exists_reducedBrace_isSingularity hA hT (q.toFun v) hk
  have hb : IsTop (A.tower.proj (q.toFun v)) := fun _ => (Subsingleton.elim _ _).le
  set e := OrderIso.iicOfIsTop hb
  have hkm : k ≤ m := hk ▸ hT.1.2.2 _ hl
  have hmN : m < n + k + 1 := hT.1.1
  let L := A.localBraceOver (q.toFun v) _ rfl
  let r : Coarsening V ((U.shift k).rebase e) :=
    (((V.toLocalBrace hv _ (q.proj_apply v).symm hb).comp
      ((q.localBraceOver v _ (q.proj_apply v).symm rfl).rebase e)).comp (L.nf.map.rebase e)).comp
      (c.rebase e)
  exact .singular e U (j := m - k) (Nat.sub_le _ _) (by omega) (by omega) hU hS r
    (isTop_of_isNormal r ((isNormal_rebase_iff e).2 ((isNormal_shift_iff k).2 hU)))

/-- **Assembly** (Wei's thesis Thm 4.12, TT `SingularityAssembly.assembly`): every
fibrewise-open `(m, N)`-tangle over a point is derived by binary gluing from pieces of
codimension `N - m`, each refining to a shift of a normal singularity or to the empty tangle. -/
theorem assembly [Finite B] [Subsingleton B] [Nonempty B] {N m : ℕ} (A : LSTower B N Bool)
    (hA : A.tower.IsFibOpen) (hT : A.IsTangle m) : Pasted (Piece m (N - m)) A := by
  refine (reassembly_point A hA).mono fun V hV => ?_
  obtain ⟨rfl, q, x, -, hr⟩ := hV
  change LowerEmb V A at q
  obtain ⟨v, rfl⟩ := (hr x).2 le_rfl
  have hv : IsTop v := fun y => (q.le_iff y v).1 ((hr _).1 ⟨y, rfl⟩)
  cases hl : A.label.obj (q.toFun v) with
  | false => exact piece_of_unmarked hT.1.1 hv ((q.label_obj v).symm.trans hl)
  | true =>
    generalize hk : totalDim (A.tdimSig (q.toFun v)) = k
    have hkm : k ≤ m := hk ▸ hT.1.2.2 _ hl
    have hmN : m < N := hT.1.1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + k + 1 := ⟨N - k - 1, by omega⟩
    exact piece_of_marked hA hT q hv hl hk

end LSTower

end FCT.Truss
