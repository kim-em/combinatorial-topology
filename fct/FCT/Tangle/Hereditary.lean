module

public import FCT.Tangle.FaceCMD

/-!
# Generation under a hereditary boundary hypothesis (Wei's thesis Thm 4.31, Cor 4.32)

Wei closes Thm 4.31 by strong induction on the intrinsic dimension (TT
`CMDGeneration.generated_hereditary_cmd`).  A CMD is assembled from its reduced braces, each a
normal marked singular CMD.  A reduced brace of dimension zero is globular automatically
(Cor 4.18) and has unmarked faces; one of positive dimension is a double cone on its faces once
it is boundary globular, and its faces are CMDs of one dimension less.  The only hypothesis is
boundary globularity of the positive-dimensional reduced braces reached along the recursion.

Natively the recursion is stated for a class `𝒢` of towers over `pointPoset` that is closed
under passing to the faces of positive-dimensional reduced braces, all of which are boundary
raw globular.  W states the same through `HereditaryBoundary` and `FaceStep`.

* `LSTower.IsReducedBraceAt A x h U`: `U`, over the down-set of the base below `x`, is a reduced
  brace of `A` at `x`: the normal form of the local brace is isomorphic to its `k`-fold shift,
  `k` the total transverse dimension of `x` (as in `exists_reducedBrace_isCMDmn`).
* **`LSTower.generated_of_reducedBraces`**: a fibrewise-open CMD over the point is generated if
  its normal marked singular reduced braces are (TT `generated_of_reduced_cmd`).
* **`LSTower.generated_of_hereditary`** (TT `generated_hereditary_cmd`).
* **`LSTower.generated_of_height_le_three`** (Cor 4.32, TT `generated_cmd_of_height_le_three`):
  every fibrewise-open CMD of height at most three over the point is generated, with no
  hypothesis, and so is every such tangle (`IsTangle.generated_of_height_le_three`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

namespace LSTower

variable {B : PartOrd.{0}}

/-- **Reduced braces** (W `Problem.reduced`, `reducedLocal`): `U`, over the down-set of the base
below `x`, is a reduced brace of `A` at `x` if the normal form of the local brace at `x` is
isomorphic to its `k`-fold shift, `k` the total transverse dimension of `x`. -/
def IsReducedBraceAt {N : ℕ} (A : LSTower B N Bool) (x : A.top) {d k : ℕ} (h : N = d + k + 1)
    (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (d + 1) Bool) : Prop :=
  totalDim (A.tdimSig x) = k ∧ Isom (((A.localBraceOver x _ rfl).nf.tgt).castHeight h) (U.shift k)

/-- Reduced braces of fibrewise-open towers are fibrewise open. -/
theorem IsReducedBraceAt.isFibOpen {N : ℕ} {A : LSTower B N Bool} (hA : A.tower.IsFibOpen)
    {x : A.top} {d k : ℕ} {h : N = d + k + 1}
    {U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (d + 1) Bool}
    (hU : A.IsReducedBraceAt x h U) : U.tower.IsFibOpen := by
  obtain ⟨-, c, -⟩ := hU
  have hL := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hN := (A.localBraceOver x _ rfl).nf.map.isCoarsening.isFibOpen hL
  exact STower.IsFibOpen.of_shift k (c.isCoarsening.isFibOpen (IsFibOpen.castHeight h hN))

/-- **A CMD is generated once its reduced braces are** (Wei's thesis Thm 4.31, the assembly
step; TT `generated_of_reduced_cmd`): a fibrewise-open `(m, N)`-CMD over the point is generated
if every reduced brace at a marked cell of total transverse dimension `k` that is normal and a
marked singular `(m - k)`-CMD is. -/
theorem generated_of_reducedBraces {N m : ℕ} (A : LSTower pointPoset.{0} N Bool)
    (hA : A.tower.IsFibOpen) (hT : A.IsCMDmn m)
    (h : ∀ x : A.top, A.label.obj x = true → ∀ {d k : ℕ} (h : N = d + k + 1)
      (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (d + 1) Bool),
      A.IsReducedBraceAt x h U → U.IsNormal → U.IsMarkedSingular (m - k) → Generated U) :
    Generated A := by
  refine Generated.of_pasted (fun V hV => ?_) (reassembly_point A hA)
  obtain ⟨rfl, q, x, -, hr⟩ := hV
  change LowerEmb V A at q
  obtain ⟨v, rfl⟩ := (hr x).2 le_rfl
  have hv : IsTop v := fun y => (q.le_iff y v).1 ((hr _).1 ⟨y, rfl⟩)
  cases hl : A.label.obj (q.toFun v) with
  | false =>
    have hl' : V.label.obj v = false := (q.label_obj v).symm.trans hl
    exact generated_of_unmarked V fun y => V.label_eq_false_of_le (hv y) hl'
  | true =>
    generalize hk : totalDim (A.tdimSig (q.toFun v)) = k
    have hkm : k ≤ m := hk ▸ hT.2.2 _ hl
    have hmN : m < N := hT.1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + k + 1 := ⟨N - k - 1, by omega⟩
    obtain ⟨U, c, hc, hU, hS, htop, hsig, hlab⟩ := exists_reducedBrace_isCMDmn hT (q.toFun v) hk
    have hG : Generated U := h _ hl rfl U ⟨hk, c, hc⟩ hU ⟨hS, _, htop, hlab.trans hl, hsig⟩
    have hb : IsTop (A.tower.proj (q.toFun v)) := fun _ => (Subsingleton.elim _ _).le
    set e := OrderIso.iicOfIsTop hb
    let L := A.localBraceOver (q.toFun v) _ rfl
    let r : Coarsening V ((U.shift k).rebase e) :=
      (((V.toLocalBrace hv _ (q.proj_apply v).symm hb).comp
        ((q.localBraceOver v _ (q.proj_apply v).symm rfl).rebase e)).comp
          (L.nf.map.rebase e)).comp (c.rebase e)
    exact .refine r (.rebase e (hG.shiftBy k))

/-- The order isomorphism of a one-point poset with `pointPoset`. -/
def pointIso (P : PartOrd.{0}) [Subsingleton P] (p : P) : P ≃o pointPoset.{0} where
  toFun _ := PUnit.unit
  invFun _ := p
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  map_rel_iff' := ⟨fun _ => (Subsingleton.elim _ _).le, fun _ => le_rfl⟩

/-- **Generation under a hereditary boundary hypothesis** (Wei's thesis Thm 4.31; TT
`generated_hereditary_cmd`).  Let `𝒢` be a class of towers over the point such that for every
fibrewise-open `(m, N)`-CMD `A` in `𝒢`, every normal marked singular reduced brace of `A` of
positive dimension, read over `pointPoset`, is boundary raw globular and has its faces in `𝒢`.
Then every fibrewise-open CMD in `𝒢` is generated. -/
theorem generated_of_hereditary (𝒢 : ∀ {N : ℕ}, LSTower pointPoset.{0} N Bool → Prop)
    (hG : ∀ {N m : ℕ} (A : LSTower pointPoset.{0} N Bool), A.tower.IsFibOpen → A.IsCMDmn m →
      𝒢 A → ∀ x : A.top, A.label.obj x = true → ∀ {d k : ℕ} (h : N = d + k + 1)
        (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (d + 1) Bool),
        A.IsReducedBraceAt x h U → U.IsNormal → U.IsMarkedSingular (m - k) → 0 < m - k →
        ∀ (e : PartOrd.of (Set.Iic (A.tower.proj x)) ≃o pointPoset.{0})
          (hV : (U.rebase e).tower.IsFibOpen),
          (U.rebase e).BoundaryRawGlobular hV ∧
            ∀ fe : FrameEnd, 𝒢 (face fe d ((U.rebase e).castHeight (Nat.add_comm d 1))
              (IsFibOpen.castHeight _ hV))) :
    ∀ (m : ℕ) {N : ℕ} (A : LSTower pointPoset.{0} N Bool), A.tower.IsFibOpen → A.IsCMDmn m →
      𝒢 A → Generated A := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro N A hA hT hg
  refine generated_of_reducedBraces A hA hT fun x hx d k h U hU hN hS => ?_
  let e := pointIso (PartOrd.of (Set.Iic (A.tower.proj x))) ⟨A.tower.proj x, Set.mem_Iic.2 le_rfl⟩
  have hV : (U.rebase e).tower.IsFibOpen := (hU.isFibOpen hA).rebase e
  refine Generated.of_rebase e ?_
  have hVN : (U.rebase e).IsNormal := (isNormal_rebase_iff e).2 hN
  have hVS : (U.rebase e).IsMarkedSingular (m - k) := (isMarkedSingular_rebase_iff e U).2 hS
  have hj : m - k < d + 1 := hVS.1.1
  rcases Nat.eq_zero_or_pos (m - k) with hz | hp
  · have h0 : (U.rebase e).IsCMDmn 0 := hz ▸ hVS.1
    have hb : (U.rebase e).BoundaryRawGlobular hV :=
      boundaryRawGlobular_of_boundaryGlobular hV hVN
        (boundaryGlobular_of_globular hV (globular_of_dim_le_one h0 (Nat.zero_le 1)))
    have hc := (isCMDmn_castHeight_iff (Nat.add_comm d 1) (U.rebase e)).2 h0
    exact generated_of_faces_raw _ hV hb hVS.2
      (generated_of_unmarked _ (label_face_eq_false _ _ _ hc))
      (generated_of_unmarked _ (label_face_eq_false _ _ _ hc))
  · obtain ⟨hb, hf⟩ := hG A hA hT hg x hx h U hU hN hS hp e hV
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hc : ((U.rebase e).castHeight (Nat.add_comm (d' + 1) 1)).IsCMDmn (m - k - 1 + 1) :=
      (isCMDmn_castHeight_iff _ _).2 (by rw [show m - k - 1 + 1 = m - k by omega]; exact hVS.1)
    exact generated_of_faces_raw _ hV hb hVS.2
      (ih (m - k - 1) (by omega) _ (isFibOpen_face _ _ _ _) (isCMDmn_face _ _ _ hc) (hf .lower))
      (ih (m - k - 1) (by omega) _ (isFibOpen_face _ _ _ _) (isCMDmn_face _ _ _ hc) (hf .upper))

/-- **Cor 4.32** (Wei's thesis; TT `generated_cmd_of_height_le_three`): every fibrewise-open
CMD of height at most three over the point is generated by the elementary operations.  The
reduced braces have height at most three, so they are globular (Cor 4.18). -/
theorem generated_of_height_le_three {N m : ℕ} (A : LSTower pointPoset.{0} N Bool)
    (hA : A.tower.IsFibOpen) (hT : A.IsCMDmn m) (hN : N ≤ 3) : Generated A := by
  refine generated_of_hereditary (fun {N} _ => N ≤ 3) ?_ m A hA hT hN
  intro N m A _ _ hg x _ d k h U _ hUN hUS _ e hV
  refine ⟨boundaryRawGlobular_of_boundaryGlobular hV ((isNormal_rebase_iff e).2 hUN)
    (boundaryGlobular_of_globular hV (globular_of_height_le_three
      ((isMarkedSingular_rebase_iff e U).2 hUS).1 hV (by omega))), fun _ => by omega⟩

/-- **Cor 4.32 for tangles**: every fibrewise-open tangle of height at most three over the point
is generated. -/
theorem IsTangle.generated_of_height_le_three {N m : ℕ} {A : LSTower pointPoset.{0} N Bool}
    (hT : A.IsTangle m) (hA : A.tower.IsFibOpen) (hN : N ≤ 3) : Generated A :=
  LSTower.generated_of_height_le_three A hA hT.1 hN

end LSTower

end FCT.Truss
