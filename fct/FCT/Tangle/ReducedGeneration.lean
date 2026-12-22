module

public import FCT.Tangle.Rebase

/-!
# Generation of CMDs from their reduced singularities (Wei's thesis Thm 4.31)

Wei proves Thm 4.31 for CMDs (TT `CMDGeneration`): the induction never uses the flatness clause
of a tangle, because the reconstruction (Prop 4.23) needs only a marked singular top cell.  This
file gives the two reductions of `FCT/Tangle/Generation.lean` in that form, read over
`pointPoset`.

* `LSTower.IsMarkedSingular m U`: an `(m, n)`-CMD with a marked top cell that is singular at
  every level (the reduced CMDs of Prop 3.33, TT `MarkedApex`).  It is invariant under
  rebasing (`isMarkedSingular_rebase_iff`).
* `LSTower.CMDPiece`, `cmdPiece_of_marked` and **`assembly_cmd`**: the assembly of Thm 4.12 for
  fibrewise-open CMDs over a point, from pieces refining to shifts of rebased normal marked
  singular CMDs, or to the empty tangle.
* **`LSTower.generated_of_reduced`** (TT `generated_of_reduced_cmd`): a fibrewise-open CMD over
  the point is generated once the normal marked singular CMDs over `pointPoset` of its
  codimension are.
* **`LSTower.generated_of_faces_raw`** and `generated_of_faces_normal` (TT `cmd_cone`): a
  boundary-raw-globular tower over the point with a marked singular top cell is generated once
  its source and target are.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

namespace LSTower

variable {B : PartOrd.{0}}

/-- **Marked singular CMDs** (TT `MarkedApex` with `IsCMDmn`): `(m, n)`-CMDs with a marked top
cell that is singular at every level. -/
def IsMarkedSingular {n : ℕ} (A : LSTower B n Bool) (m : ℕ) : Prop :=
  A.IsCMDmn m ∧ ∃ x : A.top, IsTop x ∧ A.label.obj x = true ∧ ∀ j, A.tower.dimSig x j = 0

theorem isMarkedSingular_rebase_iff {P : PartOrd.{0}} (e : P ≃o B) {n m : ℕ}
    (U : LSTower P (n + 1) Bool) : (U.rebase e).IsMarkedSingular m ↔ U.IsMarkedSingular m :=
  and_congr (isCMDmn_rebase_iff e m U) (exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun j =>
      Iff.of_eq (congrArg (fun s => s j = 0) (STower.dimSig_rebase e U.tower x)))))

/-- **Pieces of codimension `c` in a CMD of dimension `m`**: as `LSTower.Piece`, with marked
singular CMDs in place of singularities. -/
inductive CMDPiece (m c : ℕ) : {N : ℕ} → LSTower B N Bool → Prop
  | singular {d k j : ℕ} {V : LSTower B (d + k + 1) Bool} {P : PartOrd.{0}} (e : P ≃o B)
      (U : LSTower P (d + 1) Bool) (bound : j ≤ m) (codim : d + 1 = j + c)
      (shiftCount : k + j = m) (hN : U.IsNormal) (hS : U.IsMarkedSingular j)
      (q : Coarsening V ((U.shift k).rebase e)) (hq : IsTop (⟨_, q⟩ : Out V)) : CMDPiece m c V
  | empty {N : ℕ} {V : LSTower B N Bool} (height : m + c = N)
      (q : Coarsening V (LSTower.empty B N)) (hq : IsTop (⟨_, q⟩ : Out V)) : CMDPiece m c V

theorem cmdPiece_of_piece {m c N : ℕ} {V : LSTower B N Bool} (h : Piece m c V) :
    CMDPiece m c V := by
  cases h with
  | singular e U bound codim shiftCount hN hS q hq =>
    obtain ⟨hT, x, hx, hz, hd⟩ := hS
    refine .singular e U bound codim shiftCount hN ⟨hT.1, x, hx, ?_, hz⟩ q hq
    cases hl : U.label.obj x with
    | true => rfl
    | false =>
      have := U.totalDim_tdimSig_of_unmarked hl
      omega
  | empty height q hq => exact .empty height q hq

/-- **A marked leaf of a CMD is a piece.** -/
theorem cmdPiece_of_marked [Finite B] [Subsingleton B] {m n k : ℕ}
    {A : LSTower B (n + k + 1) Bool} (hT : A.IsCMDmn m) {V : LSTower B (n + k + 1) Bool}
    (q : LowerEmb V A) {v : V.top} (hv : IsTop v) (hl : A.label.obj (q.toFun v) = true)
    (hk : totalDim (A.tdimSig (q.toFun v)) = k) : CMDPiece m (n + k + 1 - m) V := by
  obtain ⟨U, c, -, hU, hS, htop, hsig, hlab⟩ := exists_reducedBrace_isCMDmn hT (q.toFun v) hk
  have hb : IsTop (A.tower.proj (q.toFun v)) := fun _ => (Subsingleton.elim _ _).le
  set e := OrderIso.iicOfIsTop hb
  have hkm : k ≤ m := hk ▸ hT.2.2 _ hl
  have hmN : m < n + k + 1 := hT.1
  let L := A.localBraceOver (q.toFun v) _ rfl
  let r : Coarsening V ((U.shift k).rebase e) :=
    (((V.toLocalBrace hv _ (q.proj_apply v).symm hb).comp
      ((q.localBraceOver v _ (q.proj_apply v).symm rfl).rebase e)).comp (L.nf.map.rebase e)).comp
      (c.rebase e)
  exact .singular e U (j := m - k) (Nat.sub_le _ _) (by omega) (by omega) hU
    ⟨hS, _, htop, hlab.trans hl, hsig⟩ r
    (isTop_of_isNormal r ((isNormal_rebase_iff e).2 ((isNormal_shift_iff k).2 hU)))

/-- **Assembly of CMDs** (Wei's thesis Thm 4.12 for CMDs): every fibrewise-open `(m, N)`-CMD
over a point is derived by binary gluing from pieces of codimension `N - m`. -/
theorem assembly_cmd [Finite B] [Subsingleton B] [Nonempty B] {N m : ℕ} (A : LSTower B N Bool)
    (hA : A.tower.IsFibOpen) (hT : A.IsCMDmn m) : Pasted (CMDPiece m (N - m)) A := by
  refine (reassembly_point A hA).mono fun V hV => ?_
  obtain ⟨rfl, q, x, -, hr⟩ := hV
  change LowerEmb V A at q
  obtain ⟨v, rfl⟩ := (hr x).2 le_rfl
  have hv : IsTop v := fun y => (q.le_iff y v).1 ((hr _).1 ⟨y, rfl⟩)
  cases hl : A.label.obj (q.toFun v) with
  | false => exact cmdPiece_of_piece (piece_of_unmarked hT.1 hv ((q.label_obj v).symm.trans hl))
  | true =>
    generalize hk : totalDim (A.tdimSig (q.toFun v)) = k
    have hkm : k ≤ m := hk ▸ hT.2.2 _ hl
    have hmN : m < N := hT.1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + k + 1 := ⟨N - k - 1, by omega⟩
    exact cmdPiece_of_marked hT q hv hl hk

/-- **A piece is generated when the normal marked singular CMDs over the point are.** -/
theorem Generated.of_cmdPiece {m c N : ℕ} {V : LSTower pointPoset.{0} N Bool}
    (h : ∀ {d j : ℕ} (U : LSTower pointPoset.{0} (d + 1) Bool),
      j ≤ m → d + 1 = j + c → U.IsNormal → U.IsMarkedSingular j → Generated U)
    (hV : CMDPiece m c V) : Generated V := by
  cases hV with
  | singular e U bound codim _ hN hS q _ =>
    have := e.injective.subsingleton
    have hU : Generated U := Generated.of_rebase e (h (U.rebase e) bound codim
      ((isNormal_rebase_iff e).2 hN) ((isMarkedSingular_rebase_iff e U).2 hS))
    exact .refine q (.rebase e (hU.shiftBy _))
  | empty height q _ => exact .refine q (generated_empty _)

/-- **Generation of CMDs is reduced to normal marked singular CMDs** (Wei's thesis Thm 4.31, the
assembly step; TT `generated_of_reduced_cmd`): a fibrewise-open `(m, N)`-CMD over the point is
generated if every normal marked singular `j`-CMD of height `j + (N - m)` over the point, with
`j ≤ m`, is. -/
theorem generated_of_reduced {N m : ℕ} (A : LSTower pointPoset.{0} N Bool)
    (hA : A.tower.IsFibOpen) (hT : A.IsCMDmn m)
    (h : ∀ {d j : ℕ} (U : LSTower pointPoset.{0} (d + 1) Bool),
      j ≤ m → d + 1 = j + (N - m) → U.IsNormal → U.IsMarkedSingular j → Generated U) :
    Generated A :=
  Generated.of_pasted (fun _ hV => Generated.of_cmdPiece h hV) (assembly_cmd A hA hT)

/-- **A boundary-raw-globular tower over the point with a marked singular top cell is generated
once its source and target are** (Wei's thesis Thm 4.31, the cone step; TT `cmd_cone`). -/
theorem generated_of_faces_raw {n : ℕ} (R : LSTower pointPoset.{0} (n + 1) Bool)
    (hR : R.tower.IsFibOpen) (hr : R.BoundaryRawGlobular hR)
    (hv : ∃ x : R.top, IsTop x ∧ R.label.obj x = true ∧ ∀ j, R.tower.dimSig x j = 0)
    (hs : Generated ((source (R.castHeight (Nat.add_comm n 1))
      (IsFibOpen.castHeight _ hR)).castHeight (Nat.zero_add n)))
    (ht : Generated ((target (R.castHeight (Nat.add_comm n 1))
      (IsFibOpen.castHeight _ hR)).castHeight (Nat.zero_add n))) :
    Generated R := by
  obtain ⟨D, B, s, t, hsi, hti, hc⟩ := reconstruction_of_raw R hR hr hv
  exact (Generated.cone B s t (hs.of_isom hsi) (ht.of_isom hti)).of_isom hc.symm

/-- The cone step for normal, boundary-globular marked singular CMDs. -/
theorem generated_of_faces_normal {n m : ℕ} (R : LSTower pointPoset.{0} (n + 1) Bool)
    (hR : R.tower.IsFibOpen) (hn : R.IsNormal) (hb : R.BoundaryGlobular hR)
    (hv : R.IsMarkedSingular m)
    (hs : Generated ((source (R.castHeight (Nat.add_comm n 1))
      (IsFibOpen.castHeight _ hR)).castHeight (Nat.zero_add n)))
    (ht : Generated ((target (R.castHeight (Nat.add_comm n 1))
      (IsFibOpen.castHeight _ hR)).castHeight (Nat.zero_add n))) :
    Generated R :=
  generated_of_faces_raw R hR (boundaryRawGlobular_of_boundaryGlobular hR hn hb) hv.2 hs ht

end LSTower

end FCT.Truss
