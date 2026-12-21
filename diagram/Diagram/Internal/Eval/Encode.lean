module

public import Diagram.Typing.Formation

/-!
# Diagram.Internal.Eval.Encode — encoding dense 1-diagrams as codes (PLAN §7.1 K1, §7.2 N4)

Decoding (`Diagram.Typing.Decode`) reads a sparse code as a dense diagram over the label level.
This file goes back in dimensions zero and one:

* `enc0` encodes a label-level morphism `(a, l, b)` as `Rew0.id` when `a = b` and as the typed
  incidence `Rew0.step a b l` otherwise. On valid morphisms it inverts `dec0M` (`dec0M_enc0`).
* `enc1` encodes a dense zigzag of the label level as the 1-code with source its first regular
  point and one cospan `⟨enc0 fwdⱼ, enc0 bwdⱼ⟩` per singular height. On valid zigzags it inverts
  decoding (`decD_enc1`).

The slices of a code are computed by `slicesAux`; `slicesAux_ilv` reads them off when each leg
is known to apply, as the interleaving `ilv` of the regular and singular slices.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape

/-! ## Interleaved slices -/

section Ilv

variable {D R : Type}

/-- The interleaving `r₀ s₀ r₁ … s_{k-1} r_k` of two sequences. -/
def ilv (r s : ℕ → D) : ℕ → List D
  | 0 => [r 0]
  | k + 1 => r 0 :: s 0 :: ilv (fun i => r (i + 1)) (fun i => s (i + 1)) k

theorem ilv_length (r s : ℕ → D) : ∀ k, (ilv r s k).length = 2 * k + 1
  | 0 => rfl
  | k + 1 => by simp only [ilv, List.length_cons, ilv_length _ _ k]; omega

theorem ilv_getD_even (d : D) : ∀ (r s : ℕ → D) (k i : ℕ), i ≤ k →
    (ilv r s k).getD (2 * i) d = r i
  | r, s, 0, i, h => by
    obtain rfl : i = 0 := by omega
    rfl
  | r, s, k + 1, 0, _ => rfl
  | r, s, k + 1, i + 1, h => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    simp only [ilv, List.getD_cons_succ]
    exact ilv_getD_even d (fun i => r (i + 1)) (fun i => s (i + 1)) k i (by omega)

theorem ilv_getD_odd (d : D) : ∀ (r s : ℕ → D) (k j : ℕ), j < k →
    (ilv r s k).getD (2 * j + 1) d = s j
  | r, s, 0, j, h => absurd h (Nat.not_lt_zero _)
  | r, s, k + 1, 0, _ => rfl
  | r, s, k + 1, j + 1, h => by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega]
    simp only [ilv, List.getD_cons_succ]
    exact ilv_getD_odd d (fun i => r (i + 1)) (fun i => s (i + 1)) k j (by omega)

/-- **Slices from legs.** When every forward leg takes `rⱼ` to `sⱼ` and every backward leg takes
`sⱼ` back to `rⱼ₊₁`, the slices are the interleaving of `r` and `s`. -/
theorem slicesAux_ilv (o : LevelOps D R) : ∀ (r s : ℕ → D) (cs : List (Cospan R)),
    (∀ j (h : j < cs.length), o.fwd cs[j].fwd (r j) = .ok (s j) ∧
      o.bwd cs[j].bwd (s j) = .ok (r (j + 1))) →
    slicesAux o (r 0) cs = .ok (ilv r s cs.length)
  | r, s, [], _ => rfl
  | r, s, c :: cs, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := slicesAux_ilv o (fun i => r (i + 1)) (fun i => s (i + 1)) cs
      (fun j hj => by
        have := h (j + 1) (by simp only [List.length_cons]; omega)
        rw [List.getElem_cons_succ] at this
        exact this)
    simp only [slicesAux, h0.1, h0.2, bind, Except.bind, pure, Except.pure]
    simp only [Nat.zero_add] at ih
    rw [ih]
    rfl

end Ilv

/-! ## Dimension zero -/

variable {sig : Signature}

/-- Encode a label-level morphism as a 0-rewrite. -/
def enc0 (m : LMor) : Rew0 := if m.1 = m.2.2 then .id else .step m.1 m.2.2 m.2.1

theorem fwd_enc0 (m : LMor) : (ops0 sig).fwd (enc0 m) m.1 = .ok m.2.2 := by
  unfold enc0
  split
  · rename_i h; simp only [ops0, h]
  · simp [ops0]

theorem bwd_enc0 (m : LMor) : (ops0 sig).bwd (enc0 m) m.2.2 = .ok m.1 := by
  unfold enc0
  split
  · rename_i h; simp only [ops0, h]
  · simp [ops0]

/-- On valid morphisms, `enc0` inverts `dec0M`. -/
theorem dec0M_enc0 {m : LMor} (hm : (labLevel sig).MorOK m) : dec0M m.1 (enc0 m) = some m := by
  obtain ⟨a, l, b⟩ := m
  unfold enc0
  dsimp only
  split
  · rename_i h
    subst h
    have : l = none := by
      simp only [↓reduceIte] at hm
      exact hm.1
    subst this
    rfl
  · rfl

/-! ## Dimension one -/

/-- The cospans of a dense zigzag of the label level, encoded leg by leg. -/
def encCs (X : Zigzag (labLevel sig)) : List (Cospan Rew0) :=
  List.ofFn fun j => ⟨enc0 (X.fwd j), enc0 (X.bwd j)⟩

/-- Encode a dense zigzag of the label level as a 1-code. -/
def enc1 (X : Zigzag (labLevel sig)) : Diag 1 :=
  (⟨X.reg 0, encCs X⟩ : DiagN Cell0 Rew0)

/-- The regular points of a zigzag, indexed by `ℕ`. -/
def regN (X : Zigzag (labLevel sig)) (i : ℕ) : Cell0 :=
  if h : i < X.len + 1 then X.reg ⟨i, h⟩ else X.reg 0

/-- The singular points of a zigzag, indexed by `ℕ`. -/
def singN (X : Zigzag (labLevel sig)) (j : ℕ) : Cell0 :=
  if h : j < X.len then X.sing ⟨j, h⟩ else default

theorem regN_fin (X : Zigzag (labLevel sig)) (i : Fin (X.len + 1)) : regN X i.val = X.reg i := by
  simp [regN, i.isLt]

theorem singN_fin (X : Zigzag (labLevel sig)) (j : Fin X.len) : singN X j.val = X.sing j := by
  simp [singN, j.isLt]

theorem encCs_length (X : Zigzag (labLevel sig)) : (encCs X).length = X.len := by
  simp [encCs]

theorem encCs_getElem (X : Zigzag (labLevel sig)) (j : ℕ) (h : j < (encCs X).length) :
    (encCs X)[j] = ⟨enc0 (X.fwd ⟨j, by simpa [encCs] using h⟩),
      enc0 (X.bwd ⟨j, by simpa [encCs] using h⟩)⟩ := by
  simp [encCs]

/-- The slices of an encoded valid zigzag are its points. -/
theorem slices_enc1 {X : Zigzag (labLevel sig)} (hX : X.OK) :
    slicesAux (ops0 sig) (X.reg 0) (encCs X) = .ok (ilv (regN X) (singN X) X.len) := by
  have e0 : regN X 0 = X.reg 0 := by simp [regN]
  rw [← e0, ← encCs_length X]
  refine slicesAux_ilv (ops0 sig) (regN X) (singN X) (encCs X) (fun j hj => ?_)
  have hj' : j < X.len := by simpa [encCs_length] using hj
  rw [encCs_getElem]
  dsimp only
  have h1 : regN X j = (X.fwd ⟨j, hj'⟩).1 := by
    rw [show (X.fwd ⟨j, hj'⟩).1 = X.reg (⟨j, hj'⟩ : Fin X.len).castSucc from hX.fwd_src _]
    simp [regN, show j < X.len + 1 by omega]
  have h2 : singN X j = (X.fwd ⟨j, hj'⟩).2.2 := by
    rw [show (X.fwd ⟨j, hj'⟩).2.2 = X.sing ⟨j, hj'⟩ from hX.fwd_tgt _]
    simp [singN, hj']
  have h3 : singN X j = (X.bwd ⟨j, hj'⟩).2.2 := by
    rw [show (X.bwd ⟨j, hj'⟩).2.2 = X.sing ⟨j, hj'⟩ from hX.bwd_tgt _]
    simp [singN, hj']
  have h4 : regN X (j + 1) = (X.bwd ⟨j, hj'⟩).1 := by
    rw [show (X.bwd ⟨j, hj'⟩).1 = X.reg (⟨j, hj'⟩ : Fin X.len).succ from hX.bwd_src _]
    simp [regN, show j + 1 < X.len + 1 by omega]
  rw [h1, h2, fwd_enc0, ← h2, h3, bwd_enc0, ← h4]
  exact ⟨rfl, rfl⟩

theorem decZ_enc1 {X : Zigzag (labLevel sig)} (hX : X.OK) :
    decZ (ops0 sig) (labLevel sig) (fun c => some c) dec0M (⟨X.reg 0, encCs X⟩ : DiagN Cell0 Rew0) =
      some X := by
  refine decZ_eq (ops0 sig) (L := labLevel sig) (dO := fun c => some c) (dM := dec0M) (slices_enc1 hX) X (encCs_length X).symm
    (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [ilv_getD_even _ _ _ X.len i.val (by omega), regN_fin]
  · rw [ilv_getD_odd _ _ _ X.len j.val j.isLt, singN_fin]
  · rw [ilv_getD_even _ _ _ X.len j.val (by omega), encCs_getElem]
    show dec0M (regN X j.val) (enc0 (X.fwd j)) = _
    rw [show regN X j.val = (X.fwd j).1 from (regN_fin X j.castSucc).trans (hX.fwd_src j).symm]
    exact dec0M_enc0 (hX.fwd_ok j)
  · rw [ilv_getD_even _ _ _ X.len (j.val + 1) (by omega), encCs_getElem]
    show dec0M (regN X (j.val + 1)) (enc0 (X.bwd j)) = _
    rw [show regN X (j.val + 1) = (X.bwd j).1 from (regN_fin X j.succ).trans (hX.bwd_src j).symm]
    exact dec0M_enc0 (hX.bwd_ok j)

/-- **Round trip in dimension one.** A valid dense zigzag of the label level is the decoding of
its encoding. -/
theorem decD_enc1 {X : Zigzag (labLevel sig)} (hX : X.OK) : decD sig 1 (enc1 X) = some X :=
  decZ_enc1 hX

end Diagram.Internal.Eval
