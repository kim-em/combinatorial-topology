module

public import Diagram.Internal.Cell

/-!
# Diagram.Internal.Lens — selecting and replacing a sub-diagram with fixed interface

PLAN §7.1 asks for "a lens law for selecting and replacing a subdiagram with fixed
interface".  For an `(n+1)`-diagram `d` the sub-diagram at the top-level address
`[Rᵢ, R_{i+len}]` is the block of cospans `i … i+len-1` with source the regular slice `Rᵢ`:

* `Diag.block d i len` selects it (`get`),
* `Diag.replaceBlock d i len x` replaces it by the cospans of `x` (`set`).

Lens laws (`block_replaceBlock`, `replaceBlock_block`, `replaceBlock_replaceBlock`) hold on
codes, and replacement with fixed interface preserves well-formedness and the target
(`replaceBlock_ok`): if `x` is well formed with `src x = Rᵢ` and `tgt x = R_{i+len}`, the
result checks and has the same target as `d`.  Deeper addresses (inside a slice) need
replacement inside rewrites and are not covered here.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

variable {sig : Signature} {n : Nat}

/-- The regular slice `Rᵢ` of a diagram (the end of the walk over the first `i` cospans). -/
def Diag.regSlice (sig : Signature) (d : Diag (n + 1)) (i : Nat) : Except CoreError (Diag n) :=
  walkEnd (ops sig n) (Diag.src d) ((Diag.cospans d).take i)

/-- Select the block of `len` cospans starting at cospan `i`. -/
def Diag.block (sig : Signature) (d : Diag (n + 1)) (i len : Nat) : Except CoreError (Diag (n + 1)) := do
  let r ← Diag.regSlice sig d i
  pure (Diag.mk r (((Diag.cospans d).drop i).take len))

/-- Replace the block of `len` cospans starting at cospan `i` by the cospans of `x`. -/
def Diag.replaceBlock (d : Diag (n + 1)) (i len : Nat) (x : Diag (n + 1)) : Diag (n + 1) :=
  Diag.mk (Diag.src d) ((Diag.cospans d).take i ++ (Diag.cospans x) ++ (Diag.cospans d).drop (i + len))

@[simp] theorem Diag.src_mk (s : Diag n) (cs : List (Cospan (Rew n))) : Diag.src (Diag.mk s cs) = s := rfl
@[simp] theorem Diag.cospans_mk (s : Diag n) (cs : List (Cospan (Rew n))) :
    Diag.cospans (Diag.mk s cs) = cs := rfl
@[simp] theorem Diag.mk_src_cospans (d : Diag (n + 1)) : Diag.mk (Diag.src d) (Diag.cospans d) = d := rfl

/-- **get ∘ set**: selecting a replaced block gives back the replacement. -/
theorem block_replaceBlock {d x : Diag (n + 1)} {i len : Nat} (hi : i ≤ (Diag.cospans d).length)
    (hsrc : Diag.regSlice sig d i = .ok (Diag.src x)) :
    Diag.block sig (Diag.replaceBlock d i len x) i (Diag.cospans x).length = .ok x := by
  have ht : ((Diag.cospans d).take i ++ (Diag.cospans x) ++ (Diag.cospans d).drop (i + len)).take i = (Diag.cospans d).take i := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp [hi])]
    simp [List.take_take]
  have hd : ((Diag.cospans d).take i ++ (Diag.cospans x) ++ (Diag.cospans d).drop (i + len)).drop i =
      (Diag.cospans x) ++ (Diag.cospans d).drop (i + len) := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp [hi])]
    simp
  simp only [Diag.block, Diag.regSlice, Diag.replaceBlock, Diag.src_mk, Diag.cospans_mk, ht, hd]
  rw [show walkEnd (ops sig n) (Diag.src d) ((Diag.cospans d).take i) = .ok (Diag.src x) from hsrc]
  simp [bind, Except.bind, pure, Except.pure]

/-- **set ∘ get**: replacing a block by itself changes nothing. -/
theorem replaceBlock_block {d b : Diag (n + 1)} {i len : Nat} (h : Diag.block sig d i len = .ok b) :
    Diag.replaceBlock d i len b = d := by
  simp only [Diag.block] at h
  obtain ⟨r, -, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [Diag.replaceBlock, Diag.cospans_mk]
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rfl

/-- **set ∘ set**: the second replacement wins. -/
theorem replaceBlock_replaceBlock {d x y : Diag (n + 1)} {i len : Nat} (hi : i ≤ (Diag.cospans d).length) :
    Diag.replaceBlock (Diag.replaceBlock d i len x) i (Diag.cospans x).length y = Diag.replaceBlock d i len y := by
  have hA : ((Diag.cospans d).take i).length = i := by simp [hi]
  have hAX : ((Diag.cospans d).take i ++ Diag.cospans x).length = i + (Diag.cospans x).length := by
    simp [hA]
  have h1 : ((Diag.cospans d).take i ++ Diag.cospans x ++ (Diag.cospans d).drop (i + len)).take i =
      (Diag.cospans d).take i := by
    rw [List.append_assoc]; exact List.take_left' hA
  have h2 : ((Diag.cospans d).take i ++ Diag.cospans x ++ (Diag.cospans d).drop (i + len)).drop
      (i + (Diag.cospans x).length) = (Diag.cospans d).drop (i + len) := List.drop_left' hAX
  simp only [Diag.replaceBlock, Diag.src_mk, Diag.cospans_mk, h1, h2]

/-- Splitting a successful walk at a concatenation. -/
theorem walkCheck_split {D R : Type} (o : LevelOps D R) (hf : FwdSound o) {i : Nat} {r : D}
    {a b : List (Cospan R)} (h : walkCheck o i r (a ++ b) = .ok ()) :
    walkCheck o i r a = .ok () ∧ ∃ r', walkEnd o r a = .ok r' ∧ walkCheck o (i + a.length) r' b = .ok () := by
  induction a generalizing i r with
  | nil => exact ⟨rfl, r, rfl, by simpa using h⟩
  | cons c a ih =>
    simp only [List.cons_append, walkCheck] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨q, hq, h⟩ := bind_ok.mp h
    obtain ⟨u, hu, h⟩ := bind_ok.mp h
    obtain ⟨s', hs', h⟩ := bind_ok.mp h
    rw [withCtx_ok] at hs hq hu hs'
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at h
    · simp only [hne, ite_false] at h
      obtain ⟨h1, r', h2, h3⟩ := ih h
      refine ⟨?_, r', ?_, ?_⟩
      · simp only [walkCheck, withCtx, hs, hq, hu, hs', bind, Except.bind, hne, ite_false]
        exact h1
      · simpa [walkEnd, hf _ _ _ hs, hq, bind, Except.bind] using h2
      · simpa [Nat.add_assoc, Nat.add_comm 1] using h3

/-- **Replacement with fixed interface preserves well-formedness and the target.** -/
theorem replaceBlock_ok {d x : Diag (n + 1)} {i len : Nat}
    (hd : Diag.check sig d = .ok ()) (hx : Diag.check sig x = .ok ())
    (hsrc : Diag.regSlice sig d i = .ok (Diag.src x)) (htgt : Diag.regSlice sig d (i + len) = Diag.tgt sig x) :
    Diag.check sig (Diag.replaceBlock d i len x) = .ok () ∧ Diag.tgt sig (Diag.replaceBlock d i len x) = Diag.tgt sig d := by
  have hf := fwdSound_ops sig n
  rw [Diag.check_succ] at hd hx
  obtain ⟨_, hds, hd⟩ := bind_ok.mp hd
  obtain ⟨_, -, hx⟩ := bind_ok.mp hx
  change walkCheck (ops sig n) 0 (Diag.src d) (Diag.cospans d) = .ok () at hd
  change walkCheck (ops sig n) 0 (Diag.src x) (Diag.cospans x) = .ok () at hx
  -- split `d`'s walk as `take i ++ (block ++ rest)`
  have hcs : (Diag.cospans d) = (Diag.cospans d).take i ++ (((Diag.cospans d).drop i).take len ++ (Diag.cospans d).drop (i + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hcs] at hd
  obtain ⟨hA, r₁, hr₁, hBC⟩ := walkCheck_split _ hf hd
  obtain ⟨-, r₂, hr₂, hC⟩ := walkCheck_split _ hf hBC
  have e₁ : r₁ = (Diag.src x) := by
    simp only [Diag.regSlice] at hsrc; rw [hr₁] at hsrc; cases hsrc; rfl
  subst e₁
  have hxt : Diag.tgt sig x = .ok r₂ := by
    rw [← htgt]
    simp only [Diag.regSlice]
    have : (Diag.cospans d).take (i + len) = (Diag.cospans d).take i ++ ((Diag.cospans d).drop i).take len := by
      rw [List.take_add]
    rw [this, walkEnd_append, hr₁]
    exact hr₂
  rw [Diag.tgt_eq_walkEnd] at hxt
  change walkEnd (ops sig n) (Diag.src x) (Diag.cospans x) = .ok r₂ at hxt
  refine ⟨?_, ?_⟩
  · rw [Diag.check_succ]
    change (Diag.check sig (Diag.src d) >>= fun _ => walkCheck (ops sig n) 0 (Diag.src d)
      ((Diag.cospans d).take i ++ Diag.cospans x ++ (Diag.cospans d).drop (i + len))) = _
    simp only [hds, bind, Except.bind]
    rw [List.append_assoc, walkCheck_append _ hf hA hr₁, walkCheck_append _ hf (walkCheck_index _ hx) hxt]
    exact walkCheck_index _ hC
  · obtain ⟨r₃, hr₃⟩ := walkEnd_of_walkCheck _ hf hC
    have hend : walkEnd (ops sig n) (Diag.src d) (Diag.cospans d) = .ok r₃ := by
      rw [hcs, walkEnd_append, hr₁]
      simp only [bind, Except.bind]
      rw [walkEnd_append, hr₂]
      exact hr₃
    rw [Diag.tgt_eq_walkEnd, Diag.tgt_eq_walkEnd]
    change walkEnd (ops sig n) (Diag.src d)
      ((Diag.cospans d).take i ++ Diag.cospans x ++ (Diag.cospans d).drop (i + len)) =
      walkEnd (ops sig n) (Diag.src d) (Diag.cospans d)
    rw [hend]
    rw [List.append_assoc, walkEnd_append, hr₁]
    simp only [bind, Except.bind]
    rw [walkEnd_append, hxt]
    exact hr₃

end Diagram.Internal
