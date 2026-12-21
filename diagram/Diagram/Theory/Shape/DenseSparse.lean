module

public import Diagram.Core.Code
public import Diagram.Theory.Shape.Level
public import Mathlib.Data.List.OfFn

/-!
# Diagram.Theory.Shape.DenseSparse — the one-level dense/sparse decode theorem

A sparse rewrite (homotopy-rs style) is a list of cones with source indices; its
dense form gives every target singular height a cone body, with identity bodies
on the unmentioned source cospans.  We prove, for one level and arbitrary
payload type `R`:

* **sparse → dense → sparse** is the identity on canonical sparse rewrites
  (cones in range and order, no identity cones): `denseToSparse_sparseToDense`;
* **dense → sparse → dense** is the identity on the *representable* dense
  rewrites (bodies cover the domain, identity bodies carry the canonical regular
  witnesses): `sparseToDense_denseToSparse`;
* the singular map of a dense rewrite is a **monotone map** `Fin k → Fin m`
  (`denseMap`, `denseMap_mono`) whose fibres are the cone blocks
  (`count_bodiesMap`), and whose Wraith dual is the list of block boundaries
  (`regDual_denseMap`);
* conversely every monotone map is the singular map of the dense form of any
  bodies with matching widths (`bodiesMap_eq_ofFn`), so nothing is lost by
  representing singular maps by cones.

The segment layer (`Diagram.Core.Seg`) is the intermediate: `conesOf_segsOf` and
`segsOf_conesOf` are its two round trips.
-/

@[expose] public section

namespace Diagram.Theory.Shape

open Diagram.Core

variable {R : Type}

theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Segments ↔ cones -/

theorem conesOf_replicate_keep_append (pos n : ℕ) (t : List (Seg R)) :
    conesOf pos (List.replicate n .keep ++ t) = conesOf (pos + n) t := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, conesOf, ih]
    congr 1; omega

theorem conesOf_segsOf {pos k : ℕ} {cs : List (Cone R)} {s : List (Seg R)}
    (h : segsOf pos k cs = some s) : conesOf pos s = cs := by
  induction cs generalizing pos s with
  | nil =>
    simp only [segsOf] at h
    split at h
    · cases h
      have := conesOf_replicate_keep_append (R := R) pos (k - pos) []
      simpa [conesOf] using this
    · cases h
  | cons c cs ih =>
    simp only [segsOf] at h
    split at h
    · rename_i hc
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
      have e : pos + (c.index - pos) = c.index := by omega
      rw [conesOf_replicate_keep_append, conesOf, e, ih hs']
    · cases h

theorem segsOf_width {pos k : ℕ} {cs : List (Cone R)} {s : List (Seg R)}
    (h : segsOf pos k cs = some s) : pos + segsWidth s = k := by
  have hrep : ∀ (n : ℕ) (t : List (Seg R)),
      segsWidth (List.replicate n .keep ++ t) = n + segsWidth t := by
    intro n t
    induction n with
    | zero => simp
    | succ n ih => simp only [List.replicate_succ, List.cons_append, segsWidth, Seg.width, ih]; omega
  induction cs generalizing pos s with
  | nil =>
    simp only [segsOf] at h
    split at h
    · cases h
      have := hrep (k - pos) []
      simp only [List.append_nil, segsWidth] at this
      omega
    · cases h
  | cons c cs ih =>
    simp only [segsOf] at h
    split at h
    · rename_i hc
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih hs'
      rw [hrep, segsWidth, Seg.width]
      omega
    · cases h

theorem le_index_of_mem_conesOf {p : ℕ} {s : List (Seg R)} {c : Cone R}
    (h : c ∈ conesOf p s) : p ≤ c.index := by
  induction s generalizing p with
  | nil => simp [conesOf] at h
  | cons x s ih =>
    cases x with
    | keep =>
      have := ih (p := p + 1) h
      omega
    | cone b =>
      simp only [conesOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact le_refl _
      · have := ih h; omega

theorem segsOf_shift {pos k : ℕ} {cs : List (Cone R)} (hk : pos < k)
    (hc : ∀ c ∈ cs, pos < c.index) :
    segsOf pos k cs = (segsOf (pos + 1) k cs).map (Seg.keep :: ·) := by
  cases cs with
  | nil =>
    simp only [segsOf]
    rw [ite_of_pos (by omega), ite_of_pos (by omega)]
    simp only [Option.map_some]
    congr 1
    rw [← List.replicate_succ]
    congr 1; omega
  | cons c cs =>
    have h1 := hc c (by simp)
    simp only [segsOf]
    by_cases h : c.index + c.body.source.length ≤ k
    · rw [ite_of_pos ⟨by omega, h⟩, ite_of_pos ⟨by omega, h⟩, Option.map_map]
      congr 1
      funext t
      simp only [Function.comp]
      rw [← List.cons_append, ← List.replicate_succ]
      congr 2; omega
    · rw [ite_of_neg (by omega), ite_of_neg (by omega)]
      rfl

theorem segsOf_conesOf (pos : ℕ) (s : List (Seg R)) :
    segsOf pos (pos + segsWidth s) (conesOf pos s) = some s := by
  induction s generalizing pos with
  | nil => simp [segsOf, conesOf, segsWidth]
  | cons x s ih =>
    cases x with
    | keep =>
      simp only [conesOf, segsWidth, Seg.width]
      rw [segsOf_shift (by omega) (fun c hc => by have := le_index_of_mem_conesOf hc; omega)]
      have := ih (pos + 1)
      rw [show pos + (1 + segsWidth s) = pos + 1 + segsWidth s by omega, this]
      rfl
    | cone b =>
      simp only [conesOf, segsWidth, Seg.width, segsOf]
      rw [ite_of_pos ⟨le_refl _, by omega⟩]
      rw [show pos + (b.source.length + segsWidth s) = pos + b.source.length + segsWidth s by omega,
        ih]
      simp

/-! ## Segments ↔ dense bodies -/

variable [DecidableEq R] (idR : R)

theorem isIdBody_idBody (c : Cospan R) : isIdBody idR (idBody idR c) = true := by
  simp [isIdBody, idBody]

theorem compress_expand (dom : List (Cospan R)) (s : List (Seg R))
    (hw : segsWidth s ≤ dom.length) (hs : ∀ b, Seg.cone b ∈ s → isIdBody idR b = false) :
    compressBodies idR (expandSegs idR dom s) = s := by
  induction s generalizing dom with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | keep =>
      cases dom with
      | nil => simp [segsWidth, Seg.width] at hw
      | cons c dom =>
        simp only [expandSegs, compressBodies, List.map_cons, isIdBody_idBody, ite_true]
        congr 1
        exact ih dom (by simp [segsWidth, Seg.width] at hw; omega)
          (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    | cone b =>
      simp only [expandSegs, compressBodies, List.map_cons]
      rw [ite_of_neg (by simp [hs b (by simp)])]
      congr 1
      exact ih _ (by simp [segsWidth, Seg.width] at hw ⊢; omega)
        (fun b hb => hs b (List.mem_cons_of_mem _ hb))

/-- The representable dense rewrites: identity bodies carry the canonical
regular witnesses (which a checked cone has whenever `id ≫ g = g`). -/
def Representable (bs : List (ConeBody R)) : Prop :=
  ∀ b ∈ bs, isIdBody idR b = true → b.reg = [b.target.fwd, b.target.bwd]

theorem expand_compress (bs : List (ConeBody R)) (hr : Representable idR bs) :
    expandSegs idR (bs.flatMap ConeBody.source) (compressBodies idR bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have ih' := ih (fun b' hb' => hr b' (List.mem_cons_of_mem _ hb'))
    simp only [compressBodies, List.map_cons, List.flatMap_cons] at ih' ⊢
    by_cases hb : isIdBody idR b = true
    · rw [ite_of_pos hb]
      have hreg := hr b (by simp) hb
      simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨hsrc, hsing⟩ := hb
      rw [hsrc, List.singleton_append, expandSegs, ih']
      congr 1
      rcases b with ⟨src, tgt, reg, sing⟩
      simp only at hsrc hsing hreg
      subst hsrc hsing hreg
      rfl
    · rw [ite_of_neg hb, expandSegs, List.drop_left, ih']

theorem segsWidth_compress (bs : List (ConeBody R)) :
    segsWidth (compressBodies idR bs) = (bs.flatMap ConeBody.source).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [compressBodies, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [segsWidth, ih]
    split
    · rename_i hb
      simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hb
      simp [Seg.width, hb.1]
    · rfl

/-! ## The two round trips -/

/-- **Sparse → dense → sparse is lossless** on canonical sparse rewrites. -/
theorem denseToSparse_sparseToDense {dom : List (Cospan R)} {cs : List (Cone R)}
    {bs : List (ConeBody R)} (h : sparseToDense idR dom cs = some bs)
    (hcanon : ∀ c ∈ cs, isIdBody idR c.body = false) : denseToSparse idR bs = cs := by
  unfold sparseToDense at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hcs := conesOf_segsOf hs
  have hw := segsOf_width hs
  unfold denseToSparse
  rw [compress_expand idR dom s (by omega), hcs]
  intro b hb
  -- every cone segment of `s` is the body of a cone of `cs`
  have key : ∀ (p : ℕ) (s : List (Seg R)), Seg.cone b ∈ s → ∃ c ∈ conesOf p s, c.body = b := by
    intro p s hb
    induction s generalizing p with
    | nil => cases hb
    | cons x s ih =>
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨⟨p, b⟩, by simp [conesOf], rfl⟩
      · cases x with
        | keep => exact ih (p + 1) hb'
        | cone b' =>
          obtain ⟨c, hc, rfl⟩ := ih (p + b'.source.length) hb'
          exact ⟨c, by simp [conesOf, hc], rfl⟩
  obtain ⟨c, hc, rfl⟩ := key 0 s hb
  rw [hcs] at hc
  exact hcanon c hc

/-- **Dense → sparse → dense is lossless** on representable dense rewrites
covering the domain. -/
theorem sparseToDense_denseToSparse {dom : List (Cospan R)} {bs : List (ConeBody R)}
    (hcov : bs.flatMap ConeBody.source = dom) (hr : Representable idR bs) :
    sparseToDense idR dom (denseToSparse idR bs) = some bs := by
  subst hcov
  unfold sparseToDense denseToSparse
  have := segsOf_conesOf (R := R) 0 (compressBodies idR bs)
  rw [segsWidth_compress, Nat.zero_add] at this
  rw [this, Option.map_some, expand_compress idR bs hr]

/-! ## The singular map is monotone; its dual is the regular map -/

/-- Fibre-size form of the dense singular map. -/
def sizesMap (t : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => List.replicate c t ++ sizesMap (t + 1) cs

omit [DecidableEq R] in
theorem bodiesMap_eq_sizesMap (t : ℕ) (bs : List (ConeBody R)) :
    bodiesMap t bs = sizesMap t (bs.map fun b => b.source.length) := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => simp [bodiesMap, sizesMap, ih]

theorem length_sizesMap (t : ℕ) (cs : List ℕ) : (sizesMap t cs).length = cs.sum := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih => simp [sizesMap, ih]

theorem mem_sizesMap {t x : ℕ} {cs : List ℕ} (h : x ∈ sizesMap t cs) : t ≤ x ∧ x < t + cs.length := by
  induction cs generalizing t with
  | nil => simp [sizesMap] at h
  | cons c cs ih =>
    simp only [sizesMap, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | h
    · simp
    · have := ih h; simp only [List.length_cons]; omega

theorem pairwise_sizesMap (t : ℕ) (cs : List ℕ) : (sizesMap t cs).Pairwise (· ≤ ·) := by
  induction cs generalizing t with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    simp only [sizesMap]
    refine List.pairwise_append.mpr ⟨?_, ih (t + 1), ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr (le_refl _))
    · intro a ha b hb
      rw [(List.mem_replicate.mp ha).2]
      exact le_of_lt (mem_sizesMap hb).1

/-- Number of source heights strictly below target regular height `t + i`. -/
theorem countP_sizesMap (t i : ℕ) (cs : List ℕ) :
    (sizesMap t cs).countP (fun x => decide (x < t + i)) = ((cs.take i).sum) := by
  induction cs generalizing t i with
  | nil => simp [sizesMap]
  | cons c cs ih =>
    simp only [sizesMap, List.countP_append]
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.take_zero, List.sum_nil]
      rw [List.countP_eq_zero.mpr (by intro a ha; simp [(List.mem_replicate.mp ha).2]),
        List.countP_eq_zero.mpr (by intro a ha; have := (mem_sizesMap ha).1; simp; omega)]
      rfl
    | succ i =>
      rw [List.countP_eq_length.mpr (by intro a ha; simp [(List.mem_replicate.mp ha).2]),
        List.length_replicate, show t + (i + 1) = (t + 1) + i by omega, ih]
      simp

theorem count_sizesMap (t i : ℕ) (cs : List ℕ) (hi : i < cs.length) :
    (sizesMap t cs).count (t + i) = cs[i] := by
  induction cs generalizing t i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [sizesMap, List.count_append]
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [List.count_replicate_self, List.count_eq_zero.mpr
        (fun h => by have := (mem_sizesMap h).1; omega)]
      simp
    | succ i =>
      rw [List.count_eq_zero.mpr (fun h => by have := (List.mem_replicate.mp h).2; omega),
        show t + (i + 1) = (t + 1) + i by omega, ih (t + 1) i (by simpa using hi)]
      simp

omit [DecidableEq R] in
theorem length_bodiesMap (bs : List (ConeBody R)) :
    (bodiesMap 0 bs).length = (bs.flatMap ConeBody.source).length := by
  rw [bodiesMap_eq_sizesMap, length_sizesMap]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

/-- The dense singular map `Fin k → Fin m` of a dense rewrite. -/
def denseMap (bs : List (ConeBody R)) :
    Fin (bs.flatMap ConeBody.source).length → Fin bs.length := fun j =>
  ⟨(bodiesMap 0 bs)[j.val]'(by rw [length_bodiesMap]; exact j.isLt), by
    have := mem_sizesMap (t := 0) (cs := bs.map fun b => b.source.length)
      (x := (bodiesMap 0 bs)[j.val]'(by rw [length_bodiesMap]; exact j.isLt))
      (by rw [← bodiesMap_eq_sizesMap]; exact List.getElem_mem _)
    simpa using this.2⟩

omit [DecidableEq R] in
theorem ofFn_denseMap (bs : List (ConeBody R)) :
    List.ofFn (fun j => (denseMap bs j).val) = bodiesMap 0 bs := by
  apply List.ext_getElem
  · simp [length_bodiesMap]
  · intro n h₁ h₂; simp [denseMap]

omit [DecidableEq R] in
/-- The decoded singular map is monotone. -/
theorem denseMap_mono (bs : List (ConeBody R)) : Monotone (denseMap bs) := by
  intro a b hab
  have hp := pairwise_sizesMap 0 (bs.map fun b => b.source.length)
  rw [← bodiesMap_eq_sizesMap] at hp
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · show (bodiesMap 0 bs)[a.val]'_ ≤ (bodiesMap 0 bs)[b.val]'_
    exact List.pairwise_iff_getElem.mp hp _ _ _ _ hlt

omit [DecidableEq R] in
/-- The fibre of target height `i` is exactly the source block of body `i`. -/
theorem count_bodiesMap (bs : List (ConeBody R)) (i : ℕ) (hi : i < bs.length) :
    (bodiesMap 0 bs).count i = bs[i].source.length := by
  rw [bodiesMap_eq_sizesMap]
  have := count_sizesMap 0 i (bs.map fun b => b.source.length) (by simpa using hi)
  simpa using this

omit [DecidableEq R] in
/-- The Wraith dual of the decoded singular map sends target regular height `i`
to the source regular height where block `i` starts: the regular map recorded by
the cone indices. -/
theorem regDual_denseMap (bs : List (ConeBody R)) (i : Fin (bs.length + 1)) :
    (regDual (denseMap bs) i).val = ((bs.take i).flatMap ConeBody.source).length := by
  simp only [regDual]
  have e : (List.ofFn (denseMap bs)).countP (fun j => decide (j.val < i.val)) =
      (List.ofFn (fun j => (denseMap bs j).val)).countP (fun x => decide (x < i.val)) := by
    have h2 : (List.ofFn fun j => (denseMap bs j).val) = (List.ofFn (denseMap bs)).map Fin.val := by
      rw [List.map_ofFn]; rfl
    rw [h2, List.countP_map]; rfl
  rw [e, ofFn_denseMap, bodiesMap_eq_sizesMap]
  have := countP_sizesMap 0 i (bs.map fun b => b.source.length)
  simp only [Nat.zero_add] at this
  rw [this, ← List.map_take]
  generalize bs.take i = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

/-! ## Completeness: every monotone map is a dense singular map -/

theorem eq_replicate_append_filter {t : ℕ} {L : List ℕ} (hs : L.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ L, t ≤ x) : L = List.replicate (L.count t) t ++ L.filter (fun x => x ≠ t) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hs' := hs.of_cons
    have ih' := ih hs' (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    by_cases hx : x = t
    · subst hx
      rw [List.count_cons_self, List.replicate_succ, List.filter_cons_of_neg (by simp),
        List.cons_append, ← ih']
    · have hxt : t < x := lt_of_le_of_ne (hb x (by simp)) (Ne.symm hx)
      have hL : ∀ y ∈ L, t < y := fun y hy => lt_of_lt_of_le hxt (List.rel_of_pairwise_cons hs hy)
      rw [List.count_eq_zero.mpr (by
            intro h; rcases List.mem_cons.mp h with h | h
            · exact hx h.symm
            · exact absurd (hL t h) (lt_irrefl _)),
        List.filter_eq_self.mpr (by
          intro y hy; rcases List.mem_cons.mp hy with rfl | hy
          · simpa using hx
          · simpa using (hL y hy).ne')]
      rfl

/-- A sorted list with entries in `[t, t+m)` is the fibre-size map of its counts. -/
theorem sizesMap_counts (m : ℕ) : ∀ (t : ℕ) (L : List ℕ), L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, t ≤ x ∧ x < t + m) →
    sizesMap t ((List.range m).map fun i => L.count (t + i)) = L := by
  induction m with
  | zero =>
    intro t L _ hb
    cases L with
    | nil => rfl
    | cons x L => have := hb x (by simp); omega
  | succ m ih =>
    intro t L hs hb
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sizesMap]
    have hsplit := eq_replicate_append_filter hs (fun x hx => (hb x hx).1)
    have hcount : ∀ i, L.count (t + (i + 1)) = (L.filter fun x => x ≠ t).count ((t + 1) + i) := by
      intro i
      rw [List.count_filter (by simp only [ne_eq, decide_eq_true_eq]; omega)]
      congr 1; omega
    have e : ((List.range m).map ((fun i => L.count (t + i)) ∘ Nat.succ)) =
        (List.range m).map (fun i => (L.filter fun x => x ≠ t).count ((t + 1) + i)) := by
      apply List.map_congr_left
      intro i _
      exact hcount i
    rw [e, ih (t + 1) _ (hs.filter _) (by
      intro x hx
      obtain ⟨hxL, hxt⟩ := List.mem_filter.mp hx
      have := hb x hxL
      simp only [ne_eq, decide_eq_true_eq] at hxt
      omega), Nat.add_zero]
    exact hsplit.symm

omit [DecidableEq R] in
/-- **Completeness.** For a monotone `f : Fin k → Fin m` and any bodies whose
widths are the fibre sizes of `f`, the decoded singular map is `f`. -/
theorem bodiesMap_eq_ofFn {k m : ℕ} (f : Fin k → Fin m) (hf : Monotone f)
    (bs : List (ConeBody R))
    (hw : bs.map (fun b => b.source.length) =
      (List.range m).map fun i => (List.ofFn fun j => (f j).val).count i) :
    bodiesMap 0 bs = List.ofFn fun j => (f j).val := by
  rw [bodiesMap_eq_sizesMap, hw]
  have := sizesMap_counts m 0 (List.ofFn fun j => (f j).val)
    (List.pairwise_ofFn.mpr (fun i j hij => hf (le_of_lt hij)))
    (by intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; simp)
  simpa using this

end Diagram.Theory.Shape
