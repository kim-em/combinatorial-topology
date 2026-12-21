module

public import Diagram.Internal.Eval.MergeCells

/-!
# Diagram.Internal.Eval.Resolve3Main — the resolution theorem in dimension 3 (PLAN §7.1 K1)

`StepsLand` (`Eval.ResolveTyped3`) is derived from the checker-level facts that remain open,
collected per segment in `SegFacts`. All the other conditions of `MCospOK` are proved:

* `back`, `back'`, `src'`: from the kind of the segment (a cone pair, or a pure contraction and
  its keep);
* `sorts`, `sorts'`: every disjoint merge cone sorts (`MergeG.sorts_of_disjoint`), and so does
  every keep (`keep_sorts`);
* `cells`: from the windows of the 3-cells (`MergeG.cells_of_window`), the canonical order being
  typed because the sort is (`sortK_ok`);
* `apply`: from the equal targets of a cone pair (`apply_of_target`), or the keep
  (`apply_keepB`, `apply_keepF`);
* `next`, `tgt`: the heights after the segment are typed, with the same final word
  (`next_of_cells`): the sort of the backward cone undone (`sortK_rev`) types its source heights
  on the word below the cone.

`SegFacts` holds what is left for one segment:

* `len`, `src`: the slice bookkeeping (the cone's source heights are the heights at its index);
* `pair`: the segment is a pair of readings with equal targets, or a pure contraction with its keep
  (from `ConeClassified` and the pairing of the legs by singular height, `pairCones`);
* `window`: each 3-cell's block of the word below the cone is the source word of its generator
  (from `checkCone`, matching the apex cone of the target with the letters of the slice).

`StepFacts` asks for `SegFacts` along the segments of every classified cospan, and that the
heights after the step code the next regular slice. `stepsLand_of_facts` proves `StepsLand` from
it, so:

* `Cell.resolve3H?_isSome_of_facts`: **every checked 3-cell whose code is classified, whose source
  resolves, and whose cospans have `StepFacts`, resolves**, on a presentation with `Tagged`,
  `Tagged3`, `Tagged3Bwd`;
* `eval3_wellDefined`: its value in every Gray model is well defined: it has exactly one
  resolution, so `evalCell3H` depends only on the cell.

`StepFacts` is proved for checked classified 3-codes in `Eval.PairBook` and `Eval.Resolve3Checked`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory

universe w₃ w₂ v u

variable {P : CheckedPres}

/-! ## The sort keeps a list typed, without a model -/

theorem insK_ok {a b : Nat} (x : KEv) : (L : List KEv) → (w : Word) → InsOK P x L →
    seqOK P a b w ((x :: L).map Prod.fst) → seqOK P a b w ((insK P x L).map Prod.fst)
  | [], _, _, h => h
  | y :: L, w, hI, h => by
    by_cases hxy : y.2 ≤ x.2
    · simpa [insK, hxy] using h
    · have h' : x.1.1 + tgtLen P x.1.2 ≤ y.1.1 ∧ InsOK P x L := hI.resolve_left hxy
      simp only [insK, hxy, ↓reduceIte, List.map_cons]
      rcases hst₁ : bd2 P .cell x.1.2 with _ | ⟨s₁, t₁⟩
      · obtain ⟨s, t, -, -, hst, -⟩ := h.1; rw [hst₁] at hst; cases hst
      rcases hst₂ : bd2 P .cell y.1.2 with _ | ⟨s₂, t₂⟩
      · obtain ⟨s, t, -, -, hst, -⟩ := h.2.1; rw [hst₂] at hst; cases hst
      have hk : x.1.1 + t₁.cospans.length ≤ y.1.1 := by rw [tgtLen_eq hst₁] at h'; exact h'.1
      have hsw := Gens2G.swapE_ok (k₁ := x.1.1) (i₁ := x.1.2) (k₂ := y.1.1) (i₂ := y.1.2) hst₁ hst₂ hk
        (L.map Prod.fst) (by simpa using h)
      have e : unshift P x.1 y.1 = (y.1.1 + s₁.cospans.length - t₁.cospans.length, y.1.2) := by
        simp [unshift, srcLen_eq hst₁, tgtLen_eq hst₁]
      rw [e]
      refine ⟨hsw.1, ?_⟩
      exact insK_ok x L _ h'.2 hsw.2

/-- **Under `SortOK` the sorted list is typed.** -/
theorem sortK_ok {a b : Nat} : (L : List KEv) → (w : Word) → SortOK P L →
    seqOK P a b w (L.map Prod.fst) → seqOK P a b w ((sortK P L).map Prod.fst)
  | [], _, _, h => h
  | x :: L, w, hS, h => insK_ok x (sortK P L) w hS.2 ⟨h.1, sortK_ok L _ hS.1 h.2⟩

/-- The canonical order of a cone that sorts is typed where its flat source order is. -/
theorem canon_ok {a b : Nat} {w : Word} {m : MergeG} {src : List (List Event)}
    (hsrc : m.src P = some src) (hm : m.Sorts P) (h : seqOK P a b w (flat src)) :
    seqOK P a b w (m.canon P) := by
  rw [← hm.2]
  exact sortK_ok _ w hm.1 (by rw [m.srcK_fst P hsrc]; exact h)

/-! ## The sort in reverse -/

theorem cut_left {α : Type} {k : Nat} {A R S D : List α}
    (hsplit : A ++ R = (A ++ R).take k ++ S ++ D) (hk : k + S.length ≤ A.length) :
    A = A.take k ++ S ++ A.drop (k + S.length) ∧ D = A.drop (k + S.length) ++ R := by
  have e1 : (A ++ R).take k = A.take k := List.take_append_of_le_length (by omega)
  have hlen : ((A ++ R).take k).length = k := by simp; omega
  have hd : (A ++ R).drop k = S ++ D := by
    conv_lhs => rw [hsplit]
    rw [List.append_assoc, List.drop_left' hlen]
  have hd' : (A ++ R).drop k = A.drop k ++ R := List.drop_append_of_le_length (by omega)
  have hS : (A.drop k).take S.length = S := by
    have := congrArg (List.take S.length) (hd'.symm.trans hd)
    rwa [List.take_append_of_le_length (by simp; omega), List.take_left' rfl] at this
  have hD : D = A.drop (k + S.length) ++ R := by
    have := congrArg (List.drop S.length) (hd'.symm.trans hd)
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_left' rfl, List.drop_drop] at this
    rw [← this, Nat.add_comm]
  refine ⟨?_, hD⟩
  conv_lhs => rw [← List.take_append_drop k A, ← List.take_append_drop S.length (A.drop k)]
  rw [hS, List.drop_drop, List.append_assoc]

/-- **Two consecutive disjoint events, the first right of the second**, cut out of their word:
`w` is `U s₁ M s₂ V`, with the first event on `s₂` and the second on `s₁`. -/
theorem swap_split_rev {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : k₁ + s₁.cospans.length ≤ k₂) (h : seqOK P a b w [(k₂, i₂), (k₁, i₁)]) :
    ∃ U M V x y z t, w = U ++ s₁.cospans ++ M ++ s₂.cospans ++ V ∧ k₁ = U.length ∧
      k₂ = U.length + s₁.cospans.length + M.length ∧ wEnd P a U = some x ∧
      s₁.src.gen.id = x ∧ wEnd P x s₁.cospans = some y ∧ wEnd P x t₁.cospans = some y ∧
      wEnd P y M = some z ∧ s₂.src.gen.id = z ∧ wEnd P z s₂.cospans = some t ∧
      wEnd P z t₂.cospans = some t ∧ wEnd P t V = some b := by
  obtain ⟨hw, hA⟩ := split_of_evOK h.1 hst₂
  obtain ⟨z, t, hz, hsz, hs₂, ht₂, hv⟩ := evOK_data h.1 hst₂
  have h2 := h.2.1
  rw [evApply_eq hst₂] at h2
  set A := w.take k₂
  set V := w.drop (k₂ + s₂.cospans.length)
  obtain ⟨hw', hk₁⟩ := split_of_evOK h2 hst₁
  obtain ⟨x, y, hx, hsx, hs₁, ht₁, hrest⟩ := evOK_data h2 hst₁
  have hAR : A ++ t₂.cospans ++ V = A ++ (t₂.cospans ++ V) := List.append_assoc _ _ _
  rw [hAR] at hw' hx hrest
  obtain ⟨hAs, hD⟩ := cut_left hw' (by omega)
  have e1 : (A ++ (t₂.cospans ++ V)).take k₁ = A.take k₁ := List.take_append_of_le_length (by omega)
  rw [e1] at hx
  set U := A.take k₁
  set M := A.drop (k₁ + s₁.cospans.length)
  have hM : wEnd P y M = some z := by
    rw [hAs, wEnd_append_of P _ (by rw [wEnd_append_of P _ hx]; exact hs₁)] at hz
    exact hz
  have hUl : U.length = k₁ := by simp [U]; omega
  refine ⟨U, M, V, x, y, z, t, ?_, hUl.symm, ?_, hx, hsx, hs₁, ht₁, hM, hsz, hs₂, ht₂, hv⟩
  · rw [hw, ← hAs]
  · have := congrArg List.length hAs
    simp only [List.length_append] at this
    omega

/-- Moving the left event of two consecutive disjoint events first keeps the list typed, with
the same final word. -/
theorem swapE_rev {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : k₁ + s₁.cospans.length ≤ k₂) (rest : List Event)
    (h : seqOK P a b w ((k₂, i₂) :: (k₁, i₁) :: rest)) :
    seqOK P a b w ((k₁, i₁) :: (k₂ + t₁.cospans.length - s₁.cospans.length, i₂) :: rest) ∧
      seqApply P w ((k₁, i₁) :: (k₂ + t₁.cospans.length - s₁.cospans.length, i₂) :: rest) =
        seqApply P w ((k₂, i₂) :: (k₁, i₁) :: rest) := by
  have h' : seqOK P a b w ([(k₂, i₂), (k₁, i₁)] ++ rest) := h
  obtain ⟨U, M, V, x, y, z, t, rfl, rfl, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ :=
    swap_split_rev hst₁ hst₂ hk ((seqOK_append P).mp h').1
  have e : U.length + s₁.cospans.length + M.length + t₁.cospans.length - s₁.cospans.length =
      U.length + t₁.cospans.length + M.length := by omega
  rw [e]
  have hq := Gens2.interchange_ok₁ hst₁ hst₂ hU hsx₁ hs₁ ht₁ hM hsx₂ hs₂ ht₂ hV
  have ht := Gens2.interchange_tgt (U := U) (M := M) (V := V) hst₁ hst₂
  change seqOK P a b _ ([_, _] ++ rest) ∧ seqApply P _ ([_, _] ++ rest) = seqApply P _ ([_, _] ++ rest)
  rw [seqApply_append, seqApply_append, ht]
  exact ⟨(seqOK_append P).mpr ⟨hq, ht ▸ ((seqOK_append P).mp h').2⟩, rfl⟩

/-- An insertion undone: if the list after the insertion is typed, so is the list before, with
the same final word. -/
theorem insK_rev {a b : Nat} (x : KEv) : (L : List KEv) → (w : Word) → InsOK P x L →
    seqOK P a b w ((insK P x L).map Prod.fst) →
    seqOK P a b w ((x :: L).map Prod.fst) ∧
      seqApply P w ((x :: L).map Prod.fst) = seqApply P w ((insK P x L).map Prod.fst)
  | [], _, _, h => ⟨h, rfl⟩
  | y :: L, w, hI, h => by
    by_cases hxy : y.2 ≤ x.2
    · have e : insK P x (y :: L) = x :: y :: L := by simp [insK, hxy]
      rw [e] at h ⊢
      exact ⟨h, rfl⟩
    · have h' : x.1.1 + tgtLen P x.1.2 ≤ y.1.1 ∧ InsOK P x L := hI.resolve_left hxy
      simp only [insK, hxy, ↓reduceIte, List.map_cons] at h ⊢
      obtain ⟨hy, hr⟩ := h
      obtain ⟨hr', he⟩ := insK_rev x L _ h'.2 (by simpa using hr)
      rcases hst₂ : bd2 P .cell y.1.2 with _ | ⟨s₂, t₂⟩
      · obtain ⟨s, t, -, -, hst, -⟩ := hy; simp [unshift] at hst; rw [hst₂] at hst; cases hst
      rcases hst₁ : bd2 P .cell x.1.2 with _ | ⟨s₁, t₁⟩
      · obtain ⟨s, t, -, -, hst, -⟩ := hr'.1; rw [hst₁] at hst; cases hst
      have hk : x.1.1 + t₁.cospans.length ≤ y.1.1 := by rw [tgtLen_eq hst₁] at h'; exact h'.1
      have e : unshift P x.1 y.1 = (y.1.1 + s₁.cospans.length - t₁.cospans.length, y.1.2) := by
        simp [unshift, srcLen_eq hst₁, tgtLen_eq hst₁]
      rw [e] at hy he hr' ⊢
      have hsw := swapE_rev (k₁ := x.1.1) (i₁ := x.1.2) (k₂ := y.1.1 + s₁.cospans.length -
        t₁.cospans.length) (i₂ := y.1.2) hst₁ hst₂ (by omega) (L.map Prod.fst)
        ⟨hy, by simpa using hr'⟩
      have e2 : y.1.1 + s₁.cospans.length - t₁.cospans.length + t₁.cospans.length -
          s₁.cospans.length = y.1.1 := by omega
      rw [e2] at hsw
      refine ⟨by simpa using hsw.1, ?_⟩
      have := hsw.2
      simp only [seqApply] at this he ⊢
      rw [this, ← he]
      rfl

/-- **The sort undone**: under `SortOK`, if the sorted list is typed, so is the list, with the
same final word. -/
theorem sortK_rev {a b : Nat} : (L : List KEv) → (w : Word) → SortOK P L →
    seqOK P a b w ((sortK P L).map Prod.fst) →
    seqOK P a b w (L.map Prod.fst) ∧
      seqApply P w (L.map Prod.fst) = seqApply P w ((sortK P L).map Prod.fst)
  | [], _, _, h => ⟨h, rfl⟩
  | x :: L, w, hS, h => by
    obtain ⟨h1, e1⟩ := insK_rev x (sortK P L) w hS.2 h
    obtain ⟨h2, e2⟩ := sortK_rev L _ hS.1 h1.2
    refine ⟨⟨h1.1, h2⟩, ?_⟩
    rw [show sortK P (x :: L) = insK P x (sortK P L) from rfl, ← e1]
    exact e2

/-- The flat source order of a cone that sorts is typed where its canonical order is, with the
same final word. -/
theorem canon_rev {a b : Nat} {w : Word} {m : MergeG} {src : List (List Event)}
    (hsrc : m.src P = some src) (hm : m.Sorts P) (h : seqOK P a b w (m.canon P)) :
    seqOK P a b w (flat src) ∧ seqApply P w (flat src) = seqApply P w (m.canon P) := by
  rw [← hm.2] at h ⊢
  rw [← m.srcK_fst P hsrc]
  exact sortK_rev _ w hm.1 h

/-! ## Keeps -/

theorem cellsAux_ev (k : Nat) : (l : List MItem) → cellsAux P k (l.map fun it => .ev it.off it.gen 0) = []
  | [] => rfl
  | _ :: l => by simp [cellsAux, cellsAux_ev (k + 1) l]

/-- A keep has no 3-cells. -/
theorem keep_cells (m : MergeG) (j : Nat) (b : Bool) : (m.keep j b).cells P = [] := by
  simp only [MergeG.cells, MergeG.keep, ← List.map_reverse]
  exact cellsAux_ev 0 _

theorem src_isSome_of_disjoint {m : MergeG} (h : m.Disjoint P) : (m.src P).isSome := by
  obtain ⟨ps, hps, -⟩ := h
  simp [MergeG.src, hps]

/-! ## Segments from the remaining facts -/

/-- The kind of a segment: two readings with equal targets, or a pure contraction with its keep
in the other leg. -/
def PairKind (P : CheckedPres) (m m' : MergeG) : Prop :=
  (∃ k k', m.cone P = some k ∧ m'.cone P = some k' ∧ k.body.target = k'.body.target ∧
      m.Disjoint P ∧ m'.Disjoint P ∧ m.back = false ∧ m'.back = true) ∨
    (∃ j, m' = m.keep j true ∧ m.Disjoint P ∧ m.gens = [] ∧ m.back = false) ∨
    (∃ j, m = m'.keep j false ∧ m'.Disjoint P ∧ m'.gens = [] ∧ m'.back = true)

/-- **The heights after a merge cospan are typed**, with the same final word, when both cones
sort and the 3-cells take the canonical order of `m` to that of `m'`: the sort of `m`, the
3-cells and the sort of `m'` undone keep the middle part typed and its final word. -/
theorem next_of_cells {a b : Nat} {w : Word} {hs : List (List Event)} {m m' : MergeG}
    {src' : List (List Event)} (hok : seqOK P a b w (flat hs))
    (hsrc : m.src P = some ((hs.drop m.j).take m.n)) (hm : m.Sorts P)
    (hsrc' : m'.src P = some src') (hm' : m'.Sorts P)
    (hc : seq3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P) (m.cells P))
    (ha : seq3Apply P (m.canon P) (m.cells P) = m'.canon P) :
    seqOK P a b w (flat (mNext P m m' hs)) ∧
      seqApply P w (flat (mNext P m m' hs)) = seqApply P w (flat hs) := by
  have hsp := (MCospOK.flat_split (hs := hs) (m := m)) ▸ hok
  obtain ⟨ok₁, hsp⟩ := (seqOK_append P).mp hsp
  obtain ⟨okX, ok₂⟩ := (seqOK_append P).mp hsp
  set W₀ := seqApply P w (flat (hs.take m.j))
  have hcan := canon_ok hsrc hm okX
  have e₀ := (canon_rev hsrc hm hcan).2
  have hcan' : seqOK P a b W₀ (m'.canon P) := ha ▸ hc.apply_ok hcan
  have e₁ : seqApply P W₀ (m'.canon P) = seqApply P W₀ (m.canon P) := ha ▸ hc.apply_tgt
  obtain ⟨okY, e₂⟩ := canon_rev hsrc' hm' hcan'
  have eY : seqApply P W₀ (flat src') = seqApply P W₀ (flat ((hs.drop m.j).take m.n)) := by
    rw [e₂, e₁, e₀]
  have hnext : flat (mNext P m m' hs) = flat (hs.take m.j) ++
      (flat src' ++ flat (hs.drop (m.j + m.n))) := by
    rw [MCospOK.flat_next (P := P) (hs := hs) (m := m) (m' := m'), hsrc']
    rfl
  rw [hnext, MCospOK.flat_split (hs := hs) (m := m)]
  refine ⟨(seqOK_append P).mpr ⟨ok₁, (seqOK_append P).mpr ⟨okY, eY ▸ ok₂⟩⟩, ?_⟩
  rw [seqApply_append, seqApply_append, seqApply_append, seqApply_append, eY]

/-- **The checker-level facts of a segment**, the open part of the one-cospan lemma. -/
structure SegFacts (P : CheckedPres) (a b : Nat) (w : Word) (hs : List (List Event))
    (m m' : MergeG) : Prop where
  len : m.j + m.n ≤ hs.length
  src : m.src P = some ((hs.drop m.j).take m.n)
  pair : PairKind P m m'
  window : m.Window (P := P) a (seqApply P w (flat (hs.take m.j)))

/-- **A segment with its facts is a typed merge cospan.** -/
theorem mCospOK_of_facts (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {a b : Nat} {w : Word} {hs : List (List Event)} {m m' : MergeG}
    (hok : seqOK P a b w (flat hs)) (hF : SegFacts P a b w hs m m') :
    MCospOK P a b w hs m m' := by
  have okX : seqOK P a b (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) :=
    ((seqOK_append P).mp ((seqOK_append P).mp ((MCospOK.flat_split (hs := hs) (m := m)) ▸ hok)).2).1
  have cellsOf : m.back = false → m.Disjoint P →
      seq3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P) (m.cells P) := fun hb hd =>
    MergeG.cells_of_window hb hd (canon_ok hF.src (MergeG.sorts_of_disjoint hd) okX) hF.window
  have fin : m.back = false → m'.back = true → (m'.src P).isSome → m.Sorts P → m'.Sorts P →
      seq3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P) (m.cells P) →
      seq3Apply P (m.canon P) (m.cells P) = m'.canon P → MCospOK P a b w hs m m' :=
    fun hb hb' hs' hm hm' hc ha => by
      obtain ⟨src', hsrc'⟩ := Option.isSome_iff_exists.mp hs'
      obtain ⟨hn, ht⟩ := next_of_cells hok hF.src hm hsrc' hm' hc ha
      exact ⟨hok, hb, hb', hF.len, hF.src, hs', hm, hm', hc, ha, hn, ht⟩
  rcases hF.pair with ⟨k, k', hk, hk', ht, hd, hd', hb, hb'⟩ | ⟨j, rfl, hd, hg, hb⟩ |
      ⟨j, rfl, hd', hg, hb'⟩
  · exact fin hb hb' (src_isSome_of_disjoint hd') (MergeG.sorts_of_disjoint hd)
      (MergeG.sorts_of_disjoint hd') (cellsOf hb hd) (apply_of_target hT hT3 hT3b hb hb' hk hk' ht)
  · obtain ⟨ps, hps, hdj⟩ := id hd
    exact fin hb rfl (keep_src hps hg j true) (MergeG.sorts_of_disjoint hd)
      (keep_sorts hps hdj.1 hg j true) (cellsOf hb hd) (apply_keepB hb hg j)
  · obtain ⟨ps, hps, hdj⟩ := hd'
    refine fin rfl hb' (src_isSome_of_disjoint ⟨ps, hps, hdj⟩) (keep_sorts hps hdj.1 hg j false)
      (MergeG.sorts_of_disjoint ⟨ps, hps, hdj⟩) ?_ (apply_keepF hb' hg j)
    rw [keep_cells]
    trivial

/-- The facts of segments, processed in order. -/
def SegsFacts (P : CheckedPres) (a b : Nat) (w : Word) :
    List (List Event) → List (MergeG × MergeG) → Prop
  | _, [] => True
  | hs, (m, m') :: r => SegFacts P a b w hs m m' ∧ SegsFacts P a b w (mNext P m m' hs) r

theorem segsOK_of_facts (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {a b : Nat}
    {w : Word} : {hs : List (List Event)} → {L : List (MergeG × MergeG)} →
    seqOK P a b w (flat hs) → SegsFacts P a b w hs L → SegsOK P a b w hs L
  | _, [], hok, _ => hok
  | _, (_, _) :: _, hok, ⟨h1, h2⟩ =>
    have h := mCospOK_of_facts hT hT3 hT3b hok h1
    ⟨h, segsOK_of_facts hT hT3 hT3b h.next h2⟩

/-- **The open part of the one-cospan lemma**: for every cospan read from heights coding the
regular slice below it, the facts of its segments hold, and the heights after it code the
regular slice above. -/
def StepFacts (P : CheckedPres) (d : Diag 3) (sl : List (Diag 2)) (a b : Nat) (w : Word) : Prop :=
  ∀ (j : Nat) (c : Cospan (Rew 2)) (hs : List (List Event)) (s : MStep),
    (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c →
    heightsCode P hs = some (sl.getD (2 * j) default).cospans → seqOK P a b w (flat hs) →
    decodeStep P c = some s →
    SegsFacts P a b w hs s.segs ∧
      heightsCode P (s.next P hs) = some (sl.getD (2 * (j + 1)) default).cospans

/-- **The one-cospan lemma from the facts of the segments.** -/
theorem stepsLand_of_facts (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {d : Diag 3}
    {sl : List (Diag 2)} {a b : Nat} {w : Word} (h : StepFacts P d sl a b w) :
    StepsLand P d sl a b w := fun j c hs s hc hcode hok hs' =>
  have h' := h j c hs s hc hcode hok hs'
  ⟨segsOK_of_facts hT hT3 hT3b hok h'.1, h'.2⟩

/-! ## The resolution theorem and evaluation in dimension 3 -/

/-- **The resolution theorem in dimension 3.** On a presentation with `Tagged`, `Tagged3` and
`Tagged3Bwd`, a checked 3-cell resolves if its code is classified (`ConeClassified`, K2's
`cone3_classify`), its source 2-diagram resolves (`hb`, `hE`, which the 2-dimensional theorem
gives for typed unit-free sources) and its cospans have the checker-level facts `StepFacts`. -/
theorem Cell.resolve3H?_isSome_of_facts (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P)
    {s t : Diag 2} (c : Cell P 3 s t) (hC : ConeClassified P c.code)
    {sl : List (Diag 2)} (hsl : c.code.slices P.sig = .ok sl) {b : Nat}
    (hb : wEnd P s.src.src.gen.id s.src.cospans = some b) {hs : List (List Event)}
    (hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans = some hs)
    (hF : StepFacts P c.code sl s.src.src.gen.id b s.src.cospans) :
    (Cell.resolve3H? c).isSome :=
  Cell.resolve3H?_isSome_of_typed hT hT3 hT3b c hC hsl hb hE (stepsLand_of_facts hT hT3 hT3b hF)

/-- **Evaluation of checked 3-cells is well defined in every Gray model.** Under the hypotheses
of the resolution theorem, a checked 3-cell has exactly one resolution, so its value
(`evalCell3H G r`, a 3-cell of the Gray model `G` between the values of the canonical event lists
of its source and target) depends only on the cell. -/
theorem eval3_wellDefined (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P)
    {s t : Diag 2} (c : Cell P 3 s t) (hC : ConeClassified P c.code)
    {sl : List (Diag 2)} (hsl : c.code.slices P.sig = .ok sl) {b : Nat}
    (hb : wEnd P s.src.src.gen.id s.src.cospans = some b) {hs : List (List Event)}
    (hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans = some hs)
    (hF : StepFacts P c.code sl s.src.src.gen.id b s.src.cospans) :
    ∃ r : Resolution3H c, ∀ r' : Resolution3H c, r' = r ∧
      ∀ {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B),
        HEq (evalCell3H G r') (evalCell3H G r) := by
  obtain ⟨r, -⟩ := Option.isSome_iff_exists.mp
    (Cell.resolve3H?_isSome_of_facts hT hT3 hT3b c hC hsl hb hE hF)
  exact ⟨r, fun r' => ⟨Resolution3H.ext_tagged hT r' r, fun G => evalCell3H_unique G hT r' r⟩⟩

end Diagram.Internal.Eval
