module

public import FCT.Tangle.SaddleDistance

/-!
# Planar saddles of chord pairs and face adjacency (Wei's thesis Lemma 6.17)

The move graph of `FCT.Tangle.SaddleDistance` joins two non-crossing matchings when one re-pairs
two chords of the other (`Matching.rejoin`).  Wei's move graph instead applies the **planar
saddle** of a chord pair (W `Saddle/Face.saddle`): of the two re-pairings of the chords
`{i, f i}`, `{j, f j}` it takes the one that does not cross.  This file shows that the two move
relations agree, and that the face adjacency W records for each move is implied.

* `Matching.ChordPair f`, `Matching.saddle f p` (W `ChordPair`, `saddle`): a pair of distinct chords
  named by their lower endpoints, and its planar re-pairing.
* `Matching.exists_saddle_eq_rejoin`: a non-crossing re-pairing of a non-crossing matching is the
  planar saddle of a chord pair; the other re-pairing crosses.
* `moveGraph_eq_saddleGraph`: the move graph is W's graph of planar saddles (W
  `Saddle/Distance.moveGraph`), so `dist_saddleGraph` is W's `saddle_distance`.
* `Matching.FaceAdj f p` (W `FaceAdj`): some open boundary arc from an endpoint of one chord to an
  endpoint of the other misses the four endpoints and is a union of chords.
  `Matching.faceAdj_of_nonCrossing_saddle` (W `faceAdj_of_nonCrossing_saddle`): a non-crossing
  saddle is face-adjacent.  So face adjacency is no extra condition on a move, and
  `greedy_band_moves_saddle` is W's `TransferThesis/BandMoves.greedy_band_moves` (statements only).

Row GE21 of `docs/ReferenceResults.md`.
-/

@[expose] public section

namespace FCT.Saddle

namespace Matching

variable {n : ℕ}

/-! ### Crossings on values -/

lemma crosses_of_lt {m : ℕ} {a b c d : Fin m} (h₁ : a < c) (h₂ : c < b) (h₃ : b < d) :
    Crosses a b c d := by
  simp only [Crosses, Btw, ne_eq, ← Fin.val_inj, Fin.lt_def] at *
  omega

lemma btw_iff_of_not_crosses {m : ℕ} {a b c d : Fin m} (h : ¬ Crosses a b c d) (h₁ : c ≠ a)
    (h₂ : c ≠ b) (h₃ : d ≠ a) (h₄ : d ≠ b) : Btw a b c ↔ Btw a b d := by
  unfold Crosses at h; tauto

/-! ### Symmetries of re-pairings -/

lemma rejoin_toFun (f : Matching n) {a b : Fin (2 * n)} (h₁ : b ≠ a) (h₂ : b ≠ f a)
    (x : Fin (2 * n)) : rejoin f a b h₁ h₂ x = if x = a then b else if x = b then a
      else if x = f a then f b else if x = f b then f a else f x := rfl

/-- A re-pairing depends only on the two new chords `{a, b}` and `{f a, f b}`. -/
lemma rejoin_eq_rejoin (f : Matching n) {a b a' b' : Fin (2 * n)} (h₁ : b ≠ a) (h₂ : b ≠ f a)
    (h₁' : b' ≠ a') (h₂' : b' ≠ f a')
    (h : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) ∨ (a' = f a ∧ b' = f b) ∨ (a' = f b ∧ b' = f a)) :
    rejoin f a b h₁ h₂ = rejoin f a' b' h₁' h₂' := by
  have := f.invol a; have := f.invol b; have := f.injective.ne h₁; have := f.injective.ne h₂
  have := f.no_fix a; have := f.no_fix b
  ext x
  rw [rejoin_toFun, rejoin_toFun]
  have := f.invol x; have := f.no_fix x
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> grind

/-- Re-pairing back: `f` is a re-pairing of any of its re-pairings. -/
lemma rejoin_rejoin (f : Matching n) {a b : Fin (2 * n)} (h₁ : b ≠ a) (h₂ : b ≠ f a)
    (h₁' : f a ≠ a) (h₂' : f a ≠ rejoin f a b h₁ h₂ a) :
    rejoin (rejoin f a b h₁ h₂) a (f a) h₁' h₂' = f := by
  have := f.invol a; have := f.invol b; have := f.injective.ne h₁; have := f.injective.ne h₂
  have := f.no_fix a; have := f.no_fix b
  ext x
  simp only [rejoin_toFun]
  have := f.invol x; have := f.no_fix x
  split_ifs <;> grind

/-! ### Chord pairs and planar saddles -/

/-- A pair of distinct chords of `f`, named by their lower endpoints `i < j` (W `ChordPair`). -/
def ChordPair (f : Matching n) : Type :=
  {p : Fin (2 * n) × Fin (2 * n) // p.1 < f p.1 ∧ p.2 < f p.2 ∧ p.1 < p.2}

namespace ChordPair

variable {f : Matching n} (p : ChordPair f)

/-- The lower endpoint of the first chord. -/
def i : Fin (2 * n) := p.val.1

/-- The lower endpoint of the second chord. -/
def j : Fin (2 * n) := p.val.2

lemma i_lt : p.i < f p.i := p.2.1
lemma j_lt : p.j < f p.j := p.2.2.1
lemma i_lt_j : p.i < p.j := p.2.2.2

lemma j_ne_i : p.j ≠ p.i := p.i_lt_j.ne'

lemma j_ne_apply_i : p.j ≠ f p.i := fun h => by
  have e : f p.j = p.i := by rw [h, apply_apply]
  have := p.j_lt
  rw [e] at this
  exact lt_asymm this p.i_lt_j

lemma apply_j_ne_i : f p.j ≠ p.i := fun h => (p.i_lt_j.trans p.j_lt).ne' h

lemma apply_j_ne_apply_i : f p.j ≠ f p.i := f.injective.ne p.j_ne_i

/-- The four endpoints of the two chords. -/
def ends : Finset (Fin (2 * n)) := {p.i, f p.i, p.j, f p.j}

end ChordPair

/-- **The planar saddle** of a chord pair (W `saddle`).  Side by side (`f i < j`) the chords
become `{i, f j}`, `{f i, j}`; nested they become `{i, j}`, `{f i, f j}`. -/
def saddle (f : Matching n) (p : ChordPair f) : Matching n :=
  if f p.i < p.j then rejoin f p.i (f p.j) p.apply_j_ne_i p.apply_j_ne_apply_i
  else rejoin f p.i p.j p.j_ne_i p.j_ne_apply_i

/-- A re-pairing `a – b` of a non-crossing matching from the least of the four endpoints `a` is the
planar saddle, or it crosses. -/
lemma exists_saddle_of_min {f : Matching n} (hf : NonCrossing f) {a b : Fin (2 * n)}
    (h₁ : b ≠ a) (h₂ : b ≠ f a) (ha : a < f a) (hb : a < b) (hfb : a < f b)
    (h : NonCrossing (rejoin f a b h₁ h₂)) : ∃ p : ChordPair f, saddle f p = rejoin f a b h₁ h₂ := by
  have hfa := rejoin_apply_fa f h₁ h₂
  have haa := rejoin_apply_a f h₁ h₂
  rcases lt_or_gt_of_ne (f.apply_ne b).symm with hbb | hbb
  · refine ⟨⟨(a, b), ha, hbb, hb⟩, ?_⟩
    unfold saddle
    split_ifs with hs
    · have h' := h a (f a)
      rw [haa, hfa] at h'
      exact absurd (crosses_of_lt (a := a) (b := b) ha hs hbb) h'
    · rfl
  · refine ⟨⟨(a, f b), ha, by rwa [apply_apply], hfb⟩, ?_⟩
    unfold saddle
    split_ifs with hs
    · exact rejoin_eq_rejoin f _ _ _ _ (Or.inl ⟨rfl, (apply_apply f b).symm⟩)
    · have hne : f a ≠ f b := f.injective.ne (Ne.symm h₁)
      have hlt : f b < f a := lt_of_le_of_ne (not_lt.mp hs) hne.symm
      have key := btw_iff_of_not_crosses (hf a b) h₁ h₂
        (fun e => h₂ (by rw [← e, apply_apply])) (f.injective.ne h₁)
      have hba : b < f a := by
        simp only [Btw, Fin.lt_def] at key hb hfb hlt hbb ha ⊢
        omega
      have h' := h a (f a)
      rw [haa, hfa] at h'
      exact absurd ((crosses_swap_right).mpr (crosses_of_lt hfb hbb hba)) h'

/-- **A non-crossing re-pairing is a planar saddle**: if re-pairing two chords of a non-crossing
matching gives a non-crossing matching, it is the planar saddle of the chord pair. -/
theorem exists_saddle_eq_rejoin {f : Matching n} (hf : NonCrossing f) {a b : Fin (2 * n)}
    (h₁ : b ≠ a) (h₂ : b ≠ f a) (h : NonCrossing (rejoin f a b h₁ h₂)) :
    ∃ p : ChordPair f, saddle f p = rejoin f a b h₁ h₂ := by
  have := f.invol a; have := f.invol b; have hfb := f.injective.ne h₁
  have hfa := f.injective.ne h₂
  have := f.no_fix a; have := f.no_fix b
  have h₃ : f b ≠ a := fun e => h₂ (by rw [← e, apply_apply])
  have hv : ∀ u v : Fin (2 * n), u ≠ v → u.val ≠ v.val := fun u v h => Fin.val_injective.ne h
  have := hv _ _ (f.apply_ne a); have := hv _ _ (f.apply_ne b); have := hv _ _ h₁
  have := hv _ _ h₂; have := hv _ _ h₃; have := hv _ _ hfb
  -- the least of the four endpoints
  have hmin : (a < f a ∧ a < b ∧ a < f b) ∨ (f a < a ∧ f a < b ∧ f a < f b) ∨
      (b < f b ∧ b < a ∧ b < f a) ∨ (f b < b ∧ f b < f a ∧ f b < a) := by
    simp only [Fin.lt_def]; omega
  rcases hmin with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
  · exact exists_saddle_of_min hf h₁ h₂ x1 x2 x3 h
  · have e := rejoin_eq_rejoin f h₁ h₂ (a' := f a) (b' := f b) hfb (by rwa [apply_apply])
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [e] at h ⊢
    exact exists_saddle_of_min hf _ _ (by rwa [apply_apply]) x3 (by rwa [apply_apply]) h
  · have e := rejoin_eq_rejoin f h₁ h₂ (a' := b) (b' := a) (Ne.symm h₁) (Ne.symm h₃)
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [e] at h ⊢
    exact exists_saddle_of_min hf _ _ x1 x2 x3 h
  · have e := rejoin_eq_rejoin f h₁ h₂ (a' := f b) (b' := f a) (Ne.symm hfb)
      (by rw [apply_apply]; exact Ne.symm h₂) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    rw [e] at h ⊢
    exact exists_saddle_of_min hf _ _ (by rwa [apply_apply]) x2 (by rwa [apply_apply]) h

/-! ### Face adjacency -/

/-- The open boundary arc strictly between `x` and `y`. -/
def arcInner (x y : Fin (2 * n)) : Finset (Fin (2 * n)) := Finset.univ.filter (Btw x y)

/-- The open boundary arc from `max x y` round through the ends of `Fin (2 * n)` to `min x y`. -/
def arcOuter (x y : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun k => k.val < min x.val y.val ∨ max x.val y.val < k.val

/-- `A` is a union of chords of `f`. -/
def MClosed (f : Matching n) (A : Finset (Fin (2 * n))) : Prop := ∀ k ∈ A, f k ∈ A

/-- An arc missing the endpoints `E` which is a union of chords. -/
def GoodArc (f : Matching n) (E A : Finset (Fin (2 * n))) : Prop := Disjoint A E ∧ MClosed f A

/-- **Face adjacency** (W `FaceAdj`): some open boundary arc from an endpoint of one chord to an
endpoint of the other misses the four endpoints and is a union of chords, so the two chords bound
a common face of the disc. -/
def FaceAdj (f : Matching n) (p : ChordPair f) : Prop :=
  ∃ x ∈ ({p.i, f p.i} : Finset (Fin (2 * n))), ∃ y ∈ ({p.j, f p.j} : Finset (Fin (2 * n))),
    GoodArc f p.ends (arcInner x y) ∨ GoodArc f p.ends (arcOuter x y)

/-- The inner arc of a chord of a non-crossing matching `f'` which `f` and `f'` agree on inside the
chord is a union of chords of `f`. -/
lemma goodArc_of_chord {f f' : Matching n} (hf' : NonCrossing f') (p : ChordPair f)
    {x y : Fin (2 * n)} (hxy : f' x = y) (hE : ∀ k, Btw x y k → k ∉ p.ends)
    (hag : ∀ k, Btw x y k → f' k = f k) : GoodArc f p.ends (arcInner x y) := by
  refine ⟨Finset.disjoint_left.mpr fun k hk => hE k (Finset.mem_filter.mp hk).2, fun k hk => ?_⟩
  have hk := (Finset.mem_filter.mp hk).2
  have h := hf' x k
  rw [hxy, hag k hk] at h
  obtain ⟨h1, h2⟩ := ne_of_btw hk
  have h3 : f k ≠ x := fun e => by
    have := congrArg f' e; rw [hxy, ← hag k hk, f'.apply_apply] at this; exact h2 this
  have h4 : f k ≠ y := fun e => by
    have := congrArg f' e; rw [← hxy, f'.apply_apply, ← hag k hk, f'.apply_apply] at this
    exact h1 this
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (btw_iff_of_not_crosses h h1 h2 h3 h4).mp hk⟩

/-- **A non-crossing saddle is face-adjacent** (W `faceAdj_of_nonCrossing_saddle`).  Side by side,
the arc between `f i` and `j` works; nested, the arc between `i` and `j`. -/
theorem faceAdj_of_nonCrossing_saddle {f : Matching n} (p : ChordPair f)
    (h : NonCrossing (saddle f p)) : FaceAdj f p := by
  have hi := p.i_lt; have hj := p.j_lt; have hij := p.i_lt_j
  have hji := p.j_ne_apply_i
  have hE : ∀ k, k ∈ p.ends ↔ k = p.i ∨ k = f p.i ∨ k = p.j ∨ k = f p.j := fun k => by
    simp [ChordPair.ends]
  unfold saddle at h
  split_ifs at h with hs
  · refine ⟨f p.i, by simp, p.j, by simp, Or.inl (goodArc_of_chord h p ?_ ?_ ?_)⟩
    · rw [rejoin_apply_fa, apply_apply]
    · intro k hk
      rw [hE]
      simp only [Btw, Fin.lt_def, ← Fin.val_inj] at hk hi hj hij hs ⊢
      omega
    · intro k hk
      have hk' : ¬ (k = p.i ∨ k = f p.i ∨ k = p.j ∨ k = f p.j) := by
        simp only [Btw, Fin.lt_def, ← Fin.val_inj] at hk hi hj hij hs ⊢
        omega
      simp only [not_or] at hk'
      obtain ⟨e1, e2, e3, e4⟩ := hk'
      rw [rejoin_apply_of_ne _ _ _ e1 e4 e2 (by rwa [apply_apply])]
  · have hs' : p.j < f p.i := lt_of_le_of_ne (not_lt.mp hs) hji
    refine ⟨p.i, by simp, p.j, by simp, Or.inl (goodArc_of_chord h p ?_ ?_ ?_)⟩
    · rw [rejoin_apply_a]
    · intro k hk
      rw [hE]
      simp only [Btw, Fin.lt_def, ← Fin.val_inj] at hk hi hj hij hs' ⊢
      omega
    · intro k hk
      have hk' : ¬ (k = p.i ∨ k = f p.i ∨ k = p.j ∨ k = f p.j) := by
        simp only [Btw, Fin.lt_def, ← Fin.val_inj] at hk hi hj hij hs' ⊢
        omega
      simp only [not_or] at hk'
      obtain ⟨e1, e2, e3, e4⟩ := hk'
      rw [rejoin_apply_of_ne _ _ _ e1 e3 e2 e4]

end Matching

/-! ### The move graph is the graph of planar saddles -/

open Matching

variable {n : ℕ}

/-- **W's move graph** (W `Saddle/Distance.moveGraph`): non-crossing matchings, adjacent when one
is a planar saddle of the other. -/
def saddleGraph (n : ℕ) : SimpleGraph (NCMatching n) :=
  SimpleGraph.fromRel fun f f' => ∃ p : ChordPair f.val, saddle f.val p = f'.val

lemma rel_iff_saddle (f f' : NCMatching n) :
    (∃ a b h₁ h₂, f'.val = rejoin f.val a b h₁ h₂) ↔ ∃ p : ChordPair f.val, saddle f.val p = f'.val := by
  constructor
  · rintro ⟨a, b, h₁, h₂, e⟩
    obtain ⟨p, hp⟩ := exists_saddle_eq_rejoin f.2 h₁ h₂ (e ▸ f'.2)
    exact ⟨p, hp.trans e.symm⟩
  · rintro ⟨p, hp⟩
    unfold saddle at hp
    split_ifs at hp
    · exact ⟨_, _, _, _, hp.symm⟩
    · exact ⟨_, _, _, _, hp.symm⟩

/-- **The two move graphs agree**: re-pairing two chords into a non-crossing matching is a planar
saddle of a chord pair, and conversely. -/
theorem moveGraph_eq_saddleGraph (n : ℕ) : moveGraph n = saddleGraph n := by
  ext f f'
  simp only [moveGraph, saddleGraph, SimpleGraph.fromRel_adj, rel_iff_saddle]

/-- An edge of the move graph is a planar saddle from either end. -/
lemma exists_saddle_of_adj {f f' : NCMatching n} (h : (moveGraph n).Adj f f') :
    ∃ p : ChordPair f.val, saddle f.val p = f'.val := by
  rcases h.2 with h | ⟨a, b, h₁, h₂, e⟩
  · exact (rel_iff_saddle f f').mp h
  · refine (rel_iff_saddle f f').mp ⟨a, f'.val a, (f'.val.apply_ne a),
      by rw [e, rejoin_apply_a]; exact Ne.symm h₂, ?_⟩
    simp only [e]
    exact (rejoin_rejoin _ _ _ _ _).symm

/-- **The greedy band moves** in W's form (W `TransferThesis/BandMoves.greedy_band_moves`): each of
the `n - c f g` moves is the planar saddle of a face-adjacent chord pair. -/
theorem greedy_band_moves_saddle (f g : NCMatching n) :
    ∃ s : Fin (n - c f.val g.val + 1) → NCMatching n, s 0 = f ∧ s (Fin.last _) = g ∧
      ∀ k : Fin (n - c f.val g.val), ∃ p : ChordPair (s k.castSucc).val,
        FaceAdj (s k.castSucc).val p ∧ saddle (s k.castSucc).val p = (s k.succ).val ∧
          c (s k.succ).val g.val = c (s k.castSucc).val g.val + 1 := by
  obtain ⟨s, h0, hl, hs⟩ := greedy_band_moves f g
  refine ⟨s, h0, hl, fun k => ?_⟩
  obtain ⟨p, hp⟩ := exists_saddle_of_adj (hs k).1
  exact ⟨p, faceAdj_of_nonCrossing_saddle p (hp ▸ (s k.succ).2), hp, (hs k).2⟩

/-- **The saddle distance** in W's form (W `Saddle/Distance.saddle_distance`). -/
theorem dist_saddleGraph (f g : NCMatching n) : (saddleGraph n).dist f g = n - c f.val g.val := by
  rw [← moveGraph_eq_saddleGraph, dist_moveGraph]

end FCT.Saddle
