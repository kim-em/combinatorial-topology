module

public import Diagram.Internal.Eval.ResolveTyped3
public import Diagram.Internal.Eval.MergeSort

/-!
# Diagram.Internal.Eval.StepsLand — toward the one-cospan lemma (PLAN §7.1 K1)

The parts of `StepsLand` (`Eval.ResolveTyped3`) that hold for any segment of a classified cospan.

* `items_strip_of_target`: two merge cones whose codes have the same target have the same items
  up to source heights (`MItem.strip`). The target reads as the items' generators at their
  offsets (`readHeight_splice`), and the kind of an item is the dimension of its generator.
* `apply_of_target`, `apply_keepB`, `apply_keepF`: the `apply` condition of `MCospOK` for a
  cone pair with equal targets, and for a pure contraction with its keep in either leg.
* `readMergeG_back`, `readMergeG_index`: a reading is in its leg, at the index of its cone.
* `keep_pieces`, `keep_sorts`, `keep_src`: the keep of a pure contraction has local cones, and
  its sort is valid.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

variable {P : CheckedPres}

/-- Items of the same offset and generator, each with a local cone, agree up to heights. -/
theorem MItem.strip_eq {b b' : Bool} {it it' : MItem} {p p' : MPiece}
    (h : it.piece P b = some p) (h' : it'.piece P b' = some p')
    (ho : it.off = it'.off) (hg : it.gen = it'.gen) : it.strip = it'.strip := by
  rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩ <;> rcases it' with ⟨o', i', hh'⟩ | ⟨o', g', hts'⟩ <;>
    simp only [MItem.off, MItem.gen] at ho hg <;> subst ho hg
  · rfl
  · simp only [MItem.piece] at h h'
    split at h
    · rename_i c s t hc hst
      rw [atom3_none_of_atom2 hc] at h'
      cases h'
    · cases h
  · simp only [MItem.piece] at h h'
    split at h'
    · rename_i c s t hc hst
      rw [atom3_none_of_atom2 hc] at h
      cases h
    · cases h'
  · rfl

theorem strip_of_mapM {b b' : Bool} : (l l' : List MItem) → (ps ps' : List MPiece) →
    l.mapM (MItem.piece P b) = some ps → l'.mapM (MItem.piece P b') = some ps' →
    l.map (fun it => (it.off, it.gen)) = l'.map (fun it => (it.off, it.gen)) →
    l.map MItem.strip = l'.map MItem.strip
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | it :: l, it' :: l', ps, ps', h, h', he => by
    obtain ⟨p, r, hp, hr, -⟩ := mapM_cons_some h
    obtain ⟨p', r', hp', hr', -⟩ := mapM_cons_some h'
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he ⊢
    exact ⟨MItem.strip_eq hp hp' he.1.1 he.1.2, strip_of_mapM l l' r r' hr hr' he.2⟩

theorem items_read (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {m : MergeG}
    {k : Cone (Rew 1)} (hm : m.cone P = some k) :
    ∃ ps, m.pieces P = some ps ∧
      (show List (Cone Rew0) from k.body.target.fwd).mapM readCone =
        some (m.items.map fun it => (it.off, it.gen)) := by
  simp only [MergeG.cone] at hm
  split at hm
  · rename_i ps hps
    obtain ⟨bd, hbd, rfl⟩ := Option.map_eq_some_iff.mp hm
    simp only [MergeG.bodyOf] at hbd
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hbd
    exact ⟨ps, hps, readHeight_splice hT hT3 hT3b m.items ps hps 0⟩
  · cases hm

/-- **Merge cones with the same target have the same items up to heights.** -/
theorem items_strip_of_target (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P)
    {m m' : MergeG} {k k' : Cone (Rew 1)} (hm : m.cone P = some k) (hm' : m'.cone P = some k')
    (ht : k.body.target = k'.body.target) : m.items.map MItem.strip = m'.items.map MItem.strip := by
  obtain ⟨ps, hps, hr⟩ := items_read hT hT3 hT3b hm
  obtain ⟨ps', hps', hr'⟩ := items_read hT hT3 hT3b hm'
  rw [ht, hr'] at hr
  exact strip_of_mapM m.items m'.items ps ps' hps hps' (Option.some.inj hr).symm

/-- **The `apply` condition for a cone pair with equal targets.** -/
theorem apply_of_target (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P)
    {m m' : MergeG} {k k' : Cone (Rew 1)} (hb : m.back = false) (hb' : m'.back = true)
    (hm : m.cone P = some k) (hm' : m'.cone P = some k') (ht : k.body.target = k'.body.target) :
    seq3Apply P (m.canon P) (m.cells P) = m'.canon P :=
  seq3Apply_partner P hb hb' (items_strip_of_target hT hT3 hT3b hm hm' ht)

/-- The `apply` condition for a forward pure contraction and its backward keep. -/
theorem apply_keepB {m : MergeG} (hb : m.back = false) (hg : m.gens = []) (j : Nat) :
    seq3Apply P (m.canon P) (m.cells P) = (m.keep j true).canon P :=
  seq3Apply_partner P hb rfl (keep_strip hg j true)

/-- The `apply` condition for a backward pure contraction and its forward keep. -/
theorem apply_keepF {m' : MergeG} (hb' : m'.back = true) (hg : m'.gens = []) (j : Nat) :
    seq3Apply P ((m'.keep j false).canon P) ((m'.keep j false).cells P) = m'.canon P :=
  seq3Apply_partner P rfl hb' (keep_strip hg j false).symm

/-! ## Readings and keeps -/

theorem readMergeG_mem {b : Bool} {k : Cone (Rew 1)} {m : MergeG} (h : readMergeG P b k = some m) :
    m.back = b ∧ m.j = k.index ∧ m.n = k.body.source.length := by
  have hm := List.mem_of_find?_eq_some h
  simp only [mcands] at hm
  split at hm
  · obtain ⟨items, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl, rfl, rfl⟩
  · simp at hm

/-- A reading is in its leg. -/
theorem readMergeG_back {b : Bool} {k : Cone (Rew 1)} {m : MergeG}
    (h : readMergeG P b k = some m) : m.back = b := (readMergeG_mem h).1

/-- A reading is at the index of its cone, with one source height per source cospan. -/
theorem readMergeG_index {b : Bool} {k : Cone (Rew 1)} {m : MergeG}
    (h : readMergeG P b k = some m) : m.j = k.index ∧ m.n = k.body.source.length :=
  (readMergeG_mem h).2

/-- The items of a pure contraction, as passive events on one height, have local cones in any
leg, with the same blocks. -/
theorem keep_pieces {b b' : Bool} : (items : List MItem) → (ps : List MPiece) →
    items.mapM (MItem.piece P b) = some ps →
    items.filterMap (fun | .cell o g _ => some (o, g) | .ev .. => none) = [] →
    ∃ ps', (items.map fun it => MItem.ev it.off it.gen 0).mapM (MItem.piece P b') = some ps' ∧
      ps'.map (fun p => (p.off, p.S)) = ps.map (fun p => (p.off, p.S)) ∧
      ∀ p ∈ ps', p.hts = [0] ∧ p.lh.length = 1
  | [], ps, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, by simp⟩
  | .cell .. :: _, _, _, hg => by simp at hg
  | .ev o i hh :: items, ps, h, hg => by
    obtain ⟨p, r, hp, hr, rfl⟩ := mapM_cons_some h
    simp only [List.filterMap_cons] at hg
    obtain ⟨r', hr', hrs, hr0⟩ := keep_pieces (b' := b') items r hr hg
    simp only [MItem.piece] at hp
    split at hp
    · rename_i c s t hc hst
      obtain rfl := Option.some.inj hp
      refine ⟨⟨o, { source := [c], target := c, reg := [c.fwd, c.bwd], sing := [Rew.id 1] },
        s.cospans, [[(0, i)]], [0]⟩ :: r', ?_, ?_, ?_⟩
      · rw [List.map_cons, List.mapM_cons, hr']
        simp [MItem.piece, MItem.off, MItem.gen, hc, hst]
      · simp only [List.map_cons, hrs]; rfl
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨rfl, rfl⟩
        · exact hr0 q hq
    · cases hp

/-- **The keep of a pure contraction sorts.** -/
theorem keep_sorts {m : MergeG} {ps : List MPiece} (hps : m.pieces P = some ps)
    (hd : ps.Pairwise (fun p q => p.off + p.S ≤ q.off)) (hg : m.gens = []) (j : Nat) (b : Bool) :
    (m.keep j b).Sorts P := by
  obtain ⟨ps', hps', hrs, h0⟩ := keep_pieces (b' := b) m.items ps hps hg
  refine MergeG.sorts_of_pieces (ps := ps') hps' ?_ fun p hp => ?_
  · have : (ps'.map fun p => (p.off, p.S)).Pairwise (fun x y => x.1 + x.2 ≤ y.1) := by
      rw [hrs, List.pairwise_map]; exact hd
    exact List.pairwise_map.mp this
  · obtain ⟨h1, h2⟩ := h0 p hp
    simp [h1, h2, MergeG.keep]

/-- The keep of a pure contraction has source heights. -/
theorem keep_src {m : MergeG} {ps : List MPiece} (hps : m.pieces P = some ps) (hg : m.gens = [])
    (j : Nat) (b : Bool) : ((m.keep j b).src P).isSome := by
  obtain ⟨ps', hps', -, -⟩ := keep_pieces (b' := b) m.items ps hps hg
  simp [MergeG.src, MergeG.pieces, MergeG.keep, hps']

end Diagram.Internal.Eval
