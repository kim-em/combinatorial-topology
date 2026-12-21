module

public import Diagram.Internal.Eval.MergeSplice4

/-!
# Diagram.Internal.Eval.MergeSplice5 — a cone whose active columns are items is a merge cone (K2)

`merge_of_segs`: let a cone have segment lists with `keep`s at the passive columns
(`ConeSegs`) and an item at each active column (`ColItem`). The merge cone of the items, left to
right, has the cone as its code and is disjoint.

* Each component of the cone is the splice of its column windows (`splice_cols1`,
  `splice_cols`), which are the items' local parts.
* Every source height carries an event: otherwise each of its column windows would be an
  identity, so the source cospan would be a weak unit.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- **A cone with an item at every active column is a disjoint merge cone.** -/
theorem merge_of_segs {act : Nat → Prop} {sA : List (Diag 1)} {idx : Nat}
    {body : ConeBody (Rew 1)} {NC : Nat} {fsT fsTB : List (Seg Rew0)}
    {fsR fsW fsF fsB : Nat → List (Seg Rew0)}
    (hS : ConeSegs act sA idx body NC fsT fsTB fsR fsW fsF fsB)
    (hl2 : body.reg.length = body.source.length + 1)
    (hl1 : body.sing.length = body.source.length)
    (hUF : ∀ k < body.source.length, body.source.getD k ⟨Rew.id 1, Rew.id 1⟩ ≠ ⟨[], []⟩)
    {d : Diag 3} {j t : Nat} {b : Bool}
    (hit : ∀ v, act v → ∃ it, ColItem P d j t b sA idx body v it) :
    ∃ m : MergeG, m.back = b ∧ m.cone P = some ⟨idx, body⟩ ∧ m.Disjoint P ∧
      (m.gens ≠ [] → ∃ D v g, decD P.sig 3 d = some D ∧
        labD P.sig 3 D [.singular j, .singular t, .singular v] = some g ∧ 3 ≤ g.gen.dim) := by
  classical
  have hit2 : ∀ v, ∃ it : MItem, act v → ColItem P d j t b sA idx body v it := fun v => by
    by_cases h : act v
    · obtain ⟨it, hi⟩ := hit v h; exact ⟨it, fun _ => hi⟩
    · exact ⟨.ev 0 0 0, fun h' => absurd h' h⟩
  choose itemOf hitem using hit2
  have hp2 : ∀ v, ∃ p : MPiece, act v → (itemOf v).piece P b = some p := fun v => by
    by_cases h : act v
    · obtain ⟨p, hp, -⟩ := colItem_facts hS (hitem v h); exact ⟨p, fun _ => hp⟩
    · exact ⟨⟨0, ⟨[], ⟨Rew.id 1, Rew.id 1⟩, [], []⟩, [], [], []⟩, fun h' => absurd h' h⟩
  choose pieceOf hpiece using hp2
  have hpe : ∀ v (hv : act v) {p : MPiece}, (itemOf v).piece P b = some p → pieceOf v = p :=
    fun v hv p hp => Option.some.inj ((hpiece v hv).symm.trans hp)
  set n := body.source.length with hn
  set vs := (List.range NC).filter (fun v => decide (act v)) with hvs
  have hmem : ∀ v ∈ vs, v < NC ∧ act v := fun v hv => by
    simpa [hvs, List.mem_filter, List.mem_range] using hv
  set ps := vs.map pieceOf with hps'
  set m : MergeG := ⟨idx, n, b, vs.map itemOf⟩ with hm
  have hps : m.pieces P = some ps := mapM_map_some (fun v hv => hpiece v (hmem v hv).2)
  -- the components are splices of the items' parts
  have eSing : ∀ k < n, (singOf P ps k : List (Cone Rew0)) = body.sing.getD k (Rew.id 1) := by
    intro k hk
    have := splice_cols1 act NC fsT (fsW k) (hS.lW k hk)
      (fun v hv ha => ⟨hS.pT v hv ha, hS.pW k hk v hv ha⟩)
      (fun v => ((pieceOf v).off, (pieceOf v).S, (pieceOf v).singPart P k)) (fun v hv ha => by
        obtain ⟨p, hp, h1, h2, -, -, -, -, h6, -⟩ := colItem_facts hS (hitem v ha)
        rw [hpe v ha hp]
        exact ⟨h1, h2, (h6 k hk).1.symm, (h6 k hk).2.1.symm⟩)
    show (splice 0 0 ((vs.map pieceOf).map _) : List (Cone Rew0)) = _
    rw [List.map_map]
    exact this.trans (conesOf_segsOf (hS.hW k hk))
  have eReg : ∀ k ≤ n, (regOf P ps k : List (Cone Rew0)) = body.reg.getD k (Rew.id 1) := by
    intro k hk
    have := splice_cols1 act NC fsT (fsR k) (hS.lR k hk)
      (fun v hv ha => ⟨hS.pT v hv ha, hS.pR k hk v hv ha⟩)
      (fun v => ((pieceOf v).off, (pieceOf v).S, (pieceOf v).regPart P k)) (fun v hv ha => by
        obtain ⟨p, hp, h1, h2, -, -, -, h5, -⟩ := colItem_facts hS (hitem v ha)
        rw [hpe v ha hp]
        exact ⟨h1, h2, (h5 k hk).1.symm, (h5 k hk).2.symm⟩)
    show (splice 0 0 ((vs.map pieceOf).map _) : List (Cone Rew0)) = _
    rw [List.map_map]
    exact this.trans (conesOf_segsOf (hS.hR k hk))
  have eTF : (splice 0 0 (ps.map fun p => (p.off, p.S, p.S, p.body.target.fwd)) :
      List (Cone Rew0)) = body.target.fwd := by
    have := splice_cols1 act NC fsT fsT hS.lT (fun v hv ha => ⟨hS.pT v hv ha, hS.pT v hv ha⟩)
      (fun v => ((pieceOf v).off, (pieceOf v).S, (pieceOf v).S, (pieceOf v).body.target.fwd))
      (fun v hv ha => by
        obtain ⟨p, hp, h1, h2, h3, -⟩ := colItem_facts hS (hitem v ha)
        rw [hpe v ha hp]
        exact ⟨h1, h2, h2, h3.symm⟩)
    rw [hps', List.map_map]
    exact this.trans (conesOf_segsOf hS.hT)
  have eTB : (splice 0 0 (ps.map fun p => (p.off, p.S, p.T P, p.body.target.bwd)) :
      List (Cone Rew0)) = body.target.bwd := by
    have := splice_cols1 act NC fsT fsTB hS.lTB (fun v hv ha => ⟨hS.pT v hv ha, hS.pTB v hv ha⟩)
      (fun v => ((pieceOf v).off, (pieceOf v).S, (pieceOf v).T P, (pieceOf v).body.target.bwd))
      (fun v hv ha => by
        obtain ⟨p, hp, h1, h2, -, h4, h5, -⟩ := colItem_facts hS (hitem v ha)
        rw [hpe v ha hp]
        exact ⟨h1, h2, h4.symm, h5.symm⟩)
    rw [hps', List.map_map]
    exact this.trans (conesOf_segsOf hS.hTB)
  have eSF : ∀ k < n, (splice 0 0 (ps.map fun p =>
      (p.off, p.S, p.regLen P (p.stage k), (p.locCode P k).fwd)) : List (Cone Rew0)) =
      (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd := by
    intro k hk
    have := splice_cols act NC fsT (fsW k) (fsF k) (hS.lW k hk)
      ((hS.wW k hk).trans (hS.lF k hk).symm)
      (fun v hv ha => ⟨hS.pT v hv ha, hS.pW k hk v hv ha, hS.pF k hk v hv ha⟩)
      (fun v => ((pieceOf v).off, (pieceOf v).S, (pieceOf v).regLen P ((pieceOf v).stage k),
        ((pieceOf v).locCode P k).fwd)) (fun v hv ha => by
        obtain ⟨p, hp, h1, h2, -, -, -, -, h6, -⟩ := colItem_facts hS (hitem v ha)
        rw [hpe v ha hp]
        exact ⟨h1, h2, (h6 k hk).2.2.1.symm, (h6 k hk).2.2.2.1.symm⟩)
    rw [hps', List.map_map]
    exact this.trans (conesOf_segsOf (hS.hF k hk))
  have eSB : ∀ k < n, (splice 0 0 (ps.map fun p =>
      (p.off, p.S, p.regLen P (p.stage (k + 1)), (p.locCode P k).bwd)) : List (Cone Rew0)) =
      (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd := by
    intro k hk
    have := splice_cols act NC fsT (fsW k) (fsB k) (hS.lW k hk)
      ((hS.wW k hk).trans (hS.lB k hk).symm)
      (fun v hv ha => ⟨hS.pT v hv ha, hS.pW k hk v hv ha, hS.pB k hk v hv ha⟩)
      (fun v => ((pieceOf v).off, (pieceOf v).S, (pieceOf v).regLen P ((pieceOf v).stage (k + 1)),
        ((pieceOf v).locCode P k).bwd)) (fun v hv ha => by
        obtain ⟨p, hp, h1, h2, -, -, -, -, h6, -⟩ := colItem_facts hS (hitem v ha)
        rw [hpe v ha hp]
        exact ⟨h1, h2, (h6 k hk).2.2.2.2.1.symm, (h6 k hk).2.2.2.2.2.symm⟩)
    rw [hps', List.map_map]
    exact this.trans (conesOf_segsOf (hS.hB k hk))
  -- every source height carries an event
  have hcover : ∀ k < n, ∃ p ∈ ps, k ∈ p.hts := by
    intro k hk
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hid : ∀ p ∈ ps, p.locCode P k = ⟨Rew.id 1, Rew.id 1⟩ := fun p hp =>
      locCode_of_not_mem (hno p hp)
    have h1 := eSF k hk
    have h2 := eSB k hk
    rw [splice_ids 0 0 _ (fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      show (p.locCode P k).fwd = Rew.id 1
      rw [hid p hp])] at h1
    rw [splice_ids 0 0 _ (fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      show (p.locCode P k).bwd = Rew.id 1
      rw [hid p hp])] at h2
    apply hUF k hk
    rw [show body.source.getD k ⟨Rew.id 1, Rew.id 1⟩ =
      ⟨(body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd,
        (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd⟩ from rfl, ← h1, ← h2]
    rfl
  -- disjointness
  have hdis : m.DisjointOf ps := by
    refine ⟨?_, fun p hp => ?_, hcover⟩
    · rw [hps', List.pairwise_map]
      refine ((List.pairwise_lt_range (n := NC)).filter _).imp_of_mem (fun {v w} hv hw hvw => ?_)
      obtain ⟨hvN, hva⟩ := hmem v hv
      obtain ⟨hwN, hwa⟩ := hmem w hw
      obtain ⟨p, hp, h1, h2, -⟩ := colItem_facts hS (hitem v hva)
      obtain ⟨q, hq, h1', -⟩ := colItem_facts hS (hitem w hwa)
      rw [hpe v hva hp, hpe w hwa hq, h1, h2, h1', ← segStart_succ']
      exact segStart_mono fsT hvw
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨-, hva⟩ := hmem v hv
      obtain ⟨p, hp', -, -, -, -, -, -, -, h8, h9, h10, -⟩ := colItem_facts hS (hitem v hva)
      rw [hpe v hva hp']
      exact ⟨h8, h9, h10⟩
  -- the source heights
  have hheights : heightsCode P (m.srcOf P ps) = some body.source := by
    show ((List.range n).map fun k => heightAt P k 0 0 ps).mapM (heightCode P) = _
    rw [mapM_map_some (g := fun k => body.source.getD k ⟨Rew.id 1, Rew.id 1⟩) (fun k hk => by
      have hk' : k < n := List.mem_range.mp hk
      rw [MergeG.heightCode_heightAt hps hdis k]
      have e1 := eSF k hk'
      have e2 := eSB k hk'
      congr 1
      exact (congrArg₂ Cospan.mk e1 e2).trans rfl)]
    congr 1
    apply List.ext_getElem (by simp [hn])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  refine ⟨m, rfl, ?_, ⟨ps, hps, hdis⟩, ?_⟩
  · rw [MergeG.cone, hps]
    dsimp only
    rw [MergeG.bodyOf, hheights]
    simp only [Option.map_some]
    have hT : targetOf P ps = body.target := by
      show (⟨_, _⟩ : Cospan (Rew 1)) = _
      exact (congrArg₂ Cospan.mk eTF eTB).trans rfl
    have hR : (List.range (n + 1)).map (regOf P ps) = body.reg := by
      apply List.ext_getElem (by simp [hl2, hn])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have := eReg i (by simp at h1; omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact this
    have hSg : (List.range n).map (singOf P ps) = body.sing := by
      apply List.ext_getElem (by simp [hl1, hn])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have := eSing i (by simp at h1; omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact this
    rw [hT, hR, hSg]
  · intro hg
    have : ∃ it ∈ vs.map itemOf, ∃ o g hts, it = MItem.cell o g hts := by
      by_contra hno
      simp only [not_exists, not_and] at hno
      apply hg
      apply List.filterMap_eq_nil_iff.mpr
      intro it hit'
      rcases it with ⟨o, i, h⟩ | ⟨o, g, hts⟩
      · rfl
      · exact absurd rfl (hno _ hit' o g hts)
    obtain ⟨it, hit', o, g, hts, rfl⟩ := this
    obtain ⟨v, hv, hve⟩ := List.mem_map.mp hit'
    obtain ⟨-, hva⟩ := hmem v hv
    obtain ⟨p, -, -, -, -, -, -, -, -, -, -, -, hcell⟩ := colItem_facts hS (hitem v hva)
    obtain ⟨D, gl, h1, h2, h3⟩ := hcell o g hts hve
    exact ⟨D, v, gl, h1, h2, h3⟩

end Diagram.Typing
