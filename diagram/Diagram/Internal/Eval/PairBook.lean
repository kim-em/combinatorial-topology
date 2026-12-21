module

public import Diagram.Internal.Eval.Resolve3Main

/-!
# Diagram.Internal.Eval.PairBook — the segments of a checked cospan (PLAN §7.1 K1)

TODO doc
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-! ## Splicing past a gap -/

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

section Gap

variable {D R : Type} (o : LevelOps D R)

theorem spliceFwd_cons_inv : ∀ (cones : List (Cone R)) (pos : Nat) (x : Cospan R)
    (cs out : List (Cospan R)), (∀ c ∈ cones, pos < c.index) →
    spliceFwd o pos cones (x :: cs) = .ok out →
    ∃ out', spliceFwd o (pos + 1) cones cs = .ok out' ∧ out = x :: out'
  | [], pos, x, cs, out, _, h => by
    simp only [spliceFwd, Except.ok.injEq] at h
    exact ⟨cs, rfl, h.symm⟩
  | c :: cones, pos, x, cs, out, hc, h => by
    have hi := hc c (by simp)
    have eg : c.index - pos = c.index - (pos + 1) + 1 := by omega
    simp only [spliceFwd] at h ⊢
    rw [eg, List.drop_succ_cons] at h
    split at h
    · omega
    split at h
    · simp [raise] at h
    rename_i h2
    split at h
    · simp [raise] at h
    rename_i h3
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨cs.take (c.index - (pos + 1)) ++ c.body.target :: tl, ?_, by simp⟩
    split
    · omega
    split
    · exfalso; simp only [List.length_cons] at h2; omega
    simp only [htl, bind, Except.bind, pure, Except.pure]

theorem spliceFwd_gap_inv : ∀ (X : List (Cospan R)) (cones : List (Cone R)) (pos : Nat)
    (cs out : List (Cospan R)), (∀ c ∈ cones, pos + X.length ≤ c.index) →
    spliceFwd o pos cones (X ++ cs) = .ok out →
    ∃ out', spliceFwd o (pos + X.length) cones cs = .ok out' ∧ out = X ++ out'
  | [], cones, pos, cs, out, _, h => ⟨out, h, rfl⟩
  | x :: X, cones, pos, cs, out, hc, h => by
    obtain ⟨o1, h1, rfl⟩ := spliceFwd_cons_inv o cones pos x (X ++ cs) out
      (fun c hc' => by have := hc c hc'; simp at this; omega) h
    obtain ⟨o2, h2, rfl⟩ := spliceFwd_gap_inv X cones (pos + 1) cs o1
      (fun c hc' => by have := hc c hc'; simp at this; omega) h1
    exact ⟨o2, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, rfl⟩

theorem spliceBwd_cons_inv : ∀ (cones : List (Cone R)) (pos : Nat) (x : Cospan R)
    (cs out : List (Cospan R)), (∀ c ∈ cones, pos < c.index) →
    spliceBwd o pos cones (x :: cs) = .ok out →
    ∃ out', spliceBwd o (pos + 1) cones cs = .ok out' ∧ out = x :: out'
  | [], pos, x, cs, out, _, h => by
    simp only [spliceBwd, Except.ok.injEq] at h
    exact ⟨cs, rfl, h.symm⟩
  | c :: cones, pos, x, cs, out, hc, h => by
    have hi := hc c (by simp)
    have eg : c.index - pos = c.index - (pos + 1) + 1 := by omega
    simp only [spliceBwd] at h ⊢
    rw [eg, List.drop_succ_cons] at h
    split at h
    · omega
    split at h
    · rename_i t rest hd
      split at h
      · simp [raise] at h
      rename_i h2
      obtain ⟨tl, htl, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨cs.take (c.index - (pos + 1)) ++ c.body.source ++ tl, ?_, by simp⟩
      split
      · omega
      split
      · rename_i h4
        exfalso; apply h2
        rcases h4 with h4 | h4
        · left; simp only [List.length_cons]; omega
        · right; exact h4
      simp only [htl, bind, Except.bind, pure, Except.pure]
    · simp [raise] at h

theorem spliceBwd_gap_inv : ∀ (X : List (Cospan R)) (cones : List (Cone R)) (pos : Nat)
    (cs out : List (Cospan R)), (∀ c ∈ cones, pos + X.length ≤ c.index) →
    spliceBwd o pos cones (X ++ cs) = .ok out →
    ∃ out', spliceBwd o (pos + X.length) cones cs = .ok out' ∧ out = X ++ out'
  | [], cones, pos, cs, out, _, h => ⟨out, h, rfl⟩
  | x :: X, cones, pos, cs, out, hc, h => by
    obtain ⟨o1, h1, rfl⟩ := spliceBwd_cons_inv o cones pos x (X ++ cs) out
      (fun c hc' => by have := hc c hc'; simp at this; omega) h
    obtain ⟨o2, h2, rfl⟩ := spliceBwd_gap_inv X cones (pos + 1) cs o1
      (fun c hc' => by have := hc c hc'; simp at this; omega) h1
    exact ⟨o2, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, rfl⟩

/-- The first cone of a forward splice. -/
theorem spliceFwd_head {c : Cone R} {cones : List (Cone R)} {pos : Nat} {cs out : List (Cospan R)}
    (h : spliceFwd o pos (c :: cones) cs = .ok out) :
    pos ≤ c.index ∧ c.index - pos + c.body.source.length ≤ cs.length ∧
      (cs.drop (c.index - pos)).take c.body.source.length = c.body.source ∧
      ∃ tl, spliceFwd o (c.index + c.body.source.length) cones
          (cs.drop (c.index - pos + c.body.source.length)) = .ok tl ∧
        out = cs.take (c.index - pos) ++ c.body.target :: tl := by
  simp only [spliceFwd] at h
  split at h
  · simp [raise] at h
  rename_i h1
  split at h
  · simp [raise] at h
  rename_i h2
  split at h
  · simp [raise] at h
  rename_i h3
  obtain ⟨tl, htl, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  refine ⟨by omega, by omega, not_not.mp h3, tl, ?_, h.symm⟩
  rw [List.drop_drop] at htl
  exact htl

/-- The first cone of a backward splice. -/
theorem spliceBwd_head {c : Cone R} {cones : List (Cone R)} {pos : Nat} {cs out : List (Cospan R)}
    (h : spliceBwd o pos (c :: cones) cs = .ok out) :
    pos ≤ c.index ∧ c.index - pos < cs.length ∧ cs[c.index - pos]? = some c.body.target ∧
      ∃ tl, spliceBwd o (c.index + c.body.source.length) cones (cs.drop (c.index - pos + 1)) = .ok tl ∧
        out = cs.take (c.index - pos) ++ c.body.source ++ tl := by
  simp only [spliceBwd] at h
  split at h
  · simp [raise] at h
  rename_i h1
  split at h
  · rename_i t rest hd
    split at h
    · simp [raise] at h
    rename_i h2
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    have hlt : c.index - pos < cs.length := by omega
    have hget : cs[c.index - pos]? = some t := by
      rw [← List.head?_drop, hd]; rfl
    have hrest : cs.drop (c.index - pos + 1) = rest := by
      rw [← List.drop_drop, hd]; rfl
    refine ⟨by omega, hlt, by rw [hget]; simp at h2; exact congrArg some (by tauto), tl, ?_, h.symm⟩
    rw [hrest]; exact htl
  · simp [raise] at h

end Gap

/-! ## Codes of merge cones and of keeps -/

section Codes

variable {P : CheckedPres}

/-- What the code of a merge cone records: its index, its number of source heights, the code of
its source heights, and its target. -/
theorem MergeG.cone_spec {m : MergeG} {k : Cone (Rew 1)} (h : m.cone P = some k) :
    k.index = m.j ∧ k.body.source.length = m.n ∧
      ∃ ps src, m.pieces P = some ps ∧ m.src P = some src ∧ heightsCode P src = some k.body.source ∧
        k.body.target = targetOf P ps := by
  unfold MergeG.cone at h
  split at h
  · rename_i ps hps
    obtain ⟨bd, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold MergeG.bodyOf at hb
    obtain ⟨sc, hsc, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine ⟨rfl, ?_, ps, m.srcOf P ps, hps, by simp [MergeG.src, hps], hsc, rfl⟩
    have := mapM_length hsc
    simp only [MergeG.srcOf, List.length_map, List.length_range] at this
    exact this
  · cases h

/-- The height of a keep, and its code. -/
theorem keep_height (b b' : Bool) : (items : List MItem) → (ps : List MPiece) →
    items.mapM (MItem.piece P b) = some ps →
    items.filterMap (fun | .cell o g _ => some (o, g) | .ev .. => none) = [] →
    ∃ ps', (items.map fun it => MItem.ev it.off it.gen 0).mapM (MItem.piece P b') = some ps' ∧
      (∀ S, heightAt P 0 S S ps' = items.map fun it => (it.off, it.gen)) ∧
      ∀ S T, heightAux P S T (items.map fun it => (it.off, it.gen)) =
        some (splice S S (ps.map fun p => (p.off, p.S, p.S, p.body.target.fwd)),
          splice S T (ps.map fun p => (p.off, p.S, p.T P, p.body.target.bwd)))
  | [], ps, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .cell .. :: _, _, _, hg => by simp at hg
  | .ev o i hh :: items, ps, h, hg => by
    obtain ⟨p, r, hp, hr, rfl⟩ := mapM_cons_some h
    simp only [List.filterMap_cons] at hg
    obtain ⟨r', hr', hS, hA⟩ := keep_height b b' items r hr hg
    simp only [MItem.piece] at hp
    split at hp
    · rename_i c s t hc hst
      obtain rfl := Option.some.inj hp
      refine ⟨⟨o, { source := [c], target := c, reg := [c.fwd, c.bwd], sing := [Rew.id 1] },
        s.cospans, [(0, i)], [0]⟩ :: r', ?_, ?_, ?_⟩
      · rw [List.map_cons, List.mapM_cons, hr']
        simp [MItem.piece, MItem.off, MItem.gen, hc, hst]
      · intro S
        simp only [heightAt, MPiece.evAt, MPiece.onHt, MPiece.stage, MPiece.regPart,
          MPiece.regLen, MPiece.S, List.map_cons]
        simp only [List.filter_cons, List.filter_nil, Nat.lt_irrefl, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, List.getElem?_cons_zero, beq_self_eq_true,
          List.take_zero, seqApply]
        rw [hS (S + s.cospans.length)]
        simp only [Nat.add_sub_cancel, Nat.add_zero]
        rfl
      · intro S T
        have hT : (⟨o, { source := [c], target := c, reg := [c.fwd, c.bwd], sing := [Rew.id 1] },
            s.cospans, [(0, i)], [hh]⟩ : MPiece).T P = t.cospans.length := by
          simp [MPiece.T, MPiece.regLen, seqApply, evApply, hst]
        show heightAux P S T ((o, i) :: items.map fun it => (it.off, it.gen)) = _
        simp only [List.map_cons, heightAux, hc, hst, hA, Option.map_some, splice, hT,
          MPiece.S, Nat.add_sub_cancel]
        rfl
    · cases hp

/-- **The keep of a pure contraction** has one source height, whose code is the target of the
cone. -/
theorem keep_code {m : MergeG} {k : Cone (Rew 1)} (hk : m.cone P = some k) (hg : m.gens = [])
    (j : Nat) (b : Bool) :
    (m.keep j b).src P = some [m.items.map fun it => (it.off, it.gen)] ∧
      heightCode P (m.items.map fun it => (it.off, it.gen)) = some k.body.target := by
  obtain ⟨-, -, ps, -, hps, -, -, ht⟩ := MergeG.cone_spec hk
  obtain ⟨ps', hps', hS, hA⟩ := keep_height (P := P) m.back b m.items ps hps hg
  refine ⟨?_, ?_⟩
  · simp only [MergeG.src, MergeG.pieces, MergeG.keep, hps', Option.map_some, MergeG.srcOf]
    simp [hS 0]
  · simp only [heightCode, hA 0 0, Option.map_some, ht, targetOf]
    rfl

end Codes

/-! ## Heights codes of parts -/

section HCode

variable {P : CheckedPres}

theorem heightsCode_append : {A B : List (List Event)} → {CA CB : List (Cospan (Rew 1))} →
    heightsCode P A = some CA → heightsCode P B = some CB → heightsCode P (A ++ B) = some (CA ++ CB)
  | [], _, CA, _, hA, hB => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at hA
    subst hA; exact hB
  | a :: A, B, CA, CB, hA, hB => by
    obtain ⟨c, r, hc, hr, rfl⟩ := heightsCode_cons hA
    exact heightsCode_cons_of hc (heightsCode_append hr hB)

theorem heightsCode_take : (n : Nat) → {hs : List (List Event)} → {C : List (Cospan (Rew 1))} →
    heightsCode P hs = some C → heightsCode P (hs.take n) = some (C.take n)
  | 0, _, _, _ => rfl
  | _ + 1, [], C, h => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | n + 1, _ :: hs, C, h => by
    obtain ⟨c, r, hc, hr, rfl⟩ := heightsCode_cons h
    exact heightsCode_cons_of hc (heightsCode_take n hr)

theorem heightsCode_drop : (n : Nat) → {hs : List (List Event)} → {C : List (Cospan (Rew 1))} →
    heightsCode P hs = some C → heightsCode P (hs.drop n) = some (C.drop n)
  | 0, _, _, h => h
  | _ + 1, [], C, h => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | n + 1, _ :: hs, C, h => by
    obtain ⟨c, r, hc, hr, rfl⟩ := heightsCode_cons h
    exact heightsCode_drop n hr

theorem heightsCode_length {hs : List (List Event)} {C : List (Cospan (Rew 1))}
    (h : heightsCode P hs = some C) : C.length = hs.length := mapM_length h

end HCode

/-! ## Cone order and singular heights -/

/-- The cones are in order from position `pos`: each starts at or after the end of the one
before. -/
def OrdM : Nat → List MergeG → Prop
  | _, [] => True
  | pos, m :: F => pos ≤ m.j ∧ OrdM (m.j + m.n) F

theorem OrdM.le_of_mem : {pos : Nat} → {F : List MergeG} → OrdM pos F → ∀ m ∈ F, pos ≤ m.j
  | _, [], _, _, hm => absurd hm (by simp)
  | _, x :: F, h, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · have := OrdM.le_of_mem h.2 m hm; have := h.1; omega

/-- The singular heights of cones, from the shift `d`: each cone's index less the shift, and the
shift grows by `n - 1` past each cone. -/
def sht : List MergeG → Int → List Int
  | [], _ => []
  | m :: F, d => ((m.j : Int) - d) :: sht F (d + ((m.n : Int) - 1))

theorem sht_ge : {pos : Nat} → {F : List MergeG} → OrdM pos F → ∀ (d : Int), ∀ x ∈ sht F d,
    (pos : Int) - d ≤ x
  | _, [], _, _, x, hx => absurd hx (by simp [sht])
  | pos, m :: F, h, d, x, hx => by
    simp only [sht, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h.1; omega
    · have := sht_ge h.2 _ x hx; have := h.1; omega

section Ord

variable {D : Type} {P : CheckedPres}

theorem ordM_of_spliceFwd : {F : List MergeG} → {Fk : List (Cone (Rew 1))} → {pos : Nat} →
    {cs out : List (Cospan (Rew 1))} → {o : LevelOps D (Rew 1)} → F.mapM (·.cone P) = some Fk →
    spliceFwd o pos Fk cs = .ok out → OrdM pos F
  | [], _, _, _, _, _, _, _ => trivial
  | m :: F, Fk, pos, cs, out, o, hF, h => by
    obtain ⟨k, r, hk, hr, rfl⟩ := mapM_cons_some hF
    obtain ⟨hi, hs⟩ := (MergeG.cone_spec hk).imp id (fun h => h.1)
    obtain ⟨h1, -, -, tl, htl, -⟩ := spliceFwd_head o h
    rw [hi] at h1 htl
    rw [hs] at htl
    exact ⟨h1, ordM_of_spliceFwd hr htl⟩

theorem ordM_of_spliceBwd : {F : List MergeG} → {Fk : List (Cone (Rew 1))} → {pos : Nat} →
    {cs out : List (Cospan (Rew 1))} → {o : LevelOps D (Rew 1)} → F.mapM (·.cone P) = some Fk →
    spliceBwd o pos Fk cs = .ok out → OrdM pos F
  | [], _, _, _, _, _, _, _ => trivial
  | m :: F, Fk, pos, cs, out, o, hF, h => by
    obtain ⟨k, r, hk, hr, rfl⟩ := mapM_cons_some hF
    obtain ⟨hi, hs⟩ := (MergeG.cone_spec hk).imp id (fun h => h.1)
    obtain ⟨h1, -, -, tl, htl, -⟩ := spliceBwd_head o h
    rw [hi] at h1 htl
    rw [hs] at htl
    exact ⟨h1, ordM_of_spliceBwd hr htl⟩

/-- The cones of codes of merge cones start at the cones' positions. -/
theorem index_of_mapM {F : List MergeG} {Fk : List (Cone (Rew 1))}
    (hF : F.mapM (·.cone P) = some Fk) : ∀ c ∈ Fk, ∃ m ∈ F, c.index = m.j := by
  intro c hc
  obtain ⟨m, hm, hmc⟩ := mem_mapM_inv hF c hc
  exact ⟨m, hm, (MergeG.cone_spec hmc).1⟩

end Ord

/-! ## The heights after the segments -/

section Build

variable (P : CheckedPres)

/-- The heights after segments whose forward cones are in order from position `pos`, processed
bottom to top: each block replaced by the source heights of the backward cone. -/
def build (pos : Nat) : List (List Event) → List (MergeG × MergeG) → List (List Event)
  | hs, [] => hs
  | hs, (m, m') :: L =>
    hs.take (m.j - pos) ++ ((m'.src P).getD [] ++ build (m.j + m.n) (hs.drop (m.j - pos + m.n)) L)

/-- **The bookkeeping of a list of segments** from position `pos`, on the heights `hs`: the
forward cones are in order; each forward block is in the heights and is the source of its cone;
each segment is a cone pair or a pure contraction with its keep; each forward cone is a cone of
`F` or a keep; and the heights after the segments have the code `C'`. -/
structure Book (pos : Nat) (hs : List (List Event)) (F : List MergeG) (C' : List (Cospan (Rew 1)))
    (L : List (MergeG × MergeG)) : Prop where
  ord : OrdM pos (L.map Prod.fst)
  blk : ∀ x ∈ L, x.1.j - pos + x.1.n ≤ hs.length ∧
    x.1.src P = some ((hs.drop (x.1.j - pos)).take x.1.n)
  pair : ∀ x ∈ L, PairKind P x.1 x.2
  mem : ∀ x ∈ L, x.1 ∈ F ∨ ∃ (m' : MergeG) (j : Nat), x.1 = m'.keep j false
  code : heightsCode P (build P pos hs L) = some C'

variable {P}

theorem Book.nil {pos : Nat} {hs : List (List Event)} {F : List MergeG}
    {C : List (Cospan (Rew 1))} (h : heightsCode P hs = some C) : Book P pos hs F C [] :=
  ⟨trivial, by simp, by simp, by simp, h⟩

theorem Book.cons {pos g n : Nat} {hs : List (List Event)} {F F' : List MergeG}
    {C C' C'' Y : List (Cospan (Rew 1))} {m m' : MergeG} {L : List (MergeG × MergeG)}
    (hg : m.j = pos + g) (hn : m.n = n) (hlen : g + n ≤ hs.length)
    (hsrc : m.src P = some ((hs.drop g).take n)) (hpk : PairKind P m m')
    (hmem : m ∈ F ∨ ∃ (m₀ : MergeG) (j : Nat), m = m₀.keep j false)
    (hC : heightsCode P hs = some C) (hY : heightsCode P ((m'.src P).getD []) = some Y)
    (hC' : C' = C.take g ++ (Y ++ C'')) (hF : ∀ x ∈ F', x ∈ F)
    (hB : Book P (m.j + m.n) (hs.drop (g + n)) F' C'' L) :
    Book P pos hs F C' ((m, m') :: L) := by
  have hge : ∀ x ∈ L, m.j + m.n ≤ x.1.j := fun x hx =>
    hB.ord.le_of_mem x.1 (List.mem_map_of_mem hx)
  refine ⟨⟨show pos ≤ m.j by omega, hB.ord⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨show m.j - pos + m.n ≤ hs.length by omega, ?_⟩
      show m.src P = some ((hs.drop (m.j - pos)).take m.n)
      rw [hg, Nat.add_sub_cancel_left, hn]; exact hsrc
    · obtain ⟨h1, h2⟩ := hB.blk x hx
      have h3 := hge x hx
      simp only [List.length_drop] at h1
      have e : x.1.j - pos = (g + n) + (x.1.j - (m.j + m.n)) := by omega
      refine ⟨by rw [e]; omega, ?_⟩
      rw [h2, List.drop_drop, e]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpk
    · exact hB.pair x hx
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hmem
    · rcases hB.mem x hx with h | h
      · exact Or.inl (hF _ h)
      · exact Or.inr h
  · simp only [build]
    rw [hC']
    rw [show m.j - pos = g by omega, show g + m.n = g + n by omega]
    exact heightsCode_append (heightsCode_take g hC) (heightsCode_append hY hB.code)

end Build

end Diagram.Internal.Eval
