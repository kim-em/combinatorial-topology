module

public import Diagram.Internal.Eval.Resolve3Main
public import Diagram.Internal.Eval.ResolveTyped

/-!
# Diagram.Internal.Eval.PairBook — the segments of a classified cospan (PLAN §7.1 K1)

The slice bookkeeping and the pairing of the one-cospan lemma (`StepFacts`, `Eval.Resolve3Main`),
from the slices of the 3-code and the classification of its cones (`ConeClassified`).

A cospan `⟨F, B⟩` of a 3-code splices its forward cones into the regular slice below
(`spliceFwd 0 F R = S`) and its backward cones out of the singular slice (`spliceBwd 0 B S = R'`).
`pairCones` walks both legs by singular height. Its invariant (`Inv`) holds at every state: the
remaining cones of both legs are spliced from the current position `t0` of `S`, at the current
positions `pR`, `pR'` of `R` and `R'` (`pR = t0 + dF`, `pR' = t0 + dB`); and each remaining cone
with 3-cells has a partner among the remaining cones of the other leg at its singular height
(`sht`). Each branch of `pairCones` peels one segment off both splices:

* `step_pair`: two cones at the same singular height have the same target, the cospan of `S`
  there;
* `step_fwd`, `step_bwd`: a cone with no partner at its singular height is a pure contraction (by
  the classification), and its keep has one source height, coded by the cone's target
  (`keep_code`), which is the cospan of the other regular slice at that place.

`book_pairCones` collects what this gives (`Book`): the forward blocks are in order, each is the
source of its cone (`heightsCode_inj`), each segment is a cone pair or a pure contraction with its
keep (`PairKind`), and the heights built from the bottom (`build`) code `R'`. The segments are
processed from the top down, which leaves each forward block where it was (`segsNext_prefix`,
`segsNext_build`), so `SegsFacts` holds (`segsFacts_of_blocks`).

`stepFacts_of_windows`: **every step of a classified 3-code has its `StepFacts`**, given the
windows of its forward cones (`StepWindows`, from the checker in `Eval.Resolve3Checked`).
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
        s.cospans, [[(0, i)]], [0]⟩ :: r', ?_, ?_, ?_⟩
      · rw [List.map_cons, List.mapM_cons, hr']
        simp [MItem.piece, MItem.off, MItem.gen, hc, hst]
      · intro S
        simp only [heightAt, MPiece.evAt, MPiece.onHt, MPiece.stage, MPiece.regPart,
          MPiece.regLen, MPiece.eLen, MPiece.evc, MPiece.lhAt, MPiece.S, List.map_cons]
        simp only [List.filter_cons, List.filter_nil, Nat.lt_irrefl, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, List.getElem?_cons_zero, beq_self_eq_true,
          List.take_zero, seqApply, Option.getD_some, flat_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append]
        rw [hS (S + s.cospans.length)]
        simp only [Nat.add_sub_cancel, Nat.add_zero]
        rfl
      · intro S T
        have hT : (⟨o, { source := [c], target := c, reg := [c.fwd, c.bwd], sing := [Rew.id 1] },
            s.cospans, [[(0, i)]], [hh]⟩ : MPiece).T P = t.cospans.length := by
          simp [MPiece.T, MPiece.eLen, MPiece.evs, flat, seqApply, evApply, hst]
        show heightAux P S T ((o, i) :: items.map fun it => (it.off, it.gen)) = _
        simp only [List.map_cons, heightAux, hc, hst, hA, splice, hT,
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
  · simp only [heightCode, hA 0 0, ht, targetOf]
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

/-! ## The invariant of the pairing -/

section Pairing

variable {P : CheckedPres} {D : Type} (o : LevelOps D (Rew 1))

variable (P) in
/-- **The invariant of the pairing**, at a state of `pairCones F B dF dB`: the remaining cones of
the two legs are spliced, from the current position `t0` of the singular slice, on the current
parts `C`, `S`, `C'` of the regular slice below, the singular slice and the regular slice above;
`pR` and `pR'` are the current positions in the two regular slices; `hs` are the heights coding
`C`; the cones are disjoint merge cones of their legs; and each cone with 3-cells has a partner
at its singular height. -/
structure Inv (F B : List MergeG) (dF dB : Int) (t0 pR pR' : Nat) (hs : List (List Event))
    (C S C' : List (Cospan (Rew 1))) : Prop where
  fk : ∃ Fk, F.mapM (·.cone P) = some Fk ∧ spliceFwd o pR Fk C = .ok S
  bk : ∃ Bk, B.mapM (·.cone P) = some Bk ∧ spliceBwd o pR' Bk S = .ok C'
  hpR : (pR : Int) = t0 + dF
  hpR' : (pR' : Int) = t0 + dB
  code : heightsCode P hs = some C
  okF : ∀ m ∈ F, m.Disjoint P ∧ m.back = false
  okB : ∀ m ∈ B, m.Disjoint P ∧ m.back = true
  cF : ∀ p ∈ F.zip (sht F dF), p.1.gens = [] ∨ p.2 ∈ sht B dB
  cB : ∀ p ∈ B.zip (sht B dB), p.1.gens = [] ∨ p.2 ∈ sht F dF

theorem lt_j_of_sht {pos : Nat} {F : List MergeG} (h : OrdM pos F) {d y : Int}
    (hy : ∀ x ∈ sht F d, y < x) : ∀ m ∈ F, y + d < m.j := by
  cases F with
  | nil => simp
  | cons m₀ F =>
    have h0 := hy ((m₀.j : Int) - d) (by simp [sht])
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := h.2.le_of_mem m hm; omega

theorem take_one_drop {α : Type} {l : List α} {n : Nat} {t : α} (h : l[n]? = some t) :
    (l.drop n).take 1 = [t] := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hn]; rfl

theorem mem_zip_sht_head {m : MergeG} {F : List MergeG} {d : Int} :
    (m, (m.j : Int) - d) ∈ (m :: F).zip (sht (m :: F) d) := by
  simp [sht]

theorem mem_zip_sht_tail {m : MergeG} {F : List MergeG} {d : Int} {p : MergeG × Int}
    (h : p ∈ F.zip (sht F (d + ((m.n : Int) - 1)))) : p ∈ (m :: F).zip (sht (m :: F) d) := by
  simp [sht, h]

variable {o}

/-- **A backward cone below every remaining forward cone** is paired with its forward keep. -/
theorem step_bwd (hT : Tagged P) {F B : List MergeG} {m' : MergeG} {dF dB : Int}
    {t0 pR pR' : Nat} {hs : List (List Event)} {C S C' : List (Cospan (Rew 1))}
    {L : List (MergeG × MergeG)}
    (h : Inv P o F (m' :: B) dF dB t0 pR pR' hs C S C')
    (hlt : ∀ x ∈ sht F dF, (m'.j : Int) - dB < x)
    (ih : ∀ t0' pR₁ pR₁' hs₁ C₁ S₁ C₁', Inv P o F B dF (dB + ((m'.n : Int) - 1)) t0' pR₁ pR₁' hs₁ C₁ S₁ C₁' →
      Book P pR₁ hs₁ F C₁' L) :
    Book P pR hs F C' ((m'.keep ((m'.j : Int) - dB + dF).toNat false, m') :: L) := by
  obtain ⟨Fk, hFk, hspF⟩ := h.fk
  obtain ⟨Bk, hBk, hspB⟩ := h.bk
  obtain ⟨k', Bk', hk', hBk', rfl⟩ := mapM_cons_some hBk
  obtain ⟨hi', hn', ps', src', hps', hsrc', hcs', -⟩ := MergeG.cone_spec hk'
  obtain ⟨h1, h2, h3, tlB, htlB, hC'⟩ := spliceBwd_head o hspB
  rw [hi'] at h1 h2 h3 htlB hC'
  rw [hn'] at htlB
  have hpR := h.hpR
  have hpR' := h.hpR'
  set g := m'.j - pR' with hg
  have hordF := ordM_of_spliceFwd hFk hspF
  have hFj := lt_j_of_sht hordF hlt
  have hFge : ∀ c ∈ Fk, pR + (g + 1) ≤ c.index := fun c hc => by
    obtain ⟨m, hm, e⟩ := index_of_mapM hFk c hc
    have := hFj m hm; omega
  have hClen : g + 1 ≤ C.length := by
    cases Fk with
    | nil =>
      simp only [spliceFwd, Except.ok.injEq] at hspF
      subst hspF; omega
    | cons k₀ Fk₀ =>
      obtain ⟨-, h4, -⟩ := spliceFwd_head o hspF
      have := hFge k₀ (by simp); omega
  have hX : (C.take (g + 1)).length = g + 1 := by simp; omega
  obtain ⟨S₁, hS₁, hSe⟩ := spliceFwd_gap_inv o (C.take (g + 1)) Fk pR (C.drop (g + 1)) S
    (fun c hc => by rw [hX]; exact hFge c hc) (by rw [List.take_append_drop]; exact hspF)
  rw [hX] at hS₁
  have hSg : S[g]? = C[g]? := by
    rw [hSe, List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
  have hSt : S.take g = C.take g := by
    rw [hSe, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)]
  have hSd : S.drop (g + 1) = S₁ := by rw [hSe, List.drop_left' hX]
  rw [hSg] at h3
  rw [hSd] at htlB
  rw [hSt] at hC'
  -- the cone is a pure contraction
  have hgens : m'.gens = [] := by
    rcases h.cB _ mem_zip_sht_head with h5 | h5
    · exact h5
    · exact absurd (hlt _ h5) (lt_irrefl _)
  have hjk : ((m'.j : Int) - dB + dF).toNat = pR + g := by omega
  obtain ⟨hks, hkc⟩ := keep_code (j := ((m'.j : Int) - dB + dF).toNat) (b := false) hk' hgens
  have hlen : g + 1 ≤ hs.length := by rw [← heightsCode_length h.code]; exact hClen
  have hsrc : (m'.keep (((m'.j : Int) - dB + dF).toNat) false).src P = some ((hs.drop g).take 1) := by
    rw [hks]
    congr 1
    refine heightsCode_inj hT (heightsCode_cons_of hkc rfl) ?_
    have := heightsCode_take 1 (heightsCode_drop g h.code)
    rwa [take_one_drop h3] at this
  have hd' := h.okB m' (by simp)
  refine Book.cons (g := g) (n := 1) (C := C) (C'' := tlB) (Y := k'.body.source) (F' := F)
    (by simp [MergeG.keep, hjk]) rfl hlen hsrc
    (Or.inr (Or.inr ⟨_, rfl, hd'.1, hgens, hd'.2⟩)) (Or.inr ⟨m', _, rfl⟩) h.code
    (by rw [hsrc']; exact hcs') (by rw [hC', List.append_assoc]) (fun _ hx => hx) ?_
  have e1 : (m'.keep (((m'.j : Int) - dB + dF).toNat) false).j +
      (m'.keep (((m'.j : Int) - dB + dF).toNat) false).n = pR + (g + 1) := by
    simp only [MergeG.keep, hjk]; omega
  rw [e1]
  refine ih (t0 + g + 1) _ _ _ _ _ _ ⟨⟨Fk, hFk, hS₁⟩, ⟨Bk', hBk', htlB⟩, by omega, by omega,
    heightsCode_drop _ h.code, h.okF, fun m hm => h.okB m (by simp [hm]), ?_, ?_⟩
  · intro p hp
    rcases h.cF p hp with h5 | h5
    · exact Or.inl h5
    · simp only [sht, List.mem_cons] at h5
      rcases h5 with h5 | h5
      · exact absurd (h5 ▸ hlt p.2 (List.of_mem_zip hp).2) (lt_irrefl _)
      · exact Or.inr h5
  · intro p hp
    exact h.cB p (mem_zip_sht_tail hp)

/-- The first forward cone, peeled off the forward splice. -/
theorem peel_fwd (hT : Tagged P) {m : MergeG} {k : Cone (Rew 1)}
    {Fk : List (Cone (Rew 1))} {pR : Nat} {hs : List (List Event)} {C S : List (Cospan (Rew 1))}
    (hk : m.cone P = some k) (hspF : spliceFwd o pR (k :: Fk) C = .ok S)
    (hc : heightsCode P hs = some C) :
    pR ≤ m.j ∧ m.j - pR + m.n ≤ hs.length ∧ m.src P = some ((hs.drop (m.j - pR)).take m.n) ∧
      ∃ tlF, spliceFwd o (m.j + m.n) Fk (C.drop (m.j - pR + m.n)) = .ok tlF ∧
        S = C.take (m.j - pR) ++ k.body.target :: tlF := by
  obtain ⟨hi, hn, ps, src, hps, hsrc, hcs, -⟩ := MergeG.cone_spec hk
  obtain ⟨h1, h2, h3, tlF, htlF, hS⟩ := spliceFwd_head o hspF
  rw [hi] at h1 h2 h3 htlF hS
  rw [hn] at h2 h3 htlF
  refine ⟨h1, by rw [← heightsCode_length hc]; exact h2, ?_, tlF, htlF, hS⟩
  rw [hsrc]
  congr 1
  refine heightsCode_inj hT hcs ?_
  have := heightsCode_take m.n (heightsCode_drop (m.j - pR) hc)
  rwa [h3] at this

/-- **A forward cone below every remaining backward cone** is paired with its backward keep. -/
theorem step_fwd (hT : Tagged P) {m : MergeG} {F B : List MergeG} {dF dB : Int}
    {t0 pR pR' : Nat} {hs : List (List Event)} {C S C' : List (Cospan (Rew 1))}
    {L : List (MergeG × MergeG)}
    (h : Inv P o (m :: F) B dF dB t0 pR pR' hs C S C')
    (hlt : ∀ x ∈ sht B dB, (m.j : Int) - dF < x)
    (ih : ∀ t0' pR₁ pR₁' hs₁ C₁ S₁ C₁', Inv P o F B (dF + ((m.n : Int) - 1)) dB t0' pR₁ pR₁' hs₁ C₁ S₁ C₁' →
      Book P pR₁ hs₁ F C₁' L) :
    Book P pR hs (m :: F) C' ((m, m.keep 0 true) :: L) := by
  obtain ⟨Fk, hFk, hspF⟩ := h.fk
  obtain ⟨Bk, hBk, hspB⟩ := h.bk
  obtain ⟨k, Fk', hk, hFk', rfl⟩ := mapM_cons_some hFk
  have hpR := h.hpR
  have hpR' := h.hpR'
  obtain ⟨h1, hlen, hsrc, tlF, htlF, hS⟩ := peel_fwd hT hk hspF h.code
  set g := m.j - pR with hg
  have hCl : g ≤ C.length := by rw [heightsCode_length h.code]; omega
  have hordB := ordM_of_spliceBwd hBk hspB
  have hBj := lt_j_of_sht hordB hlt
  have hX : (C.take g ++ [k.body.target]).length = g + 1 := by simp; omega
  obtain ⟨tlB, htlB, hC'⟩ := spliceBwd_gap_inv o (C.take g ++ [k.body.target]) Bk pR' tlF C'
    (fun c hc => by
      rw [hX]
      obtain ⟨m', hm', e⟩ := index_of_mapM hBk c hc
      have := hBj m' hm'; omega)
    (by rw [List.append_assoc, List.singleton_append, ← hS]; exact hspB)
  rw [hX] at htlB
  have hgens : m.gens = [] := by
    rcases h.cF _ mem_zip_sht_head with h5 | h5
    · exact h5
    · exact absurd (hlt _ h5) (lt_irrefl _)
  obtain ⟨hks, hkc⟩ := keep_code (j := 0) (b := true) hk hgens
  have hd := h.okF m (by simp)
  refine Book.cons (g := g) (n := m.n) (C := C) (C'' := tlB) (Y := [k.body.target]) (F' := F)
    (by omega) rfl hlen hsrc (Or.inr (Or.inl ⟨0, rfl, hd.1, hgens, hd.2⟩)) (Or.inl (by simp))
    h.code (by rw [hks]; exact heightsCode_cons_of hkc rfl)
    (by rw [hC', List.append_assoc, List.singleton_append]) (fun _ hx => by simp [hx]) ?_
  refine ih (t0 + g + 1) _ _ _ _ _ _ ⟨⟨Fk', hFk', htlF⟩, ⟨Bk, hBk, htlB⟩, by omega, by omega,
    heightsCode_drop _ h.code, fun m₁ hm₁ => h.okF m₁ (by simp [hm₁]), h.okB, ?_, ?_⟩
  · intro p hp
    exact h.cF p (mem_zip_sht_tail hp)
  · intro p hp
    rcases h.cB p hp with h5 | h5
    · exact Or.inl h5
    · simp only [sht, List.mem_cons] at h5
      rcases h5 with h5 | h5
      · exact absurd (h5 ▸ hlt p.2 (List.of_mem_zip hp).2) (lt_irrefl _)
      · exact Or.inr h5

/-- **Two cones at the same singular height** form a segment, with equal targets. -/
theorem step_pair (hT : Tagged P) {m m' : MergeG} {F B : List MergeG} {dF dB : Int}
    {t0 pR pR' : Nat} {hs : List (List Event)} {C S C' : List (Cospan (Rew 1))}
    {L : List (MergeG × MergeG)}
    (h : Inv P o (m :: F) (m' :: B) dF dB t0 pR pR' hs C S C')
    (heq : (m.j : Int) - dF = (m'.j : Int) - dB)
    (ih : ∀ t0' pR₁ pR₁' hs₁ C₁ S₁ C₁', Inv P o F B (dF + ((m.n : Int) - 1))
      (dB + ((m'.n : Int) - 1)) t0' pR₁ pR₁' hs₁ C₁ S₁ C₁' → Book P pR₁ hs₁ F C₁' L) :
    Book P pR hs (m :: F) C' ((m, m') :: L) := by
  obtain ⟨Fk, hFk, hspF⟩ := h.fk
  obtain ⟨Bk, hBk, hspB⟩ := h.bk
  obtain ⟨k, Fk', hk, hFk', rfl⟩ := mapM_cons_some hFk
  obtain ⟨k', Bk', hk', hBk', rfl⟩ := mapM_cons_some hBk
  have hpR := h.hpR
  have hpR' := h.hpR'
  obtain ⟨h1, hlen, hsrc, tlF, htlF, hS⟩ := peel_fwd hT hk hspF h.code
  obtain ⟨hi', hn', ps', src', hps', hsrc', hcs', -⟩ := MergeG.cone_spec hk'
  obtain ⟨h1', -, h3', tlB, htlB, hC'⟩ := spliceBwd_head o hspB
  rw [hi'] at h1' h3' htlB hC'
  rw [hn'] at htlB
  set g := m.j - pR with hg
  have hCl : g ≤ C.length := by rw [heightsCode_length h.code]; omega
  have hgg : m'.j - pR' = g := by omega
  rw [hgg] at h3' htlB hC'
  have hTl : (C.take g).length = g := by simp; omega
  have hSg : S[g]? = some k.body.target := by
    rw [hS, List.getElem?_append_right (by omega), hTl, Nat.sub_self]; rfl
  rw [hSg] at h3'
  have ht : k.body.target = k'.body.target := Option.some.inj h3'
  have hSt : S.take g = C.take g := by rw [hS, List.take_left' hTl]
  have hSd : S.drop (g + 1) = tlF := by
    rw [hS, ← List.singleton_append, ← List.append_assoc, List.drop_left' (by simp; omega)]
  rw [hSd] at htlB
  rw [hSt] at hC'
  have hd := h.okF m (by simp)
  have hd' := h.okB m' (by simp)
  have hordF := ordM_of_spliceFwd hFk' htlF
  have hordB := ordM_of_spliceBwd hBk' htlB
  refine Book.cons (g := g) (n := m.n) (C := C) (C'' := tlB) (Y := k'.body.source) (F' := F)
    (by omega) rfl hlen hsrc (Or.inl ⟨k, k', hk, hk', ht, hd.1, hd'.1, hd.2, hd'.2⟩) (Or.inl (by simp))
    h.code (by rw [hsrc']; exact hcs') (by rw [hC', List.append_assoc]) (fun _ hx => by simp [hx]) ?_
  refine ih (t0 + g + 1) _ _ _ _ _ _ ⟨⟨Fk', hFk', htlF⟩, ⟨Bk', hBk', htlB⟩, by omega, by omega,
    heightsCode_drop _ h.code, fun m₁ hm₁ => h.okF m₁ (by simp [hm₁]),
    fun m₁ hm₁ => h.okB m₁ (by simp [hm₁]), ?_, ?_⟩
  · intro p hp
    rcases h.cF p (mem_zip_sht_tail hp) with h5 | h5
    · exact Or.inl h5
    · simp only [sht, List.mem_cons] at h5
      rcases h5 with h5 | h5
      · have := sht_ge hordF _ p.2 (List.of_mem_zip hp).2; omega
      · exact Or.inr h5
  · intro p hp
    rcases h.cB p (mem_zip_sht_tail hp) with h5 | h5
    · exact Or.inl h5
    · simp only [sht, List.mem_cons] at h5
      rcases h5 with h5 | h5
      · have := sht_ge hordB _ p.2 (List.of_mem_zip hp).2; omega
      · exact Or.inr h5

theorem sht_gt_of_head {pos : Nat} {m : MergeG} {F : List MergeG} (h : OrdM pos (m :: F))
    {d y : Int} (hy : y < (m.j : Int) - d) : ∀ x ∈ sht (m :: F) d, y < x := by
  intro x hx
  simp only [sht, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hy
  · have := sht_ge h.2 _ x hx; omega

theorem Inv.ordF {F B : List MergeG} {dF dB : Int} {t0 pR pR' : Nat} {hs : List (List Event)}
    {C S C' : List (Cospan (Rew 1))} (h : Inv P o F B dF dB t0 pR pR' hs C S C') : OrdM pR F := by
  obtain ⟨Fk, hFk, hsp⟩ := h.fk
  exact ordM_of_spliceFwd hFk hsp

theorem Inv.ordB {F B : List MergeG} {dF dB : Int} {t0 pR pR' : Nat} {hs : List (List Event)}
    {C S C' : List (Cospan (Rew 1))} (h : Inv P o F B dF dB t0 pR pR' hs C S C') : OrdM pR' B := by
  obtain ⟨Bk, hBk, hsp⟩ := h.bk
  exact ordM_of_spliceBwd hBk hsp

theorem Inv.nil {dF dB : Int} {t0 pR pR' : Nat} {hs : List (List Event)}
    {C S C' : List (Cospan (Rew 1))} (h : Inv P o [] [] dF dB t0 pR pR' hs C S C') :
    heightsCode P hs = some C' := by
  obtain ⟨Fk, hFk, hspF⟩ := h.fk
  obtain ⟨Bk, hBk, hspB⟩ := h.bk
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hFk hBk
  subst hFk hBk
  simp only [spliceFwd, spliceBwd, Except.ok.injEq] at hspF hspB
  subst hspF hspB
  exact h.code

theorem book_pairBwd (hT : Tagged P) : (B : List MergeG) → (dF dB : Int) → (t0 pR pR' : Nat) →
    (hs : List (List Event)) → (C S C' : List (Cospan (Rew 1))) →
    Inv P o [] B dF dB t0 pR pR' hs C S C' → Book P pR hs [] C' (pairBwd B dF dB)
  | [], _, _, _, _, _, _, _, _, _, h => Book.nil h.nil
  | m' :: B, dF, dB, _, _, _, _, _, _, _, h =>
    step_bwd hT h (by simp [sht]) fun _ _ _ _ _ _ _ h' => book_pairBwd hT B _ _ _ _ _ _ _ _ _ h'

theorem book_pairGo (hT : Tagged P) (m : MergeG) (F : List MergeG)
    (ihF : ∀ (B : List MergeG) (dF dB : Int) (t0 pR pR' : Nat) (hs : List (List Event))
      (C S C' : List (Cospan (Rew 1))), Inv P o F B dF dB t0 pR pR' hs C S C' →
      Book P pR hs F C' (pairCones F B dF dB)) :
    (B : List MergeG) → (dF dB : Int) → (t0 pR pR' : Nat) →
    (hs : List (List Event)) → (C S C' : List (Cospan (Rew 1))) →
    Inv P o (m :: F) B dF dB t0 pR pR' hs C S C' →
    Book P pR hs (m :: F) C' (pairGo m (pairCones F) B dF dB)
  | [], _, _, _, _, _, _, _, _, _, h =>
    step_fwd hT h (by simp [sht]) fun _ _ _ _ _ _ _ h' => ihF _ _ _ _ _ _ _ _ _ _ h'
  | m' :: B, dF, dB, t0, pR, pR', hs, C, S, C', h => by
    simp only [pairGo]
    split_ifs with h1 h2
    · exact step_pair hT h h1 fun _ _ _ _ _ _ _ h' => ihF _ _ _ _ _ _ _ _ _ _ h'
    · exact step_fwd hT h (sht_gt_of_head h.ordB h2)
        fun _ _ _ _ _ _ _ h' => ihF _ _ _ _ _ _ _ _ _ _ h'
    · exact step_bwd hT h (sht_gt_of_head h.ordF (by omega))
        fun _ _ _ _ _ _ _ h' => book_pairGo hT m F ihF B _ _ _ _ _ _ _ _ _ h'

/-- **The bookkeeping of the pairing**: from the invariant, the segments of `pairCones` are in
order, their forward blocks are the source heights of their cones, each is a cone pair or a pure
contraction with its keep, and the heights after them code the regular slice above. -/
theorem book_pairCones (hT : Tagged P) : (F B : List MergeG) → (dF dB : Int) → (t0 pR pR' : Nat) →
    (hs : List (List Event)) → (C S C' : List (Cospan (Rew 1))) →
    Inv P o F B dF dB t0 pR pR' hs C S C' → Book P pR hs F C' (pairCones F B dF dB)
  | [], B, _, _, _, _, _, _, _, _, _, h => book_pairBwd hT B _ _ _ _ _ _ _ _ _ h
  | m :: F, B, _, _, _, _, _, _, _, _, _, h =>
    book_pairGo hT m F (book_pairCones hT F) B _ _ _ _ _ _ _ _ _ h

end Pairing

/-! ## From the bottom-up bookkeeping to the segments processed top down -/

section TopDown

variable {P : CheckedPres}

theorem segsNext_append (hs : List (List Event)) (A : List (MergeG × MergeG)) (x : MergeG × MergeG) :
    segsNext P hs (A ++ [x]) = mNext P x.1 x.2 (segsNext P hs A) := by
  induction A generalizing hs with
  | nil => rfl
  | cons y A ih => exact ih _

theorem segsFacts_append {a b : Nat} {w : Word} (hs : List (List Event))
    (A : List (MergeG × MergeG)) (x : MergeG × MergeG) :
    SegsFacts P a b w hs (A ++ [x]) ↔
      SegsFacts P a b w hs A ∧ SegFacts P a b w (segsNext P hs A) x.1 x.2 := by
  induction A generalizing hs with
  | nil => simp [SegsFacts, segsNext]
  | cons y A ih =>
    simp only [List.cons_append, SegsFacts, segsNext, ih, and_assoc]

theorem mNext_take {m m' : MergeG} {hs : List (List Event)} {K : Nat} (hK : K ≤ m.j)
    (hK' : K ≤ hs.length) : (mNext P m m' hs).take K = hs.take K := by
  simp only [mNext]
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left hK]

theorem segsNext_prefix : (L : List (MergeG × MergeG)) → (pos : Nat) → (H : List (List Event)) →
    OrdM pos (L.map Prod.fst) → (∀ x ∈ L, x.1.j + x.1.n ≤ H.length) → pos ≤ H.length →
    (segsNext P H L.reverse).take pos = H.take pos ∧ pos ≤ (segsNext P H L.reverse).length
  | [], _, _, _, _, h => ⟨rfl, h⟩
  | (m, m') :: L, pos, H, ho, hl, hp => by
    have hm := hl (m, m') (by simp)
    obtain ⟨ih1, ih2⟩ := segsNext_prefix L (m.j + m.n) H ho.2
      (fun x hx => hl x (by simp [hx])) hm
    have h0 : pos ≤ m.j := ho.1
    rw [List.reverse_cons, segsNext_append]
    simp only
    refine ⟨?_, ?_⟩
    · rw [mNext_take h0 (by omega)]
      have := congrArg (List.take pos) ih1
      simp only [List.take_take, Nat.min_eq_left (show pos ≤ m.j + m.n by omega)] at this
      exact this
    · simp only [mNext, List.length_append, List.length_take]
      omega

/-- **The segments, processed from the top down, have their facts**, if each forward block is
the source of its cone in the heights `H`, and each 3-cell has its window in the word below. -/
theorem segsFacts_of_blocks {a b : Nat} {w : Word} : (L : List (MergeG × MergeG)) → (pos : Nat) →
    (H : List (List Event)) → OrdM pos (L.map Prod.fst) →
    (∀ x ∈ L, x.1.j + x.1.n ≤ H.length ∧ x.1.src P = some ((H.drop x.1.j).take x.1.n) ∧
      PairKind P x.1 x.2 ∧ x.1.Window (P := P) a (seqApply P w (flat (H.take x.1.j)))) →
    SegsFacts P a b w H L.reverse
  | [], _, _, _, _ => trivial
  | (m, m') :: L, pos, H, ho, hx => by
    have hm := hx (m, m') (by simp)
    rw [List.reverse_cons, segsFacts_append]
    refine ⟨segsFacts_of_blocks L (m.j + m.n) H ho.2 fun x hx' => hx x (by simp [hx']), ?_⟩
    obtain ⟨h1, h2⟩ := segsNext_prefix (P := P) L (m.j + m.n) H ho.2
      (fun x hx' => (hx x (by simp [hx'])).1) hm.1
    set Y := segsNext P H L.reverse
    have hY : Y.take m.j = H.take m.j := by
      have := congrArg (List.take m.j) h1
      simp only [List.take_take, Nat.min_eq_left (show m.j ≤ m.j + m.n by omega)] at this
      exact this
    refine ⟨by simpa using h2, ?_, hm.2.2.1, ?_⟩
    · have e : (Y.drop m.j).take m.n = (H.drop m.j).take m.n := by
        have e1 : ∀ Z : List (List Event), (Z.drop m.j).take m.n = (Z.take (m.j + m.n)).drop m.j :=
          fun Z => by rw [List.drop_take]; simp
        rw [e1, e1, h1]
      simp only
      rw [e]; exact hm.2.1
    · simp only
      rw [hY]; exact hm.2.2.2

/-- The heights after the segments, processed from the top down, are those built from the bottom. -/
theorem segsNext_build : (L : List (MergeG × MergeG)) → (pos : Nat) → (A hs : List (List Event)) →
    A.length = pos → OrdM pos (L.map Prod.fst) → (∀ x ∈ L, x.1.j - pos + x.1.n ≤ hs.length) →
    segsNext P (A ++ hs) L.reverse = A ++ build P pos hs L
  | [], _, _, _, _, _, _ => rfl
  | (m, m') :: L, pos, A, hs, hA, ho, hl => by
    have hm : m.j - pos + m.n ≤ hs.length := hl (m, m') (by simp)
    have h0 : pos ≤ m.j := ho.1
    set g := m.j - pos with hg
    have ih := segsNext_build L (m.j + m.n) (A ++ hs.take (g + m.n)) (hs.drop (g + m.n))
      (by simp; omega) ho.2 (fun x hx => by
        have h5 : x.1.j - pos + x.1.n ≤ hs.length := hl x (by simp [hx])
        have h6 : m.j + m.n ≤ x.1.j := ho.2.le_of_mem x.1 (List.mem_map_of_mem hx)
        simp only [List.length_drop]; omega)
    rw [List.append_assoc, List.take_append_drop] at ih
    rw [List.reverse_cons, segsNext_append, ih]
    simp only [mNext, build]
    set B' := build P (m.j + m.n) (hs.drop (g + m.n)) L
    have hT : (hs.take (g + m.n)).length = g + m.n := by simp; omega
    have e1 : (A ++ hs.take (g + m.n) ++ B').take m.j = A ++ hs.take g := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), hA,
        List.take_append, hT, show m.j - pos - (g + m.n) = 0 by omega, List.take_zero,
        List.append_nil, List.take_take, Nat.min_eq_left (by omega : m.j - pos ≤ g + m.n)]
    have e2 : (A ++ hs.take (g + m.n) ++ B').drop (m.j + m.n) = B' := by
      rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), hA,
        List.drop_append, hT, List.drop_of_length_le (by simp; omega),
        show m.j + m.n - pos - (g + m.n) = 0 by omega, List.drop_zero, List.nil_append,
        List.nil_append]
    rw [e1, e2]
    simp only [List.append_assoc, hg]

end TopDown

/-! ## The facts of the segments of a classified cospan -/

section Classified

variable {P : CheckedPres}

theorem mapM_getElem? {α β : Type} {f : α → Option β} : {l : List α} → {l' : List β} →
    l.mapM f = some l' → ∀ {q : Nat} {x : α}, l[q]? = some x → ∃ y, l'[q]? = some y ∧ f x = some y
  | [], _, _, _, _, hx => by simp at hx
  | a :: l, l', h, q, x, hx => by
    obtain ⟨y, r, hy, hr, rfl⟩ := mapM_cons_some h
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; exact ⟨y, rfl, hy⟩
    | succ q =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact mapM_getElem? hr hx

theorem sht_length : (F : List MergeG) → (d : Int) → (sht F d).length = F.length
  | [], _ => rfl
  | _ :: F, _ => by simp [sht, sht_length F]

theorem sht_getElem? : {F : List MergeG} → {Fk : List (Cone (Rew 1))} →
    F.mapM (·.cone P) = some Fk → ∀ (q : Nat) (d : Int), q < F.length →
    (sht F d)[q]? = some (tgtHt Fk q - d)
  | [], _, _, _, _, hq => absurd hq (by simp)
  | m :: F, Fk, hF, q, d, hq => by
    obtain ⟨k, r, hk, hr, rfl⟩ := mapM_cons_some hF
    obtain ⟨hi, hn, -⟩ := MergeG.cone_spec hk
    cases q with
    | zero => simp [sht, tgtHt, hi]
    | succ q =>
      simp only [sht, List.getElem?_cons_succ]
      rw [sht_getElem? hr q _ (by simpa using hq)]
      simp only [tgtHt, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
        hn, Option.some.injEq]
      omega

/-- The 3-cells of merge cones with the same code. -/
theorem gens_eq_of_cone (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {m m' : MergeG}
    {k : Cone (Rew 1)} (hm : m.cone P = some k) (hm' : m'.cone P = some k) : m.gens = m'.gens := by
  have h := items_strip_of_target hT hT3 hT3b hm hm' rfl
  have e : ∀ l : List MItem, (l.map MItem.strip).filterMap
      (fun | .cell o g _ => some (o, g) | .ev .. => none) =
      l.filterMap (fun | .cell o g _ => some (o, g) | .ev .. => none) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rcases x <;> simp [MItem.strip, ih]
  calc m.gens = (m.items.map MItem.strip).filterMap
        (fun | .cell o g _ => some (o, g) | .ev .. => none) := (e m.items).symm
    _ = (m'.items.map MItem.strip).filterMap
        (fun | .cell o g _ => some (o, g) | .ev .. => none) := by rw [h]
    _ = m'.gens := e m'.items

/-- The classification of the cones of one leg, as the invariant needs it. -/
theorem cls_of_classified (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {d : Diag 3}
    (hC : ConeClassified P d) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c) (b : Bool)
    {F B : List MergeG}
    (hF : F.mapM (·.cone P) = some (legCones (if b then c.bwd else c.fwd)))
    (hB : B.mapM (·.cone P) = some (legCones (if b then c.fwd else c.bwd))) :
    ∀ p ∈ F.zip (sht F 0), p.1.gens = [] ∨ p.2 ∈ sht B 0 := by
  intro p hp
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hq
  obtain ⟨k, hk, hmk⟩ := mapM_getElem? hF h1
  have hqF : q < F.length := (List.getElem?_eq_some_iff.mp h1).1
  rw [sht_getElem? hF q 0 hqF, Option.some.injEq] at h2
  obtain ⟨m₀, -, hm₀, -, h⟩ := hC j c b q k hc hk
  rcases h with ⟨q', k', hk', -, hq'⟩ | ⟨hg, -⟩
  · right
    have hq'B : q' < B.length := by
      rw [← mapM_length hB]; exact (List.getElem?_eq_some_iff.mp hk').1
    have := sht_getElem? hB q' 0 hq'B
    have e : tgtHt (legCones (if b then c.fwd else c.bwd)) q' - 0 = p.2 := by
      rw [Int.sub_zero] at h2 ⊢; exact hq'.trans h2
    rw [e] at this
    exact List.mem_of_getElem? this
  · left
    rw [gens_eq_of_cone hT hT3 hT3b hmk hm₀, hg]

/-- The readings of a decoded step: disjoint merge cones of their legs, with the legs as codes. -/
theorem decodeStep_readings {c : Cospan (Rew 2)} {s : MStep} (h : decodeStep P c = some s) :
    (∀ m ∈ s.fwd, m.Disjoint P ∧ m.back = false) ∧ (∀ m ∈ s.bwd, m.Disjoint P ∧ m.back = true) ∧
      s.fwd.mapM (·.cone P) = some (show List (Cone (Rew 1)) from c.fwd) ∧
      s.bwd.mapM (·.cone P) = some (show List (Cone (Rew 1)) from c.bwd) := by
  obtain ⟨hF, hB⟩ := MStep.code_eq (decodeStep_sound h)
  unfold decodeStep at h
  split at h
  · rename_i F B hF' hB'
    split_ifs at h
    obtain rfl := Option.some.inj h
    refine ⟨fun m hm => ?_, fun m hm => ?_, hF, hB⟩
    · obtain ⟨k, -, hk⟩ := mem_mapM_inv hF' m hm
      exact ⟨(readMergeG_sound hk).2, readMergeG_back hk⟩
    · obtain ⟨k, -, hk⟩ := mem_mapM_inv hB' m hm
      exact ⟨(readMergeG_sound hk).2, readMergeG_back hk⟩
  · exact absurd h (by simp)

/-- A keep has no 3-cells, so its windows hold vacuously. -/
theorem keep_window (m : MergeG) (j : Nat) (b : Bool) (a : Nat) (W : Word) :
    (m.keep j b).Window (P := P) a W := by
  intro o g hts d hm
  simp [MergeG.keep] at hm

/-- The windows of the forward cones of the steps read off a 3-code. -/
def StepWindows (P : CheckedPres) (d : Diag 3) (sl : List (Diag 2)) (a b : Nat) (w : Word) : Prop :=
  ∀ (j : Nat) (c : Cospan (Rew 2)) (hs : List (List Event)) (s : MStep),
    (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c →
    heightsCode P hs = some (sl.getD (2 * j) default).cospans → seqOK P a b w (flat hs) →
    decodeStep P c = some s →
    ∀ m ∈ s.fwd, m.Window (P := P) a (seqApply P w (flat (hs.take m.j)))

/-- **The checker-level facts of every step of a classified 3-code**, given the windows of its
forward cones: the slice bookkeeping and the pairing come from the slices and the classification. -/
theorem stepFacts_of_windows (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {d : Diag 3}
    (hC : ConeClassified P d) {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) {a b : Nat}
    {w : Word} (hW : StepWindows P d sl a b w) : StepFacts P d sl a b w := by
  intro j c hs s hc hcode hok hs'
  let _ := Diagram.Internal.instInhabitedDiag 2
  have hsl' : slicesAux (ops P.sig 2) (show DiagN (Diag 2) (Rew 2) from d).source
      (show DiagN (Diag 2) (Rew 2) from d).cospans = .ok sl := hsl
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hsp := (slicesAux_spec hsl').2 j hjl
  rw [hcj] at hsp
  obtain ⟨hF, -⟩ := succ_fwd_source hsp.1
  obtain ⟨hB, -⟩ := succ_bwd_source hsp.2
  obtain ⟨okF, okB, cF, cB⟩ := decodeStep_readings hs'
  have hInv : Inv P (ops P.sig 1) s.fwd s.bwd 0 0 0 0 0 hs (sl.getD (2 * j) default).cospans
      (sl.getD (2 * j + 1) default).cospans (sl.getD (2 * (j + 1)) default).cospans :=
    ⟨⟨_, cF, hF⟩, ⟨_, cB, hB⟩, rfl, rfl, hcode, okF, okB,
      cls_of_classified hT hT3 hT3b hC hc false cF cB,
      cls_of_classified hT hT3 hT3b hC hc true cB cF⟩
  have hbk := book_pairCones hT _ _ _ _ _ _ _ _ _ _ _ hInv
  have hwin := hW j c hs s hc hcode hok hs'
  refine ⟨?_, ?_⟩
  · refine segsFacts_of_blocks (pairCones s.fwd s.bwd 0 0) 0 hs hbk.ord fun x hx => ?_
    obtain ⟨h1, h2⟩ := hbk.blk x hx
    rw [Nat.sub_zero] at h1 h2
    refine ⟨h1, h2, hbk.pair x hx, ?_⟩
    rcases hbk.mem x hx with h3 | ⟨m', j', h3⟩
    · exact hwin x.1 h3
    · rw [h3]; exact keep_window _ _ _ _ _
  · have := segsNext_build (P := P) (pairCones s.fwd s.bwd 0 0) 0 [] hs rfl hbk.ord
      (fun x hx => by rw [Nat.sub_zero]; exact (hbk.blk x hx).1)
    simp only [List.nil_append] at this
    show heightsCode P (segsNext P hs (pairCones s.fwd s.bwd 0 0).reverse) = _
    rw [this]
    exact hbk.code

end Classified

end Diagram.Internal.Eval
