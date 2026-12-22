module

public import Diagram.Internal.Eval.MergeSeg
public import Diagram.Internal.Eval.Resolve3
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Subperm

/-!
# Diagram.Internal.Eval.ReadMerge — reading merge cones off their codes (PLAN §7.1 K1)

The items of a merge cone are read off the target of its code. Each item's event is at its
offset there (`readHeight_targetOf`). Its kind is the dimension of its generator. Its source
heights are not at a fixed place in the code, so the reader *searches* for them. A candidate
gives each passive event a height below `n`, and each 3-cell an increasing list of heights
below `n`, one per source event. The reader returns the first candidate whose code is the cone
and which is disjoint. Such a candidate exists whenever the cone is the code of a disjoint merge
cone (`readMergeG_isSome`).

Two disjoint merge cones can share a code only if their heights differ. A typed cospan step
therefore asks that each of its cones *is* the reading of its own code (`MStep.Read`,
decidable). The reading of a cone is then unique, and a step is read off its code
(`Eval.Resolve3H`).

* `itemCands`, `prodCands`, `mcands`: the candidates. `readMergeG b k`: the reading of the cone
  `k` in the leg `b`.
* `readMergeG_sound`: a reading is disjoint and has the cone as its code.
* `readMergeG_isSome`: under `Tagged`, `Tagged3` and `Tagged3Bwd`, the code of a disjoint merge
  cone has a reading.
* `Tagged3Bwd`, `tagged3BwdB`: the backward cone of every atomic 3-cone is read as its
  generator. This is a check on the presentation, like `Tagged3` for the forward cone.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

theorem mapM_length {α β : Type} {f : α → Option β} : {l : List α} → {l' : List β} →
    l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | x :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    rcases hx : f x with _ | y <;> rw [hx] at h <;> simp only [Option.bind_none,
      Option.bind_some, reduceCtorEq] at h
    rcases hl : l.mapM f with _ | r <;> rw [hl] at h <;> simp only [Option.bind_none,
      Option.bind_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp [mapM_length hl]

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {l : List α} {l' : List β}
    (h : (x :: l).mapM f = some l') : ∃ y r, f x = some y ∧ l.mapM f = some r ∧ l' = y :: r := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases hx : f x with _ | y <;> rw [hx] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hl : l.mapM f with _ | r <;> rw [hl] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨y, r, rfl, rfl, h.symm⟩

section Read

variable (P : CheckedPres)

/-- The backward cone of every atomic 3-cone is read as its own generator at `(0, 0)`. -/
def Tagged3Bwd : Prop := ∀ i c, atom3 P i = some c → readEv3 ⟨c.bwd, c.fwd⟩ = some (0, 0, i)

/-- Decide `Tagged3Bwd`. -/
def tagged3BwdB : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom3 P i with
    | some c => decide (readEv3 ⟨c.bwd, c.fwd⟩ = some (0, 0, i))
    | none => true

theorem tagged3Bwd_of_tagged3BwdB (h : tagged3BwdB P = true) : Tagged3Bwd P := by
  intro i c hc
  by_cases hi : i < P.cones.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hc, decide_eq_true_eq] at this
    exact this
  · rw [atom3_none P (by omega)] at hc; cases hc

/-- The candidate items for the event `e` of the target of a cone with `n` source heights. -/
def itemCands (b : Bool) (n : Nat) (e : Event) : List MItem :=
  match atom3 P e.2 with
  | some _ =>
    match bd3Ev? P e.2 with
    | some d => ((List.range n).sublistsLen (if b then d.hs'.length else d.hs.length)).map
        (MItem.cell e.1 e.2 ·)
    | none => []
  | none => (List.range n).map (MItem.ev e.1 e.2 ·)

end Read

/-- One choice from each list. -/
def prodCands : List (List MItem) → List (List MItem)
  | [] => [[]]
  | c :: cs => c.flatMap fun x => (prodCands cs).map (x :: ·)

section Read

variable (P : CheckedPres)

/-- The candidate merge cones for the cone `k` in the leg `b`. -/
def mcands (b : Bool) (k : Cone (Rew 1)) : List MergeG :=
  match readHeight k.body.target with
  | some es =>
    (prodCands (es.map (itemCands P b k.body.source.length))).map
      fun items => ⟨k.index, k.body.source.length, b, items⟩
  | none => []

/-- **The reading of a cone** in the leg `b`: the first candidate with this code that is
disjoint. -/
def readMergeG (b : Bool) (k : Cone (Rew 1)) : Option MergeG :=
  (mcands P b k).find? fun m => decide (m.cone P = some k) && decide (m.Disjoint P)

variable {P}

/-- A reading is disjoint and has the cone as its code. -/
theorem readMergeG_sound {b : Bool} {k : Cone (Rew 1)} {m : MergeG}
    (h : readMergeG P b k = some m) : m.cone P = some k ∧ m.Disjoint P := by
  have := List.find?_some h
  simpa using this

end Read

/-! ## Completeness of the reader -/

theorem mem_prodCands : {items : List MItem} → {cs : List (List MItem)} →
    List.Forall₂ (· ∈ ·) items cs → items ∈ prodCands cs
  | [], [], _ => by simp [prodCands]
  | x :: items, c :: cs, h => by
    obtain ⟨hx, h⟩ := List.forall₂_cons.mp h
    simp only [prodCands, List.mem_flatMap, List.mem_map]
    exact ⟨x, hx, items, mem_prodCands h, rfl⟩

theorem forall₂_mem_map {α : Type} : (l : List α) → (g : α → List α) → (∀ x ∈ l, x ∈ g x) →
    List.Forall₂ (· ∈ ·) l (l.map g)
  | [], _, _ => .nil
  | x :: l, g, h => .cons (h x (List.mem_cons_self ..))
      (forall₂_mem_map l g fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem atom3_none_of_atom2 {P : CheckedPres} {i : Nat} {c : Cospan (Rew 1)}
    (h : atom2 P i = some c) : atom3 P i = none := by
  unfold atom2 at h
  unfold atom3
  rcases hd : P.cones[i]? with _ | _ | d
  · simp [hd] at h
  · simp [hd] at h
  · simp only [hd] at h ⊢
    by_cases h2 : d.1 = 2
    · simp [asDim, h2]
    · simp [asDim, h2] at h

/-- A list of cones, shifted. -/
def shL (o : Nat) (r : List (Cone Rew0)) : List (Cone Rew0) := Rew.shift 1 [o] (Rew.mk r)

theorem readCone_shiftList (o : Nat) : (r : List (Cone Rew0)) →
    (shL o r).mapM readCone = (r.mapM readCone).map (List.map fun e => (e.1 + o, e.2))
  | [] => rfl
  | cone :: r => by
    rw [show shL o (cone :: r) = shL o [cone] ++ shL o r from rfl, List.mapM_append]
    have h1 := readCone_shift o cone
    have h1' : (shL o [cone]).mapM readCone = (readCone cone).map fun e => [(e.1 + o, e.2)] := h1
    rw [h1', readCone_shiftList o r]
    cases hc : readCone cone <;> cases hr : r.mapM readCone <;> simp [hc, hr]

variable {P : CheckedPres}

/-- Under the tagging checks, the target of the local cone of an item reads as its generator. -/
theorem piece_target (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {back : Bool}
    {it : MItem} {p : MPiece} (h : it.piece P back = some p) :
    p.off = it.off ∧
      (show List (Cone Rew0) from p.body.target.fwd).mapM readCone = some [(0, it.gen)] := by
  rcases it with ⟨o, i, hh⟩ | ⟨o, g, hts⟩
  · simp only [MItem.piece] at h
    split at h
    · rename_i c s t hc hst
      obtain rfl := Option.some.inj h
      obtain ⟨cone, hcone, hread⟩ := readEv_eq_readCone (hT _ _ hc)
      refine ⟨rfl, ?_⟩
      show (show List (Cone Rew0) from c.fwd).mapM readCone = _
      rw [hcone]
      rw [MItem.gen]; erw [List.mapM_cons, hread]; rfl
    · cases h
  · simp only [MItem.piece] at h
    split at h
    · rename_i A d hA hd
      split at h
      · rename_i k hk
        obtain rfl := Option.some.inj h
        refine ⟨rfl, ?_⟩
        have hr : readEv k.body.target = some (0, g) := by
          cases back
          · have := hT3 _ _ hA
            simp only [readEv3, Bool.false_eq_true, ↓reduceIte] at hk this
            rw [hk] at this
            simp at this
            exact this.1
          · have := hT3b _ _ hA
            simp only [readEv3, ↓reduceIte] at hk this
            rw [hk] at this
            simp at this
            exact this.1
        obtain ⟨cone, hcone, hread⟩ := readEv_eq_readCone hr
        show (show List (Cone Rew0) from k.body.target.fwd).mapM readCone = _
        rw [hcone]
        rw [MItem.gen]; erw [List.mapM_cons, hread]; rfl
      · cases h
    · cases h

theorem readHeight_splice (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {back : Bool} :
    (items : List MItem) → (ps : List MPiece) → items.mapM (MItem.piece P back) = some ps →
    (S : Nat) →
    (show List (Cone Rew0) from
      splice S S (ps.map fun p => (p.off, p.S, p.S, p.body.target.fwd))).mapM readCone =
      some (items.map fun it => (it.off, it.gen))
  | [], ps, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | it :: items, ps, h, S => by
    obtain ⟨p, ps', hp, hps, rfl⟩ := mapM_cons_some h
    obtain ⟨hoff, hread⟩ := piece_target hT hT3 hT3b hp
    have ih := readHeight_splice hT hT3 hT3b items ps' hps (S + p.S)
    have e : (show List (Cone Rew0) from
        splice S S ((p :: ps').map fun p => (p.off, p.S, p.S, p.body.target.fwd))) =
        (show List (Cone Rew0) from Rew.shift 1 [p.off + S - S] p.body.target.fwd) ++
          (show List (Cone Rew0) from
            splice (S + p.S) (S + p.S) (ps'.map fun p => (p.off, p.S, p.S, p.body.target.fwd))) :=
      rfl
    have e2 : (show List (Cone Rew0) from Rew.shift 1 [p.off + S - S] p.body.target.fwd) =
        shL p.off p.body.target.fwd := by
      rw [Nat.add_sub_cancel]; rfl
    have h3 : (shL p.off p.body.target.fwd).mapM readCone = some [(p.off, it.gen)] := by
      have h4 := readCone_shiftList p.off p.body.target.fwd
      erw [h4, hread]; simp
    rw [e, e2, List.mapM_append, h3]
    erw [ih]
    simp [hoff]

theorem mem_of_mapM {α β : Type} {f : α → Option β} : {l : List α} → {l' : List β} →
    l.mapM f = some l' → ∀ x ∈ l, ∃ y ∈ l', f x = some y
  | [], _, _, x, hx => absurd hx (by simp)
  | a :: l, l', h, x, hx => by
    obtain ⟨y, r, hy, hr, rfl⟩ := mapM_cons_some h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨z, hz, hfz⟩ := mem_of_mapM hr x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

/-- An item of a disjoint merge cone is among the candidates for its event. -/
theorem mem_itemCands {m : MergeG} {ps : List MPiece} (hps : m.pieces P = some ps)
    (hd : m.DisjointOf ps) {it : MItem} (hit : it ∈ m.items) :
    it ∈ itemCands P m.back m.n (it.off, it.gen) := by
  obtain ⟨p, hp, hpe⟩ := mem_of_mapM hps it hit
  obtain ⟨hinc, hlen, hlt⟩ := hd.2.1 p hp
  rcases it with ⟨o, i, h⟩ | ⟨o, g, hts⟩
  · simp only [MItem.piece] at hpe
    split at hpe
    · rename_i c s t hc hst
      obtain rfl := Option.some.inj hpe
      simp only [itemCands, MItem.off, MItem.gen, atom3_none_of_atom2 hc, List.mem_map,
        List.mem_range, MItem.ev.injEq, true_and]
      exact ⟨h, hlt h (by simp), rfl⟩
    · cases hpe
  · simp only [MItem.piece] at hpe
    split at hpe
    · rename_i A d hA hd3
      split at hpe
      · rename_i k hk
        obtain rfl := Option.some.inj hpe
        simp only [itemCands, MItem.off, MItem.gen, hA, hd3, List.mem_map, MItem.cell.injEq,
          true_and, exists_eq_right]
        rw [List.mem_sublistsLen]
        refine ⟨?_, by simpa [apply_ite List.length] using hlen⟩
        refine List.sublist_of_subperm_of_pairwise
          (List.Nodup.subperm hinc.nodup fun x hx => List.mem_range.mpr (hlt x hx)) hinc
          List.pairwise_lt_range
      · cases hpe
    · cases hpe

/-- **The code of a disjoint merge cone has a reading.** -/
theorem readMergeG_isSome (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {m : MergeG}
    {k : Cone (Rew 1)} (hm : m.cone P = some k) (hd : m.Disjoint P) :
    (readMergeG P m.back k).isSome := by
  obtain ⟨ps, hps, hdj⟩ := hd
  have hm' := hm
  simp only [MergeG.cone, hps] at hm
  obtain ⟨bd, hbd, rfl⟩ := Option.map_eq_some_iff.mp hm
  simp only [MergeG.bodyOf] at hbd
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hbd
  have hn : s.length = m.n := by
    rw [mapM_length hs]; simp [MergeG.srcOf]
  have ht := readHeight_splice hT hT3 hT3b m.items ps hps 0
  simp only [readMergeG, List.find?_isSome, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨m, ?_, hm', ⟨ps, hps, hdj⟩⟩
  simp only [mcands, readHeight, targetOf]
  erw [ht]
  simp only [List.mem_map, hn]
  refine ⟨m.items, mem_prodCands ?_, rfl⟩
  rw [List.map_map]
  exact forall₂_mem_map _ _ fun it hit => mem_itemCands hps hdj hit

end Diagram.Internal.Eval
