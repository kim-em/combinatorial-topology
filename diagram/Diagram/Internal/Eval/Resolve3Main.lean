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
  (`apply_keepB`, `apply_keepF`).

`SegFacts` holds what is left for one segment:

* `len`, `src`, `next`, `tgt`: the slice bookkeeping (the cone's source heights are the heights at
  its index; the heights after the segment are typed and end at the same word);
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

/-- **The checker-level facts of a segment**, the open part of the one-cospan lemma. -/
structure SegFacts (P : CheckedPres) (a b : Nat) (w : Word) (hs : List (List Event))
    (m m' : MergeG) : Prop where
  len : m.j + m.n ≤ hs.length
  src : m.src P = some ((hs.drop m.j).take m.n)
  next : seqOK P a b w (flat (mNext P m m' hs))
  tgt : seqApply P w (flat (mNext P m m' hs)) = seqApply P w (flat hs)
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
  rcases hF.pair with ⟨k, k', hk, hk', ht, hd, hd', hb, hb'⟩ | ⟨j, rfl, hd, hg, hb⟩ |
      ⟨j, rfl, hd', hg, hb'⟩
  · exact ⟨hok, hb, hb', hF.len, hF.src, src_isSome_of_disjoint hd', MergeG.sorts_of_disjoint hd,
      MergeG.sorts_of_disjoint hd', cellsOf hb hd, apply_of_target hT hT3 hT3b hb hb' hk hk' ht, hF.next,
      hF.tgt⟩
  · obtain ⟨ps, hps, hdj⟩ := id hd
    exact ⟨hok, hb, rfl, hF.len, hF.src, keep_src hps hg j true, MergeG.sorts_of_disjoint hd,
      keep_sorts hps hdj.1 hg j true, cellsOf hb hd, apply_keepB hb hg j, hF.next, hF.tgt⟩
  · obtain ⟨ps, hps, hdj⟩ := hd'
    refine ⟨hok, rfl, hb', hF.len, hF.src, src_isSome_of_disjoint ⟨ps, hps, hdj⟩,
      keep_sorts hps hdj.1 hg j false, MergeG.sorts_of_disjoint ⟨ps, hps, hdj⟩, ?_,
      apply_keepF hb' hg j, hF.next, hF.tgt⟩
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
    ⟨mCospOK_of_facts hT hT3 hT3b hok h1, segsOK_of_facts hT hT3 hT3b h1.next h2⟩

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
