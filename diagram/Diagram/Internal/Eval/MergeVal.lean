module

public import Diagram.Internal.Eval.CtrG
public import Diagram.Internal.Eval.GSort

/-!
# Diagram.Internal.Eval.MergeVal — the value of a cospan of merge cones (PLAN §7.1 K1)

A cospan of a 3-diagram whose legs are one merge cone each (`Eval.CtrG`), a forward cone `m`
and a backward cone `m'` with the same index, replaces the `m.n` source heights of `m` by the
`m'.n` source heights of `m'`. Its singular slice contains the apexes of the 3-cells, so it has
no value of its own. The value of the cospan goes through the canonical orders instead:

  flat (src m) → canon m → canon' m = canon m' ← flat (src m')

* the first and last arrows are **sorts** (`Eval.GSort`): the flat source order (heights bottom
  to top, each right to left) is sorted by item, right to left. An event's key is the position
  of its item (`heightAtK`, `MergeG.srcK`). `MergeG.Sorts` says the sort is valid and ends at
  `canon` (decidable). Under it, every intermediate list is typed.
* the middle arrow is the 3-cells, as 3-events (`MergeG.cells`, `Gens3.evalSeq3`).

* `MCospOK`: a merge cospan is typed on the heights `hs`. It is decidable; the conditions that
  follow from the typing of a checked 3-diagram (the sorts and the 3-cells) are part of it.
* `MCospOK.next`: the heights after the cospan.
* `Gens3.mergeVal`: **the value of a merge cospan**, the composite above, in the context of the
  heights below and above the cone (`inCtx`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

section Keys

variable (P : CheckedPres)

/-- The events of source height `k`, at their offsets in its source word, keyed by the position
of their item (`q` for the first piece). -/
def heightAtK (k : Nat) : Nat → Nat → Nat → List MPiece → List KEv
  | _, _, _, [] => []
  | q, S, L, p :: ps =>
    let rest := heightAtK k (q + 1) (S + p.S) (L + (p.regPart P k).1) ps
    match p.evAt k with
    | some e => ((p.off + L - S + e.1, e.2), q) :: rest
    | none => rest

theorem heightAtK_fst (k : Nat) : (q S L : Nat) → (ps : List MPiece) →
    (heightAtK P k q S L ps).map Prod.fst = heightAt P k S L ps
  | _, _, _, [] => rfl
  | q, S, L, p :: ps => by
    have ih := heightAtK_fst k (q + 1) (S + p.S) (L + (p.regPart P k).1) ps
    rcases hk : p.evAt k with _ | e <;> simp [heightAtK, heightAt, hk, ih]

namespace MergeG

variable (m : MergeG)

/-- The flat source order of a merge cone, keyed by item, given its pieces. -/
def srcKOf (ps : List MPiece) : List KEv :=
  ((List.range m.n).map fun k => (heightAtK P k 0 0 0 ps).reverse).flatten

/-- The flat source order of a merge cone, keyed by item. -/
def srcK : List KEv :=
  match m.pieces P with
  | some ps => m.srcKOf P ps
  | none => []

theorem srcKOf_fst (ps : List MPiece) : (m.srcKOf P ps).map Prod.fst = flat (m.srcOf P ps) := by
  simp only [srcKOf, flat, srcOf, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [List.map_reverse, heightAtK_fst]

theorem srcK_fst {src : List (List Event)} (h : m.src P = some src) :
    (m.srcK P).map Prod.fst = flat src := by
  simp only [MergeG.src] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [srcK, hps, srcKOf_fst]

/-- **The sort of a merge cone is valid**: each insertion moves an event only past events of
items to its right, and the sort ends at the canonical order. -/
def Sorts : Prop := SortOK P (m.srcK P) ∧ (sortK P (m.srcK P)).map Prod.fst = m.canon P

instance : Decidable (m.Sorts P) := by unfold Sorts; infer_instance

end MergeG

end Keys

/-! ## Merge cospans -/

section Cosp

variable (P : CheckedPres)

/-- The heights after a merge cospan: the source heights of `m` replaced by those of `m'`. -/
def mNext (m m' : MergeG) (hs : List (List Event)) : List (List Event) :=
  hs.take m.j ++ ((m'.src P).getD [] ++ hs.drop (m.j + m.n))

/-- **A merge cospan is typed** on the heights `hs` on `w`: a forward cone `m` at position `m.j`
and a backward cone `m'`; the source heights of `m` are those of `hs` at its position; both
sorts are valid; the 3-cells are typed on the canonical order of `m`, on the word below the cone,
and end at the canonical order of `m'`; and the heights after the cospan are typed and end at the
same word. The index of `m'` is not used: in a cospan with several cones it is its position in the
regular slice above (`Eval.MergeSeg`). -/
structure MCospOK (a b : Nat) (w : Word) (hs : List (List Event)) (m m' : MergeG) : Prop where
  ok : seqOK P a b w (flat hs)
  back : m.back = false
  back' : m'.back = true
  len : m.j + m.n ≤ hs.length
  src : m.src P = some ((hs.drop m.j).take m.n)
  src' : (m'.src P).isSome
  sorts : m.Sorts P
  sorts' : m'.Sorts P
  cells : seq3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P) (m.cells P)
  apply : seq3Apply P (m.canon P) (m.cells P) = m'.canon P
  next : seqOK P a b w (flat (mNext P m m' hs))
  tgt : seqApply P w (flat (mNext P m m' hs)) = seqApply P w (flat hs)

theorem mCospOK_iff (a b : Nat) (w : Word) (hs : List (List Event)) (m m' : MergeG) :
    MCospOK P a b w hs m m' ↔ seqOK P a b w (flat hs) ∧ m.back = false ∧ m'.back = true ∧
      m.j + m.n ≤ hs.length ∧ m.src P = some ((hs.drop m.j).take m.n) ∧ (m'.src P).isSome ∧
      m.Sorts P ∧ m'.Sorts P ∧
      seq3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P) (m.cells P) ∧
      seq3Apply P (m.canon P) (m.cells P) = m'.canon P ∧
      seqOK P a b w (flat (mNext P m m' hs)) ∧
      seqApply P w (flat (mNext P m m' hs)) = seqApply P w (flat hs) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

instance (a b : Nat) (w : Word) (hs : List (List Event)) (m m' : MergeG) :
    Decidable (MCospOK P a b w hs m m') :=
  decidable_of_iff _ (mCospOK_iff P a b w hs m m').symm

/-- The code of a merge cospan. -/
def mCode (m m' : MergeG) : Option (Cospan (Rew 2)) :=
  match m.cone P, m'.cone P with
  | some k, some k' => some ⟨Rew.mk [k], Rew.mk [k']⟩
  | _, _ => none

variable {P}

namespace MCospOK

variable {a b : Nat} {w : Word} {hs : List (List Event)} {m m' : MergeG}
  (h : MCospOK P a b w hs m m')

include h

/-- The source heights of `m'`. -/
theorem src'_eq : m'.src P = some ((m'.src P).getD []) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.src'
  rw [hx]; rfl

omit h in
theorem flat_split : flat hs = flat (hs.take m.j) ++
    (flat ((hs.drop m.j).take m.n) ++ flat (hs.drop (m.j + m.n))) := by
  rw [← flat_append, ← flat_append]
  congr 1
  conv_lhs => rw [← List.take_append_drop m.j hs, ← List.take_append_drop m.n (hs.drop m.j)]
  rw [List.drop_drop]

omit h in
theorem flat_next : flat (mNext P m m' hs) = flat (hs.take m.j) ++
    (flat ((m'.src P).getD []) ++ flat (hs.drop (m.j + m.n))) := by
  simp only [mNext, flat_append]

theorem ok₁ : seqOK P a b w (flat (hs.take m.j)) :=
  ((seqOK_append P).mp ((MCospOK.flat_split (hs := hs) (m := m)) ▸ h.ok)).1

theorem okX : seqOK P a b (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) :=
  ((seqOK_append P).mp ((seqOK_append P).mp ((MCospOK.flat_split (hs := hs) (m := m)) ▸ h.ok)).2).1

theorem ok₂ : seqOK P a b (seqApply P (seqApply P w (flat (hs.take m.j)))
    (flat ((hs.drop m.j).take m.n))) (flat (hs.drop (m.j + m.n))) :=
  ((seqOK_append P).mp ((seqOK_append P).mp ((MCospOK.flat_split (hs := hs) (m := m)) ▸ h.ok)).2).2

theorem okX' : seqOK P a b (seqApply P w (flat (hs.take m.j))) (flat ((m'.src P).getD [])) :=
  ((seqOK_append P).mp ((seqOK_append P).mp ((MCospOK.flat_next (P := P) (hs := hs) (m := m) (m' := m')) ▸ h.next)).2).1

end MCospOK

end Cosp

namespace Gens3

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens3 P B)

/-- **The sort of a merge cone** as a reordering: from its flat source order to its canonical
order. -/
noncomputable def sortIso {a b : Nat} (w : Word) {m : MergeG} {src : List (List Event)}
    (hsrc : m.src P = some src) (hm : m.Sorts P) :
    G.toGens2G.GSteps a b w (flat src) (m.canon P) :=
  (Gens2G.GSteps.ofEq (m.srcK_fst P hsrc).symm).trans
    ((Gens2G.sortSteps (G := G.toGens2G) (m.srcK P) w hm.1).trans (Gens2G.GSteps.ofEq hm.2))

variable {a b : Nat} {w F : Word} {hs : List (List Event)} {m m' : MergeG}

include G in
/-- The canonical word between the two legs: the word after the cone. -/
theorem mid_tgt (h : MCospOK P a b w hs m m') :
    seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((m'.src P).getD [])) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) := by
  have s := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src
    h.sorts
  have s' := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src'_eq
    h.sorts'
  rw [← s'.tgt h.okX', ← h.apply, h.cells.apply_tgt, s.tgt h.okX]

include G in
theorem next_tgt (h : MCospOK P a b w hs m m') :
    seqApply P w (flat (mNext P m m' hs)) = seqApply P w (flat hs) := by
  rw [(MCospOK.flat_next (P := P) (hs := hs) (m := m) (m' := m')), (MCospOK.flat_split (hs := hs) (m := m)), seqApply_append, seqApply_append, seqApply_append,
    seqApply_append, G.mid_tgt h]

/-- The value of the cone part of a merge cospan, on the word below the cone. -/
noncomputable def mergeMid (h : MCospOK P a b w hs m m') :
    G.evalSeqTo a b (seqApply P w (flat (hs.take m.j))) _ (flat ((hs.drop m.j).take m.n))
        h.okX rfl ⟶
      G.evalSeqTo a b (seqApply P w (flat (hs.take m.j))) _ (flat ((m'.src P).getD []))
        h.okX' (G.mid_tgt h) :=
  have s := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src
    h.sorts
  have s' := G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src'_eq
    h.sorts'
  have hc := h.cells
  (s.iso h.okX rfl).hom ≫
    G.evalSeq3 (m.canon P) (s.ok h.okX) ((s.tgt h.okX).trans rfl) (m.cells P) hc ≫
    eqToHom (G.evalSeqTo_congr h.apply _ (s'.ok h.okX') _
      ((s'.tgt h.okX').trans (G.mid_tgt h))) ≫
    (s'.iso h.okX' (G.mid_tgt h)).inv

/-- **The value of a merge cospan**: the sort of the forward cone, its 3-cells, and the inverse
of the sort of the backward cone, in the context of the heights below and above. -/
noncomputable def mergeVal (h : MCospOK P a b w hs m m') (hF : seqApply P w (flat hs) = F) :
    G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (mNext P m m' hs)) h.next
        (h.tgt.trans hF) :=
  have hF₂ : seqApply P (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) (flat (hs.drop (m.j + m.n))) = F := by
    rw [← hF, (MCospOK.flat_split (hs := hs) (m := m)), seqApply_append, seqApply_append]
  eqToHom (G.evalSeqTo_congr (MCospOK.flat_split (hs := hs) (m := m)) _ (Gens2G.ctx_ok h.ok₁ rfl h.okX rfl h.ok₂) _
      (Gens2G.ctx_tgt rfl rfl hF₂)) ≫
    G.inCtx h.ok₁ rfl h.okX rfl h.ok₂ hF₂ h.okX' (G.mid_tgt h) (G.mergeMid h) ≫
    eqToHom (G.evalSeqTo_congr (MCospOK.flat_next (P := P) (hs := hs) (m := m) (m' := m')).symm _ _ _ _)

end Gens3

end Diagram.Internal.Eval
