module

public import Diagram.Internal.Eval.Order
public import Diagram.Internal.Eval.Eval
public import Mathlib.Data.List.Sort

/-!
# Diagram.Internal.Eval.Schedule — any order of the events of a height

A height is a list of `n` events, left to right, with disjoint blocks. It is given by a base
offset `c`, the generator `ev m` of each event, and the length `gap m` of the gap after its
block. A state `d` records which events are done. In state `d`, event `m` sits at offset
`c + off d m`, past the blocks to its left (their targets if done, their sources if not) and their
gaps.

A schedule is a list of event indices. `sched d L` performs them in order, each at its offset in
the current state. Every typed schedule of all `n` events has the value of the right-to-left
schedule (`steps_sched`), which is the order `flat` uses (`sched_rtl`). The proof sorts the
schedule by insertion. Each step swaps two adjacent events with disjoint blocks (`evalSeq_swap`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe w v u

variable {P : CheckedPres}

/-! ## Directed equality of event lists -/

section Steps

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- If `es` is typed on `w`, so is `es'`, and it has the same value and final word. -/
def Steps (a b : Nat) (w : Word) (es es' : List Event) : Prop :=
  ∀ h : seqOK P a b w es, ∃ (h' : seqOK P a b w es') (e : seqApply P w es = seqApply P w es'),
    G.evalSeq a b w es h ≫ eqToHom (G.evalW_congr e _ _) = G.evalSeq a b w es' h'

theorem Steps.refl {a b : Nat} (w : Word) (es : List Event) : Steps G a b w es es :=
  fun h => ⟨h, rfl, by simp⟩

theorem Steps.trans {a b : Nat} {w : Word} {es es' es'' : List Event}
    (h₁ : Steps G a b w es es') (h₂ : Steps G a b w es' es'') : Steps G a b w es es'' := by
  intro h
  obtain ⟨h', e, v⟩ := h₁ h
  obtain ⟨h'', e', v'⟩ := h₂ h'
  refine ⟨h'', e.trans e', ?_⟩
  rw [← v', ← v, Category.assoc, eqToHom_trans]

theorem Steps.cons {a b : Nat} {w : Word} (x : Event) {es es' : List Event}
    (h : Steps G a b (evApply P w x) es es') : Steps G a b w (x :: es) (x :: es') := by
  rintro ⟨hx₁, hx₂⟩
  obtain ⟨h', e, v⟩ := h hx₂
  refine ⟨⟨hx₁, h'⟩, e, ?_⟩
  exact (Category.assoc _ _ _).trans (congrArg (G.evalEv a b w x hx₁ ≫ ·) v)

/-- The value of a list on two equal words. -/
theorem evalSeq_congr_word {a b : Nat} {w w' : Word} (e : w = w') (es : List Event)
    (h : seqOK P a b w es) (h' : seqOK P a b w' es) :
    G.evalSeq a b w es h = eqToHom (G.evalW_congr e _ _) ≫ G.evalSeq a b w' es h' ≫
      eqToHom (G.evalW_congr (by rw [e]) _ _) := by
  subst e; simp

/-- **Swapping the first two events**, when the second lies right of the first's target block. -/
theorem Steps.swap {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ k₃ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : k₁ + t₁.cospans.length ≤ k₂) (hk₃ : k₃ + t₁.cospans.length = k₂ + s₁.cospans.length)
    (rest : List Event) :
    Steps G a b w ((k₁, i₁) :: (k₂, i₂) :: rest) ((k₃, i₂) :: (k₁, i₁) :: rest) := by
  intro h
  have h' : seqOK P a b w ([(k₁, i₁), (k₂, i₂)] ++ rest) := h
  have hp := ((seqOK_append P).mp h').1
  have hr := ((seqOK_append P).mp h').2
  have ht := swap_tgt hst₁ hst₂ hk hk₃ hp
  have hq := swap_ok hst₁ hst₂ hk hk₃ hp
  have hr' : seqOK P a b (seqApply P w [(k₃, i₂), (k₁, i₁)]) rest := ht ▸ hr
  have hn : seqOK P a b w ([(k₃, i₂), (k₁, i₁)] ++ rest) := (seqOK_append P).mpr ⟨hq, hr'⟩
  have e : seqApply P w ([(k₁, i₁), (k₂, i₂)] ++ rest) =
      seqApply P w ([(k₃, i₂), (k₁, i₁)] ++ rest) := by
    rw [seqApply_append, seqApply_append, ht]
  refine ⟨hn, e, ?_⟩
  change G.evalSeq a b w ([(k₁, i₁), (k₂, i₂)] ++ rest) h' ≫ _ =
    G.evalSeq a b w ([(k₃, i₂), (k₁, i₁)] ++ rest) hn
  rw [G.evalSeq_append, G.evalSeq_append, ← G.evalSeq_swap hst₁ hst₂ hk hk₃ hp hq,
    evalSeq_congr_word G ht rest _ hr']
  simp only [Category.assoc, eqToHom_trans]

end Steps

/-! ## Heights and schedules -/

/-- The length of the source of a generator. -/
def srcLen (P : CheckedPres) (i : Nat) : Nat :=
  match bd2 P .cell i with
  | some (s, _) => s.cospans.length
  | none => 0

/-- The length of the target of a generator. -/
def tgtLen (P : CheckedPres) (i : Nat) : Nat :=
  match bd2 P .cell i with
  | some (_, t) => t.cospans.length
  | none => 0

theorem srcLen_eq {i : Nat} {s t : Diag 1} (h : bd2 P .cell i = some (s, t)) :
    srcLen P i = s.cospans.length := by simp [srcLen, h]

theorem tgtLen_eq {i : Nat} {s t : Diag 1} (h : bd2 P .cell i = some (s, t)) :
    tgtLen P i = t.cospans.length := by simp [tgtLen, h]

variable (P) (ev gap : Nat → Nat)

/-- The length of block `j` in state `d`. -/
def blkLen (d : Nat → Bool) (j : Nat) : Nat := if d j then tgtLen P (ev j) else srcLen P (ev j)

/-- The offset of event `m` in state `d`, from the start of the height. -/
def off (d : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => off d m + blkLen P ev d m + gap m

variable (c : Nat)

/-- The events of a schedule. -/
def sched : (Nat → Bool) → List Nat → List Event
  | _, [] => []
  | d, m :: L => (c + off P ev gap d m, ev m) :: sched (Function.update d m true) L

variable {P ev gap}

theorem off_le {d : Nat → Bool} {m m' : Nat} (h : m < m') :
    off P ev gap d m + blkLen P ev d m ≤ off P ev gap d m' := by
  induction m' with
  | zero => omega
  | succ m' ih =>
    simp only [off]
    rcases Nat.lt_or_ge m m' with h' | h'
    · have := ih h'; omega
    · obtain rfl : m = m' := by omega
      omega

theorem off_congr {d d' : Nat → Bool} : ∀ {m : Nat}, (∀ j < m, d j = d' j) →
    off P ev gap d m = off P ev gap d' m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [off, blkLen]
    rw [off_congr (m := m) (fun j hj => h j (by omega)), h m (by omega)]

theorem off_update_ge {d : Nat → Bool} {j m : Nat} (h : m ≤ j) (v : Bool) :
    off P ev gap (Function.update d j v) m = off P ev gap d m :=
  off_congr fun j' hj' => by rw [Function.update_of_ne (by omega)]

theorem off_update_lt {d : Nat → Bool} {j : Nat} (hd : d j = false) :
    ∀ {m : Nat}, j < m → off P ev gap (Function.update d j true) m + srcLen P (ev j) =
      off P ev gap d m + tgtLen P (ev j)
  | 0, h => absurd h (by omega)
  | m + 1, h => by
    simp only [off, blkLen]
    rcases Nat.lt_or_ge j m with h' | h'
    · have := off_update_lt hd h'
      rw [Function.update_of_ne (by omega)]; omega
    · obtain rfl : j = m := by omega
      rw [Function.update_self, off_update_ge (le_refl _), hd]; simp; omega

/-! ## Sorting a schedule -/

section Sorting

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- A typed event has declared boundaries. -/
theorem bd2_of_seqOK {a b : Nat} {w : Word} {e : Event} {es : List Event}
    (h : seqOK P a b w (e :: es)) : ∃ s t, bd2 P .cell e.2 = some (s, t) := by
  obtain ⟨s, t, -, -, hst, -⟩ := h.1
  exact ⟨s, t, hst⟩

/-- **Inserting an event into a descending schedule.** -/
theorem steps_insert {a b : Nat} (x : Nat) :
    ∀ (L : List Nat) (d : Nat → Bool) (w : Word), d x = false → x ∉ L →
      Steps G a b w (sched P ev gap c d (x :: L))
        (sched P ev gap c d (L.orderedInsert (· ≥ ·) x))
  | [], d, w, _, _ => by rw [List.orderedInsert_nil]; exact Steps.refl G w _
  | y :: L, d, w, hd, hx => by
    simp only [List.mem_cons, not_or] at hx
    rw [List.orderedInsert_cons]
    split
    · exact Steps.refl G w _
    · rename_i hxy
      have hlt : x < y := by omega
      refine Steps.trans G (es' := (c + off P ev gap d y, ev y) :: (c + off P ev gap d x, ev x) ::
          sched P ev gap c (Function.update (Function.update d x true) y true) L) ?_ ?_
      · intro h
        obtain ⟨s₁, t₁, hst₁⟩ := bd2_of_seqOK h
        obtain ⟨s₂, t₂, hst₂⟩ := bd2_of_seqOK h.2
        simp only at hst₁ hst₂
        have h₁ := off_le (P := P) (ev := ev) (gap := gap) (d := Function.update d x true) hlt
        have h₂ := off_update_lt (P := P) (ev := ev) (gap := gap) hd hlt
        simp only [blkLen, Function.update_self, ite_true, off_update_ge (le_refl x)] at h₁
        rw [tgtLen_eq hst₁] at h₁
        rw [srcLen_eq hst₁, tgtLen_eq hst₁] at h₂
        exact Steps.swap G (k₁ := c + off P ev gap d x)
          (k₂ := c + off P ev gap (Function.update d x true) y) (k₃ := c + off P ev gap d y)
          hst₁ hst₂ (by omega) (by omega) _ h
      · rw [Function.update_comm (show x ≠ y by omega)]
        have hx' : off P ev gap (Function.update d y true) x = off P ev gap d x :=
          off_update_ge (by omega) true
        have := Steps.cons G (c + off P ev gap d y, ev y) (steps_insert (a := a) (b := b) x L (Function.update d y true)
          (evApply P w (c + off P ev gap d y, ev y))
          (by rw [Function.update_of_ne (by omega)]; exact hd) hx.2)
        simp only [sched, hx'] at this ⊢
        exact this

/-- **Sorting a schedule** into descending order keeps its value. -/
theorem steps_sort {a b : Nat} : ∀ (L : List Nat) (d : Nat → Bool) (w : Word), L.Nodup →
    (∀ x ∈ L, d x = false) →
    Steps G a b w (sched P ev gap c d L) (sched P ev gap c d (L.insertionSort (· ≥ ·)))
  | [], _, w, _, _ => by rw [List.insertionSort_nil]; exact Steps.refl G w _
  | x :: L, d, w, hn, hd => by
    simp only [List.nodup_cons] at hn
    rw [List.insertionSort_cons]
    refine Steps.trans G (Steps.cons G _ (steps_sort (a := a) (b := b) L _ _ hn.2 (fun y hy => ?_))) ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hn.1 hy)]; exact hd y (by simp [hy])
    · exact steps_insert (G := G) (c := c) x (L.insertionSort (· ≥ ·)) d w (hd x (by simp))
        (fun hm => hn.1 ((List.perm_insertionSort _ L).mem_iff.mp hm))

end Sorting

/-! ## A height as a schedule -/

section Height

variable (P)

/-- The generator of event `m` of a height. -/
def evOf (es : List Event) (m : Nat) : Nat := (es.getD m (0, 0)).2

/-- The gap after the source block of event `m` of a height. -/
def gapOf (es : List Event) (m : Nat) : Nat :=
  (es.getD (m + 1) (0, 0)).1 - (es.getD m (0, 0)).1 - srcLen P (evOf es m)

/-- The offset of the first event of a height. -/
def baseOf (es : List Event) : Nat := (es.getD 0 (0, 0)).1

/-- The source blocks of a height are disjoint and left to right. -/
def Sep (es : List Event) : Prop :=
  ∀ m < es.length - 1, (es.getD m (0, 0)).1 + srcLen P (evOf es m) ≤ (es.getD (m + 1) (0, 0)).1

instance (es : List Event) : Decidable (Sep P es) := by unfold Sep; infer_instance

variable {P}

/-- Before any event is done, each event sits at its source offset. -/
theorem off_none {es : List Event} (hs : Sep P es) : ∀ m < es.length,
    baseOf es + off P (evOf es) (gapOf P es) (fun _ => false) m = (es.getD m (0, 0)).1
  | 0, _ => by simp [baseOf, off]
  | m + 1, hm => by
    have ih := off_none hs m (by omega)
    have := hs m (by omega)
    simp only [off, blkLen, Bool.false_eq_true, ite_false, gapOf]
    omega

theorem sched_desc (ev gap : Nat → Nat) (c : Nat) : ∀ (m : Nat) (d : Nat → Bool),
    (∀ j < m, d j = false) →
    sched P ev gap c d (List.range m).reverse =
      (List.range m).reverse.map fun j => (c + off P ev gap (fun _ => false) j, ev j)
  | 0, _, _ => rfl
  | m + 1, d, hd => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      sched, List.map_cons, sched_desc ev gap c m (Function.update d m true) (fun j hj => by
        rw [Function.update_of_ne (by omega)]; exact hd j (by omega)),
      off_congr (d' := fun _ => false) (fun j hj => hd j (by omega))]

/-- The right-to-left schedule of a height is the reversed height, the order of `flat`. -/
theorem sched_rtl {es : List Event} (hs : Sep P es) :
    sched P (evOf es) (gapOf P es) (baseOf es) (fun _ => false) (List.range es.length).reverse =
      es.reverse := by
  rw [sched_desc _ _ _ _ _ (fun _ _ => rfl), List.map_reverse]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < es.length := by simpa using h₁
  rw [off_none hs i hi, evOf]
  simp [hi]

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- **Order independence.** Any typed schedule of all the events of a height, each at its
offset in the current word, has the value of the height applied right to left. -/
theorem steps_sched {a b : Nat} {w : Word} {es : List Event} (hs : Sep P es) {σ : List Nat}
    (hσ : σ.Perm (List.range es.length)) :
    Steps G a b w (sched P (evOf es) (gapOf P es) (baseOf es) (fun _ => false) σ) es.reverse := by
  have hsort : σ.insertionSort (· ≥ ·) = (List.range es.length).reverse := by
    refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_insertionSort _ _) ?_
      ((List.perm_insertionSort _ σ).trans (hσ.trans (List.reverse_perm _).symm))
    rw [List.pairwise_reverse]
    exact (List.pairwise_lt_range).imp fun h => Nat.le_of_lt h
  have := steps_sort (G := G) (ev := evOf es) (gap := gapOf P es) (c := baseOf es) (a := a)
    (b := b) σ (fun _ => false) w (hσ.nodup_iff.mpr List.nodup_range) (fun _ _ => rfl)
  rwa [hsort, sched_rtl hs] at this

end Height

end Diagram.Internal.Eval
