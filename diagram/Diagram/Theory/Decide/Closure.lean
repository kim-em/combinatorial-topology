module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Dedup

/-!
# Diagram.Theory.Decide.Closure — deciding a finite symmetric rewriting class (PLAN §7.2 N5)

A *move function* `nbrs : α → List α` lists the diagrams one generating move away.  When it is
symmetric (`Symm nbrs`: every move can be undone by a move), its reflexive–transitive closure
`Reach nbrs` is an equivalence relation.  Here the class of `x` is explored breadth first, and the
exploration is accepted only with a checked certificate that the explored list is closed under
moves (`closedB`).  From that certificate:

* `mem_explore` (**soundness**): every explored element is reachable from `x`;
* `mem_of_closed` (**completeness**): a closed list containing `x` contains every element reachable
  from `x`;
* `decEquiv_spec`: `decEquiv fuel x y = some b` decides `Reach nbrs x y`;
* `not_reach_of_refutes`: the same certificate for a list found by any other search;
* `nf`: the least element of the class under an injective key into `List ℕ`, with
  `reach_nf` (the normalising path exists), `nf_eq_iff` (`nf x = nf y ↔ Reach nbrs x y`) and
  `nf_nf` (idempotence).

The exploration needs no termination proof: `fuel` bounds the rounds, and running out of fuel
gives `none` (inconclusive), never a wrong answer.  Classes are finite in the fragments used here
(planar interchange and positive braid relations preserve the multiset of generators), so the
cost is the size of the class: exponential in the worst case, as N4 allows.
-/

@[expose] public section

namespace Diagram.Decide.Closure

variable {α : Type} (nbrs : α → List α)

/-- One move. -/
def Move (x y : α) : Prop := y ∈ nbrs x

/-- Reachability by moves. -/
abbrev Reach : α → α → Prop := Relation.ReflTransGen (Move nbrs)

/-- Every move can be undone by a move. -/
def Symm : Prop := ∀ x y, y ∈ nbrs x → x ∈ nbrs y

variable {nbrs}

theorem Reach.symm (h : Symm nbrs) {x y : α} (r : Reach nbrs x y) : Reach nbrs y x := by
  induction r with
  | refl => exact .refl
  | tail _ m ih => exact .head (h _ _ m) ih

/-- Under `Symm`, `Reach` is an equivalence relation. -/
theorem reach_equivalence (h : Symm nbrs) : Equivalence (Reach nbrs) :=
  ⟨fun _ => .refl, fun r => r.symm h, fun r s => r.trans s⟩

variable (nbrs) [DecidableEq α]

/-- One round: append the new neighbours of the explored elements. -/
def grow (S : List α) : List α :=
  S ++ ((S.flatMap nbrs).filter (fun y => decide (y ∉ S))).dedup

/-- At most `fuel` rounds of `grow`, stopping when a round adds nothing. -/
def explore : Nat → List α → List α
  | 0, S => S
  | k + 1, S => let T := grow nbrs S; if T.length = S.length then S else explore k T

/-- The certificate: every move from an element of `S` stays in `S`. -/
def closedB (S : List α) : Bool := S.all fun x => (nbrs x).all fun y => decide (y ∈ S)

variable {nbrs}

theorem closedB_spec {S : List α} (h : closedB nbrs S = true) {x y : α} (hx : x ∈ S)
    (hy : y ∈ nbrs x) : y ∈ S := by
  simp only [closedB, List.all_eq_true, decide_eq_true_eq] at h
  exact h x hx y hy

theorem mem_grow {x : α} {S : List α} (hS : ∀ z ∈ S, Reach nbrs x z) :
    ∀ z ∈ grow nbrs S, Reach nbrs x z := by
  intro z hz
  simp only [grow, List.mem_append, List.mem_dedup, List.mem_filter, List.mem_flatMap] at hz
  rcases hz with hz | ⟨⟨w, hw, hz⟩, _⟩
  · exact hS z hz
  · exact (hS w hw).tail hz

/-- **Soundness**: every explored element is reachable from the start. -/
theorem mem_explore {x : α} : ∀ (k : Nat) (S : List α), (∀ z ∈ S, Reach nbrs x z) →
    ∀ z ∈ explore nbrs k S, Reach nbrs x z
  | 0, _, hS => hS
  | k + 1, S, hS => by
    simp only [explore]
    split
    · exact hS
    · exact mem_explore k _ (mem_grow hS)

theorem mem_explore_start : ∀ (k : Nat) (S : List α) {x : α}, x ∈ S → x ∈ explore nbrs k S
  | 0, _, _, h => h
  | k + 1, S, x, h => by
    simp only [explore]
    split
    · exact h
    · exact mem_explore_start k _ (List.mem_append_left _ h)

/-- **Completeness**: a closed list contains everything reachable from its elements. -/
theorem mem_of_closed {S : List α} (hc : closedB nbrs S = true) {x y : α} (hx : x ∈ S)
    (r : Reach nbrs x y) : y ∈ S := by
  induction r with
  | refl => exact hx
  | tail _ m ih => exact closedB_spec hc ih m

variable (nbrs) in
/-- The explored class of `x`. -/
def cls (fuel : Nat) (x : α) : List α := explore nbrs fuel [x]

theorem reach_of_mem_cls {fuel : Nat} {x y : α} (h : y ∈ cls nbrs fuel x) : Reach nbrs x y :=
  mem_explore _ _ (by simp only [List.mem_singleton]; rintro _ rfl; exact .refl) _ h

theorem mem_cls_self (fuel : Nat) (x : α) : x ∈ cls nbrs fuel x :=
  mem_explore_start _ _ (List.mem_singleton_self x)

theorem mem_cls_iff {fuel : Nat} {x y : α} (hc : closedB nbrs (cls nbrs fuel x) = true) :
    y ∈ cls nbrs fuel x ↔ Reach nbrs x y :=
  ⟨reach_of_mem_cls, mem_of_closed hc (mem_cls_self _ _)⟩

variable (nbrs)

/-- Decide `Reach nbrs x y` within `fuel` rounds: `none` if the class of `x` was not closed. -/
def decEquiv (fuel : Nat) (x y : α) : Option Bool :=
  let S := cls nbrs fuel x
  if closedB nbrs S then some (decide (y ∈ S)) else none

variable {nbrs}

/-- **Decision**: a conclusive answer is correct, both ways. -/
theorem decEquiv_spec {fuel : Nat} {x y : α} {b : Bool} (h : decEquiv nbrs fuel x y = some b) :
    (b = true ↔ Reach nbrs x y) := by
  simp only [decEquiv] at h
  split at h
  · rename_i hc
    cases h
    rw [decide_eq_true_iff]
    exact mem_cls_iff hc
  · cases h

variable (nbrs) in
/-- A refutation certificate from any explored list `S` (for example one found by a faster
search): `S` is closed, contains `x`, and misses `y`. -/
def refutes (S : List α) (x y : α) : Bool :=
  closedB nbrs S && decide (x ∈ S) && decide (y ∉ S)

/-- A refutation certificate is correct. -/
theorem not_reach_of_refutes {S : List α} {x y : α} (h : refutes nbrs S x y = true) :
    ¬ Reach nbrs x y := by
  simp only [refutes, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fun r => h.2 (mem_of_closed h.1.1 h.1.2 r)

/-! ## Normal forms: the least element of the class -/

/-- The element of `x :: S` with the least key (the first one, among equal keys). -/
def minBy (key : α → List Nat) (x : α) : List α → α
  | [] => x
  | y :: S => minBy key (if key y < key x then y else x) S

omit [DecidableEq α] in
theorem minBy_mem (key : α → List Nat) : ∀ (x : α) (S : List α), minBy key x S ∈ x :: S
  | x, [] => List.mem_singleton_self x
  | x, y :: S => by
    by_cases h : key y < key x
    · have := minBy_mem key y S
      simp only [minBy, h, ↓reduceIte]
      exact List.mem_cons_of_mem _ this
    · have := minBy_mem key x S
      simp only [minBy, h, ↓reduceIte]
      rcases List.mem_cons.mp this with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

omit [DecidableEq α] in
theorem minBy_le (key : α → List Nat) : ∀ (x : α) (S : List α), ∀ z ∈ x :: S,
    key (minBy key x S) ≤ key z
  | x, [], z, hz => by
    rw [List.mem_singleton.mp hz]; exact le_refl _
  | x, y :: S, z, hz => by
    by_cases h : key y < key x
    · have ih := minBy_le key y S
      simp only [minBy, h, ↓reduceIte]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_trans (ih _ List.mem_cons_self) (le_of_lt h)
      · exact ih z hz
    · have ih := minBy_le key x S
      simp only [minBy, h, ↓reduceIte]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ih _ List.mem_cons_self
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_trans (ih _ List.mem_cons_self) (not_lt.mp h)
      · exact ih z (List.mem_cons_of_mem _ hz)

variable (nbrs)

/-- The normal form: the element of the (closed) class with the least key. -/
def nf (key : α → List Nat) (fuel : Nat) (x : α) : Option α :=
  let S := cls nbrs fuel x
  if closedB nbrs S then some (minBy key x S) else none

variable {nbrs}

theorem nf_some {key : α → List Nat} {fuel : Nat} {x a : α} (h : nf nbrs key fuel x = some a) :
    closedB nbrs (cls nbrs fuel x) = true ∧ a = minBy key x (cls nbrs fuel x) := by
  simp only [nf] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem reach_minBy (key : α → List Nat) (fuel : Nat) (x : α) :
    Reach nbrs x (minBy key x (cls nbrs fuel x)) := by
  rcases List.mem_cons.mp (minBy_mem key x (cls nbrs fuel x)) with h | h
  · exact (congrArg (Reach nbrs x) h).mpr .refl
  · exact reach_of_mem_cls h

/-- Soundness of the normalising path. -/
theorem reach_nf {key : α → List Nat} {fuel : Nat} {x a : α} (h : nf nbrs key fuel x = some a) :
    Reach nbrs x a := by
  obtain ⟨_, rfl⟩ := nf_some h
  exact reach_minBy key fuel x

/-- The minimum of a closed class depends only on the class. -/
theorem minBy_eq_of_reach (hs : Symm nbrs) {key : α → List Nat} (inj : Function.Injective key)
    {fuel fuel' : Nat} {x y : α} (hx : closedB nbrs (cls nbrs fuel x) = true)
    (hy : closedB nbrs (cls nbrs fuel' y) = true) (r : Reach nbrs x y) :
    minBy key x (cls nbrs fuel x) = minBy key y (cls nbrs fuel' y) := by
  set a := minBy key x (cls nbrs fuel x)
  set b := minBy key y (cls nbrs fuel' y)
  have ra : Reach nbrs x a := reach_minBy key fuel x
  have rb : Reach nbrs y b := reach_minBy key fuel' y
  have hb : b ∈ cls nbrs fuel x := (mem_cls_iff hx).mpr (r.trans rb)
  have ha : a ∈ cls nbrs fuel' y := (mem_cls_iff hy).mpr ((r.symm hs).trans ra)
  have h1 : key a ≤ key b := minBy_le key x _ b (List.mem_cons_of_mem _ hb)
  have h2 : key b ≤ key a := minBy_le key y _ a (List.mem_cons_of_mem _ ha)
  exact inj (le_antisymm h1 h2)

/-- **Completeness of the normal form**: conclusive normal forms agree exactly on reachable
pairs. -/
theorem nf_eq_iff (hs : Symm nbrs) {key : α → List Nat} (inj : Function.Injective key)
    {fuel fuel' : Nat} {x y a b : α} (ha : nf nbrs key fuel x = some a)
    (hb : nf nbrs key fuel' y = some b) : a = b ↔ Reach nbrs x y := by
  obtain ⟨hx, rfl⟩ := nf_some ha
  obtain ⟨hy, rfl⟩ := nf_some hb
  refine ⟨fun e => (reach_nf ha).trans (e ▸ (reach_nf hb).symm hs), ?_⟩
  exact minBy_eq_of_reach hs inj hx hy

/-- **Idempotence**: the normal form of a normal form is itself (when conclusive). -/
theorem nf_nf (hs : Symm nbrs) {key : α → List Nat} (inj : Function.Injective key)
    {fuel fuel' : Nat} {x a b : α} (ha : nf nbrs key fuel x = some a)
    (hb : nf nbrs key fuel' a = some b) : b = a :=
  (nf_eq_iff hs inj hb ha).mpr ((reach_nf ha).symm hs)

end Diagram.Decide.Closure
