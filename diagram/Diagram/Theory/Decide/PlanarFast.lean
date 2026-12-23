module

public import Diagram.Theory.Decide.Planar
public import Diagram.Theory.Decide.Coupon

/-!
# Diagram.Theory.Decide.PlanarFast — polynomial planar decisions with checked answers (PLAN §7.2 N5)

`Diagram.Decide.Planar` decides interchange equivalence by exploring the whole class, which
has up to `n!` elements for `n` layers (for two wires carrying `k` and `l` endomorphisms it has
`C(k + l, k)`).  This file adds two polynomial checks.  Each answer they give is proved
correct; when neither applies the answer is `none`, and the caller falls back to the class
search.

* **Positive: the bubble form.** `bubble` repeatedly applies the *oriented* interchange `lift?`:
  a lower layer lying strictly left of the layer above it, and not also right of it, moves up.
  Every oriented interchange is a move of `nbrs` (`mem_nbrs_of_bstep`), so a diagram is
  equivalent to its bubble form (`equiv_bubble`), and equal bubble forms prove equivalence.  At
  most `n²` steps are taken (`fuel`); a run out of fuel is inconclusive.
* **Negative: the symmetric reading.** A layer is a coupon letter (`toCL`), and every planar
  interchange is one of the interchange relations of `Diagram.Decide.Coupon` (`base_of_swapAt`).
  So planar equivalence implies equivalence of the coupon words (`coupon_of_equiv`), whose
  reading in the free symmetric monoidal category is an invariant.  `refutesSym` compares the
  readings: `not_equiv_of_refutesSym`.

`fastDec_spec`: a conclusive `fastDec` decides `Equiv`.  `decFast` tries `fastDec`, then the
class search `decEquiv`, and `decFast_spec` is again the decision theorem.

**What is not proved.** Neither check is proved complete.  The bubble form is not canonical when
two components with no wires between them meet (both interchanges apply), and the symmetric
reading forgets on which side of a wire a floating component lies.  `Tests/Decide/PlanarFast.lean`
compares `fastDec` with the class search on every diagram of bounded size and records where it
is inconclusive.
-/

@[expose] public section

namespace Diagram.Decide.Planar

open Diagram.Decide.Closure

variable (ar : Nat → Nat × Nat)

/-! ## Planar diagrams as coupon words -/

/-- A layer as a coupon letter: atom `a` on the strands `p, …, p + m - 1`. -/
def toCL (x : Layer) : Coupon.CL := .atom x.1 x.2 (ar x.2).1 (ar x.2).2

/-- A planar diagram as a coupon word. -/
def word (D : List Layer) : List Coupon.CL := D.map (toCL ar)

variable {ar}

/-- Every planar interchange is a coupon interchange. -/
theorem base_of_swapAt {x y u v : Layer} {c : Bool} (h : (c, u, v) ∈ swapAt ar x y) :
    Coupon.Base [toCL ar x, toCL ar y] [toCL ar u, toCL ar v] := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  simp only [swapAt, List.mem_append] at h
  rcases h with h | h
  · split at h
    · rename_i hpq
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact Coupon.Base.exchR (toCL ar (p, a)) (toCL ar (q, b)) hpq
    · simp at h
  · split at h
    · rename_i hqp
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact Coupon.Base.exchL (toCL ar (p, a)) (toCL ar (q, b)) hqp
    · simp at h

/-- One planar move is a coupon equivalence. -/
theorem coupon_of_nbrs : ∀ {l z : List Layer}, z ∈ nbrs ar l →
    Coupon.Equiv (word ar l) (word ar z)
  | x :: y :: rest, z, h => by
    simp only [nbrs, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨c, u, v⟩, hm, rfl⟩ | ⟨w, hw, rfl⟩
    · have := (Coupon.Equiv.of_base (base_of_swapAt hm)).congr [] (word ar rest)
      simpa [word] using this
    · have := (coupon_of_nbrs hw).congr [toCL ar x] []
      simpa [word] using this
  | [], _, h => by simp [nbrs] at h
  | [_], _, h => by simp [nbrs] at h

/-- **Planar equivalence implies coupon equivalence.** -/
theorem coupon_of_equiv {D E : List Layer} (h : Equiv ar D E) :
    Coupon.Equiv (word ar D) (word ar E) := by
  induction h with
  | refl => exact Coupon.Equiv.refl _
  | tail _ hm ih => exact ih.trans (coupon_of_nbrs hm)

/-! ## Refutation by the symmetric reading -/

variable (ar) in
/-- The refutation checker: the symmetric readings of the two diagrams differ on the first `N`
strands, or in their logs. -/
def refutesSym (N : Nat) (D E : List Layer) : Bool := Coupon.refutes N (word ar D) (word ar E)

/-- **Refutation.** -/
theorem not_equiv_of_refutesSym {N : Nat} {D E : List Layer} (h : refutesSym ar N D E = true) :
    ¬ Equiv ar D E := fun e => Coupon.not_equiv_of_refutes h (coupon_of_equiv e)

/-! ## The bubble form -/

variable (ar) in
/-- The oriented interchange of an adjacent pair, upper layer `x` first: the lower layer `y`
lies strictly left of `x` and not also right of it, and moves up. -/
def lift? (x y : Layer) : Option (Layer × Layer) :=
  if y.1 + (ar y.2).1 ≤ x.1 ∧ ¬ x.1 + (ar x.2).2 ≤ y.1 then
    some (y, (x.1 - (ar y.2).1 + (ar y.2).2, x.2))
  else none

variable (ar) in
/-- The first oriented interchange, with the (1-based, counted from `i`) index of the upper
layer. -/
def bstep : Nat → List Layer → Option (Nat × List Layer)
  | i, x :: y :: rest =>
    match lift? ar x y with
    | some (u, v) => some (i, u :: v :: rest)
    | none => (bstep (i + 1) (y :: rest)).map fun (j, z) => (j, x :: z)
  | _, _ => none

theorem mem_swapAt_of_lift {x y u v : Layer} (h : lift? ar x y = some (u, v)) :
    (true, u, v) ∈ swapAt ar x y := by
  unfold lift? at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [swapAt, hc.1]
  · simp at h

/-- An oriented interchange is a move. -/
theorem mem_nbrs_of_bstep : ∀ {i : Nat} {l : List Layer} {j : Nat} {z : List Layer},
    bstep ar i l = some (j, z) → z ∈ nbrs ar l
  | i, x :: y :: rest, j, z, h => by
    simp only [bstep] at h
    split at h
    · rename_i u v hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [nbrs, List.mem_append, List.mem_map]
      exact Or.inl ⟨(true, u, v), mem_swapAt_of_lift hl, rfl⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨j', z'⟩, h', -, rfl⟩ := h
      simp only [nbrs, List.mem_append, List.mem_map]
      exact Or.inr ⟨z', mem_nbrs_of_bstep h', rfl⟩
  | _, [], _, _, h => by simp [bstep] at h
  | _, [_], _, _, h => by simp [bstep] at h

variable (ar) in
/-- The bubble path: the indices of the oriented interchanges, and the diagram where none
applies (`none` when `fuel` runs out first). -/
def bubblePath : Nat → List Layer → Option (List Nat × List Layer)
  | fuel, D =>
    match bstep ar 1 D with
    | none => some ([], D)
    | some (i, D') =>
      match fuel with
      | 0 => none
      | fuel + 1 => (bubblePath fuel D').map fun (is, N) => (i :: is, N)

variable (ar) in
/-- The bubble form. -/
def bubble (fuel : Nat) (D : List Layer) : Option (List Layer) := (bubblePath ar fuel D).map (·.2)

theorem equiv_bubblePath : ∀ {fuel : Nat} {D N : List Layer} {is : List Nat},
    bubblePath ar fuel D = some (is, N) → Equiv ar D N
  | fuel, D, N, is, h => by
    unfold bubblePath at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact Relation.ReflTransGen.refl
    · rename_i i D' hs
      split at h
      · simp at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', N'⟩, h', -, rfl⟩ := h
        exact Relation.ReflTransGen.head (mem_nbrs_of_bstep hs) (equiv_bubblePath h')

/-- **Soundness**: a diagram is equivalent to its bubble form. -/
theorem equiv_bubble {fuel : Nat} {D N : List Layer} (h : bubble ar fuel D = some N) :
    Equiv ar D N := by
  simp only [bubble, Option.map_eq_some_iff] at h
  obtain ⟨⟨is, N'⟩, h', rfl⟩ := h
  exact equiv_bubblePath h'

/-! ## The decision -/

variable (ar) in
/-- The polynomial decision: equal bubble forms, or a refutation by the symmetric reading on the
first `N` strands; `none` otherwise. -/
def fastDec (N fuel : Nat) (D E : List Layer) : Option Bool :=
  match bubble ar fuel D, bubble ar fuel E with
  | some a, some b => if a = b then some true else if refutesSym ar N D E then some false else none
  | _, _ => if refutesSym ar N D E then some false else none

/-- **Decision.** -/
theorem fastDec_spec {N fuel : Nat} {D E : List Layer} {b : Bool}
    (h : fastDec ar N fuel D E = some b) : (b = true ↔ Equiv ar D E) := by
  unfold fastDec at h
  split at h
  · rename_i a c ha hc
    split at h
    · rename_i hac
      simp only [Option.some.injEq] at h
      subst h hac
      exact iff_of_true rfl
        ((equivalence ar).trans (equiv_bubble ha) ((equivalence ar).symm (equiv_bubble hc)))
    · split at h
      · rename_i hr
        simp only [Option.some.injEq] at h
        subst h
        exact iff_of_false (by simp) (not_equiv_of_refutesSym hr)
      · simp at h
  · split at h
    · rename_i hr
      simp only [Option.some.injEq] at h
      subst h
      exact iff_of_false (by simp) (not_equiv_of_refutesSym hr)
    · simp at h

variable (ar) in
/-- `fastDec`, then the class search with `fuel'` rounds. -/
def decFast (N fuel fuel' : Nat) (D E : List Layer) : Option Bool :=
  (fastDec ar N fuel D E).orElse fun _ => decEquiv ar fuel' D E

/-- **Decision.** -/
theorem decFast_spec {N fuel fuel' : Nat} {D E : List Layer} {b : Bool}
    (h : decFast ar N fuel fuel' D E = some b) : (b = true ↔ Equiv ar D E) := by
  unfold decFast at h
  cases hf : fastDec ar N fuel D E with
  | some b' =>
    rw [hf] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    exact h ▸ fastDec_spec hf
  | none =>
    rw [hf] at h
    exact decEquiv_spec h

/-! ## Checks -/

/-- Two endomorphisms on two wires, `f ▷ B ≫ A ◁ g = A ◁ g ≫ f ▷ B`: equal bubble forms. -/
example : fastDec (fun _ => (1, 1)) 2 10 [(0, 0), (1, 1)] [(1, 1), (0, 0)] = some true := by
  decide

/-- `f₀ ≫ f₁ ≠ f₁ ≫ f₀` on one wire: refuted by the symmetric reading. -/
example : fastDec (fun _ => (1, 1)) 1 10 [(0, 0), (0, 1)] [(0, 1), (0, 0)] = some false := by
  decide

/-- Two scalars commute, but their bubble forms differ and their readings agree: inconclusive
here, decided by the class search. -/
example : fastDec (fun _ => (0, 0)) 0 10 [(0, 0), (0, 1)] [(0, 1), (0, 0)] = none := by decide
example : decFast (fun _ => (0, 0)) 0 10 10 [(0, 0), (0, 1)] [(0, 1), (0, 0)] = some true := by
  decide

end Diagram.Decide.Planar
