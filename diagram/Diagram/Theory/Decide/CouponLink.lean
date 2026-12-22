module

public import Diagram.Theory.Decide.Coupon
import Mathlib.Tactic.SplitIfs

/-!
# Diagram.Theory.Decide.CouponLink — a braided invariant of coupon words (PLAN §7.2 N5)

The symmetric reading of `Diagram.Decide.Coupon` forgets over and under.  This file reads a
coupon word in a braided category that remembers them: graded modules with the braiding of a
bicharacter.

Every strand carries its term (as in the symmetric reading) and a *charge*, a vector of integers.
The source strands carry charges given by the caller.  An atom with `k ≥ 1` outputs gives its
first `k - 1` outputs the charges `fr t` of their terms `t`, for a function `fr` given by the
caller, and its last output the rest of the total charge of its inputs, so that charge is
conserved.  A crossing of strands with charges `a` (left) and `b` (right) multiplies the reading
by the *phase* `a ⊗ b`, an inverse crossing by `-(b ⊗ a)`; phases add (`evalP`).  An atom without
outputs whose inputs carry a nonzero charge makes the reading zero (`evalB`, "bad"): the unit
object has charge zero.

This is the reading in the category of modules graded by charges, over the group ring of the
phases, with the braiding `x ⊗ y ↦ q^(|x| ⊗ |y|) y ⊗ x` and the atoms as charge-preserving
monomial maps.  Concretely, every relation of `Coupon.Base` preserves the strands, the bad flag,
and the phase on the first `D` coordinates when the reading is not zero (`link_base`); hence so
does `Coupon.Equiv` (`link_equiv`).  Naturality is where conservation of charge enters: a strand
crossing the output bundle of an atom picks up the phase of the total output charge, crossing
its input bundle that of the total input charge.

`refutes` evaluates both words from tables of charges and compares the phases: words with
different phases are not equivalent (`not_equiv_of_refutes`).  This separates, for example, a
crossing and its inverse below a multiplication, which the symmetric reading does not.
-/

@[expose] public section

namespace Diagram.Decide.Coupon.Link

open Diagram.Decide.Coupon
open Diagram.Decide.Coupon.CL

/-- A charge: a vector of integers. -/
abbrev Ch := Nat → Int

/-- A phase: a matrix of integers. -/
abbrev Ph := Nat → Nat → Int

/-- The value of a strand: its term and its charge. -/
abbrev Val := List Nat × Ch

/-- The values on the strands. -/
abbrev Strands := Nat → Val

/-- The sum of the first `n` charges of `g`. -/
def csum (g : Nat → Ch) : Nat → Ch
  | 0 => fun _ => 0
  | n + 1 => fun i => csum g n i + g n i

theorem csum_congr {g g' : Nat → Ch} : ∀ {n : Nat}, (∀ t < n, g t = g' t) → csum g n = csum g' n
  | 0, _ => rfl
  | n + 1, h => by
    funext i
    simp only [csum, csum_congr (n := n) (fun t ht => h t (by omega)), h n (by omega)]

/-- The term of output `j` of atom `a` on the window `g` of its `m` input strands, as in the
symmetric reading (`Coupon.loc`). -/
def oterm (a m j : Nat) (g : Nat → Val) : List Nat :=
  1 :: a :: j :: enc (window (fun t => (g t).1) m)

/-- The values of the outputs of atom `a` (`m` inputs, `k` outputs) on the window `g`: the
first `k - 1` outputs carry `fr` of their terms, the last one the rest of the input charge. -/
def aout (fr : List Nat → Ch) (a m k : Nat) (g : Nat → Val) (j : Nat) : Val :=
  (oterm a m j g, if j + 1 < k then fr (oterm a m j g)
    else fun i => csum (fun t => (g t).2) m i - csum (fun t => fr (oterm a m t g)) (k - 1) i)

/-- Charge is conserved by an atom with at least one output. -/
theorem csum_aout (fr : List Nat → Ch) (a m k : Nat) (g : Nat → Val) (hk : 0 < k) :
    csum (fun t => (aout fr a m k g t).2) k = csum (fun t => (g t).2) m := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : csum (fun t => (aout fr a m (k + 1) g t).2) k = csum (fun t => fr (oterm a m t g)) k :=
    csum_congr fun t ht => by simp [aout, show t + 1 < k + 1 by omega]
  funext i
  show csum (fun t => (aout fr a m (k + 1) g t).2) k i + (aout fr a m (k + 1) g k).2 i = _
  rw [e]
  simp only [aout, Nat.lt_irrefl, ite_false, Nat.add_sub_cancel]
  omega

/-- The output values of a letter, from the values `g` of its input strands. -/
def locV (fr : List Nat → Ch) : CL → (Nat → Val) → Nat → Val
  | cross .., g => fun j => if j = 0 then g 1 else g 0
  | atom _ a m k, g => aout fr a m k g

/-- The phase of a letter: `a ⊗ b` for a crossing, `-(b ⊗ a)` for an inverse crossing. -/
def phx : CL → (Nat → Val) → Ph
  | cross _ false, g => fun i j => (g 0).2 i * (g 1).2 j
  | cross _ true, g => fun i j => -((g 1).2 i * (g 0).2 j)
  | atom .., _ => fun _ _ => 0

/-- Does a letter make the reading zero: an atom without outputs whose input charge is not zero
on the first `D` coordinates? -/
def badx (D : Nat) : CL → (Nat → Val) → Bool
  | cross .., _ => false
  | atom _ _ m k, g => k == 0 && (List.range D).any fun i => csum (fun t => (g t).2) m i != 0

/-- Replace the strands `p, …, p + m - 1` by `k` strands carrying `o`. -/
def placeV (p m k : Nat) (o : Nat → Val) (f : Strands) : Strands := fun i =>
  if i < p then f i else if i < p + k then o (i - p) else f (i - k + m)

/-- The input window of a letter. -/
def inwV (x : CL) (f : Strands) : Nat → Val := fun j => f (x.pos + j)

/-- One letter. -/
def stepV (fr : List Nat → Ch) (x : CL) (f : Strands) : Strands :=
  placeV x.pos x.ins x.outs (locV fr x (inwV x f)) f

/-- The values after a word. -/
def evalV (fr : List Nat → Ch) : List CL → Strands → Strands
  | [], f => f
  | x :: w, f => evalV fr w (stepV fr x f)

/-- The phase of a word. -/
def evalP (fr : List Nat → Ch) : List CL → Strands → Ph
  | [], _ => fun _ _ => 0
  | x :: w, f => fun i j => phx x (inwV x f) i j + evalP fr w (stepV fr x f) i j

/-- Is the reading of a word zero? -/
def evalB (fr : List Nat → Ch) (D : Nat) : List CL → Strands → Bool
  | [], _ => false
  | x :: w, f => badx D x (inwV x f) || evalB fr D w (stepV fr x f)

section
variable (fr : List Nat → Ch) (D : Nat)

theorem evalV_append : ∀ (u v : List CL) (f : Strands),
    evalV fr (u ++ v) f = evalV fr v (evalV fr u f)
  | [], _, _ => rfl
  | x :: u, v, f => evalV_append u v (stepV fr x f)

theorem evalP_append : ∀ (u v : List CL) (f : Strands) (i j : Nat),
    evalP fr (u ++ v) f i j = evalP fr u f i j + evalP fr v (evalV fr u f) i j
  | [], _, _, _, _ => by simp [evalP, evalV]
  | x :: u, v, f, i, j => by
    simp only [List.cons_append, evalP, evalV, evalP_append u v (stepV fr x f)]
    omega

theorem evalB_append : ∀ (u v : List CL) (f : Strands),
    evalB fr D (u ++ v) f = (evalB fr D u f || evalB fr D v (evalV fr u f))
  | [], _, _ => by simp [evalB, evalV]
  | x :: u, v, f => by
    simp only [List.cons_append, evalB, evalV, evalB_append u v (stepV fr x f), Bool.or_assoc]

/-! ### Locality -/

theorem window_fst_congr {g g' : Nat → Val} {m : Nat} (h : ∀ j < m, g j = g' j) :
    window (fun t => (g t).1) m = window (fun t => (g' t).1) m :=
  window_congr fun j hj => by rw [h j hj]

/-- A letter reads only its input strands. -/
theorem locV_congr (x : CL) {g g' : Nat → Val} (h : ∀ j < x.ins, g j = g' j) :
    locV fr x g = locV fr x g' := by
  cases x with
  | cross p s =>
    funext j
    simp only [locV, CL.ins] at h ⊢
    rw [h 0 (by omega), h 1 (by omega)]
  | atom p a m k =>
    simp only [locV, CL.ins] at h ⊢
    have ht : ∀ j, oterm a m j g = oterm a m j g' := fun j => by
      simp only [oterm, window_fst_congr h]
    have hc : csum (fun t => (g t).2) m = csum (fun t => (g' t).2) m :=
      csum_congr fun t ht => by rw [h t ht]
    funext j
    simp only [aout, ht, hc]

theorem phx_congr (x : CL) {g g' : Nat → Val} (h : ∀ j < x.ins, g j = g' j) :
    phx x g = phx x g' := by
  cases x with
  | cross p s =>
    simp only [CL.ins] at h
    cases s <;> simp only [phx, h 0 (by omega), h 1 (by omega)]
  | atom p a m k => rfl

theorem badx_congr (x : CL) {g g' : Nat → Val} (h : ∀ j < x.ins, g j = g' j) :
    badx D x g = badx D x g' := by
  cases x with
  | cross p s => rfl
  | atom p a m k =>
    simp only [badx, CL.ins] at h ⊢
    have hc : csum (fun t => (g t).2) m = csum (fun t => (g' t).2) m :=
      csum_congr fun t ht => by rw [h t ht]
    rw [hc]

theorem locV_move (x : CL) (q : Nat) : locV fr (x.move q) = locV fr x := by cases x <;> rfl
theorem phx_move (x : CL) (q : Nat) : phx (x.move q) = phx x := by
  cases x with
  | cross p s => cases s <;> rfl
  | atom => rfl
theorem badx_move (x : CL) (q : Nat) : badx D (x.move q) = badx D x := by cases x <;> rfl

/-! ### The relations -/

theorem placeV_placeV_right (p m k : Nat) (o : Nat → Val) (q m' k' : Nat) (o' : Nat → Val)
    (f : Strands) (h : p + k ≤ q) :
    placeV q m' k' o' (placeV p m k o f) = placeV p m k o (placeV (q - k + m) m' k' o' f) := by
  funext i
  simp only [placeV]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem placeV_placeV_left (p m k : Nat) (o : Nat → Val) (q m' k' : Nat) (o' : Nat → Val)
    (f : Strands) (h : q + m' ≤ p) :
    placeV q m' k' o' (placeV p m k o f) = placeV (p - m' + k') m k o (placeV q m' k' o' f) := by
  funext i
  simp only [placeV]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The two orders of letters on disjoint strands, `x` left of `y`: the windows each letter
reads, and the values after both. -/
theorem exchR_windows (x y : CL) (h : x.pos + x.outs ≤ y.pos) (f : Strands) :
    let y' := y.move (y.pos - x.outs + x.ins)
    inwV y (stepV fr x f) = inwV y' f ∧ (∀ j < x.ins, inwV x (stepV fr y' f) j = inwV x f j) ∧
      stepV fr y (stepV fr x f) = stepV fr x (stepV fr y' f) := by
  intro y'
  have hy : inwV y (stepV fr x f) = inwV y' f := by
    funext j
    simp only [inwV, stepV, placeV, y', CL.pos_move]
    split_ifs <;> first | omega | (congr 1; omega)
  have hx : ∀ j < x.ins, inwV x (stepV fr y' f) j = inwV x f j := by
    intro j hj
    simp only [inwV, stepV, placeV, y', CL.pos_move, CL.ins_move, CL.outs_move]
    split_ifs <;> first | rfl | omega
  refine ⟨hy, hx, ?_⟩
  have e : stepV fr y' f =
      placeV (y.pos - x.outs + x.ins) y.ins y.outs (locV fr y (inwV y' f)) f := by
    simp only [stepV, y', locV_move, CL.pos_move, CL.ins_move, CL.outs_move]
  rw [show stepV fr x (stepV fr y' f) = placeV x.pos x.ins x.outs (locV fr x (inwV x f))
      (stepV fr y' f) from by rw [stepV, locV_congr fr x hx], stepV, hy, e]
  exact placeV_placeV_right _ _ _ _ _ _ _ _ _ h

theorem exchL_windows (x y : CL) (h : y.pos + y.ins ≤ x.pos) (f : Strands) :
    let x' := x.move (x.pos - y.ins + y.outs)
    (∀ j < y.ins, inwV y (stepV fr x f) j = inwV y f j) ∧ inwV x' (stepV fr y f) = inwV x f ∧
      stepV fr y (stepV fr x f) = stepV fr x' (stepV fr y f) := by
  intro x'
  have hy : ∀ j < y.ins, inwV y (stepV fr x f) j = inwV y f j := by
    intro j hj
    simp only [inwV, stepV, placeV]
    split_ifs <;> first | rfl | omega
  have hx : inwV x' (stepV fr y f) = inwV x f := by
    funext j
    simp only [inwV, stepV, placeV, x', CL.pos_move]
    split_ifs <;> first | omega | (congr 1; omega)
  refine ⟨hy, hx, ?_⟩
  have e : stepV fr x' (stepV fr y f) = placeV (x.pos - y.ins + y.outs) x.ins x.outs
      (locV fr x (inwV x' (stepV fr y f))) (stepV fr y f) := by
    simp only [stepV, x', locV_move, CL.pos_move, CL.ins_move, CL.outs_move]
  rw [stepV, locV_congr fr y hy, stepV, e, hx]
  exact placeV_placeV_left _ _ _ _ _ _ _ _ _ h

theorem stepV_cross (q : Nat) (s : Bool) (f : Strands) (i : Nat) :
    stepV fr (cross q s) f i = if i < q then f i else if i = q then f (q + 1)
      else if i = q + 1 then f q else f i := by
  simp only [stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs]
  grind

theorem stepV_atom (p a m k : Nat) (f : Strands) (i : Nat) :
    stepV fr (atom p a m k) f i = if i < p then f i
      else if i < p + k then aout fr a m k (inwV (atom p a m k) f) (i - p) else f (i - k + m) :=
  rfl

/-- The values after `rcross p k s`: strand `p + k` moves to `p`. -/
theorem evalV_rcross (p : Nat) (s : Bool) : ∀ (k : Nat) (f : Strands),
    evalV fr (rcross p k s) f = fun i =>
      if i < p then f i else if i = p then f (p + k) else if i ≤ p + k then f (i - 1) else f i
  | 0, f => by
    funext i
    simp only [rcross, List.range_zero, List.reverse_nil, List.map_nil, evalV]
    grind
  | k + 1, f => by
    have e : rcross p (k + 1) s = cross (p + k) s :: rcross p k s := by
      simp [rcross, List.range_succ]
    rw [e, evalV, evalV_rcross p s k]
    funext i
    simp only [stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs]
    grind

/-- The phase of `rcross p k s`: the strand `p + k` crosses the `k` strands to its left. -/
theorem evalP_rcross (p : Nat) (s : Bool) : ∀ (k : Nat) (f : Strands) (i j : Nat),
    evalP fr (rcross p k s) f i j = if s then -((f (p + k)).2 i * csum (fun t => (f (p + t)).2) k j)
      else csum (fun t => (f (p + t)).2) k i * (f (p + k)).2 j
  | 0, f, i, j => by
    simp only [rcross, List.range_zero, List.reverse_nil, List.map_nil, evalP, csum]
    cases s <;> simp
  | k + 1, f, i, j => by
    have e : rcross p (k + 1) s = cross (p + k) s :: rcross p k s := by
      simp [rcross, List.range_succ]
    rw [e]
    simp only [evalP]
    rw [evalP_rcross p s k]
    have hs : csum (fun t => (stepV fr (cross (p + k) s) f (p + t)).2) k =
        csum (fun t => (f (p + t)).2) k := csum_congr fun t ht => by
      rw [stepV_cross, ite_eq_left (by omega)]
    have hd : stepV fr (cross (p + k) s) f (p + k) = f (p + k + 1) := by
      rw [stepV_cross, ite_eq_right (by omega), ite_eq_left rfl]
    rw [hs, hd]
    have e1 : p + (k + 1) = p + k + 1 := rfl
    cases s <;> simp only [phx, inwV, CL.pos, csum, Nat.add_zero, e1] <;> grind

theorem evalB_rcross (p : Nat) (s : Bool) :
    ∀ (k : Nat) (f : Strands), evalB fr D (rcross p k s) f = false
  | 0, _ => rfl
  | k + 1, f => by
    have e : rcross p (k + 1) s = cross (p + k) s :: rcross p k s := by
      simp [rcross, List.range_succ]
    rw [e, evalB, evalB_rcross p s k]
    rfl

/-- The values after `lcross q k s`: strand `q` moves to `q + k`. -/
theorem evalV_lcross (q : Nat) (s : Bool) : ∀ (k : Nat) (f : Strands),
    evalV fr (lcross q k s) f = fun i =>
      if i < q then f i else if i < q + k then f (i + 1) else if i = q + k then f q else f i
  | 0, f => by
    funext i
    simp only [lcross, List.range_zero, List.map_nil, evalV]
    grind
  | k + 1, f => by
    have e : lcross q (k + 1) s = lcross q k s ++ [cross (q + k) s] := by
      simp [lcross, List.range_succ]
    rw [e, evalV_append, evalV_lcross q s k]
    funext i
    simp only [evalV, stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs]
    grind

/-- The phase of `lcross q k s`: the strand `q` crosses the `k` strands to its right. -/
theorem evalP_lcross (q : Nat) (s : Bool) : ∀ (k : Nat) (f : Strands) (i j : Nat),
    evalP fr (lcross q k s) f i j = if s then -(csum (fun t => (f (q + 1 + t)).2) k i * (f q).2 j)
      else (f q).2 i * csum (fun t => (f (q + 1 + t)).2) k j
  | 0, f, i, j => by
    simp only [lcross, List.range_zero, List.map_nil, evalP, csum]
    cases s <;> simp
  | k + 1, f, i, j => by
    have e : lcross q (k + 1) s = lcross q k s ++ [cross (q + k) s] := by
      simp [lcross, List.range_succ]
    rw [e, evalP_append, evalP_lcross q s k]
    have hv0 : evalV fr (lcross q k s) f (q + k) = f q := by
      simp only [evalV_lcross fr q s k]
      split_ifs <;> first | rfl | omega
    have hv1 : evalV fr (lcross q k s) f (q + k + 1) = f (q + 1 + k) := by
      simp only [evalV_lcross fr q s k]
      split_ifs <;> first | omega | (congr 1; omega)
    cases s <;> simp only [evalP, phx, csum] <;>
      simp only [inwV, CL.pos, Nat.add_zero, hv0, hv1] <;> simp <;> grind

theorem evalB_lcross (q : Nat) (s : Bool) :
    ∀ (k : Nat) (f : Strands), evalB fr D (lcross q k s) f = false
  | 0, _ => rfl
  | k + 1, f => by
    have e : lcross q (k + 1) s = lcross q k s ++ [cross (q + k) s] := by
      simp [lcross, List.range_succ]
    rw [e, evalB_append, evalB_lcross q s k]
    rfl

/-- A zero-output atom which is not bad has zero input charge on the first `D` coordinates. -/
theorem csum_of_not_bad {p a m : Nat} {g : Nat → Val} (h : badx D (atom p a m 0) g = false)
    {i : Nat} (hi : i < D) : csum (fun t => (g t).2) m i = 0 := by
  simp only [badx, beq_self_eq_true, Bool.true_and, List.any_eq_false, List.mem_range,
    bne_iff_ne, ne_eq, Decidable.not_not] at h
  exact h i hi

/-- The conclusion of `link_base` for a pair of words and a source. -/
def Agree (l r : List CL) (f : Strands) : Prop :=
  evalV fr l f = evalV fr r f ∧ evalB fr D l f = evalB fr D r f ∧
    (evalB fr D l f = false → ∀ i < D, ∀ j < D, evalP fr l f i j = evalP fr r f i j)

/-- **Every relation preserves the reading**: the strands, whether it is zero, and otherwise the
phase on the first `D` coordinates. -/
theorem link_base {l r : List CL} (h : Base l r) (f : Strands) : Agree fr D l r f := by
  cases h with
  | yb i s =>
    refine ⟨?_, by simp [evalB, badx], fun _ a _ b _ => ?_⟩
    · funext j
      simp only [evalV, stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs]
      grind
    · cases s <;>
      simp only [evalP, phx, stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs] <;> grind
  | cancel i s =>
    refine ⟨?_, by simp [evalB, badx], fun _ a _ b _ => ?_⟩
    · funext j
      simp only [evalV, stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs]
      grind
    · cases s <;>
      simp only [evalP, phx, stepV, placeV, inwV, locV, CL.pos, CL.ins, CL.outs, Bool.not_false,
        Bool.not_true] <;> grind
  | exchR x y hxy =>
    obtain ⟨hy, hx, hs⟩ := exchR_windows fr x y hxy f
    refine ⟨by simpa [evalV] using hs, ?_, fun _ a _ b _ => ?_⟩
    · simp only [evalB, Bool.or_false, hy, badx_congr D x hx, badx_move]
      cases badx D x (inwV x f) <;> simp
    · simp only [evalP, hy, phx_congr x hx, phx_move]
      omega
  | exchL x y hxy =>
    obtain ⟨hy, hx, hs⟩ := exchL_windows fr x y hxy f
    refine ⟨by simpa [evalV] using hs, ?_, fun _ a _ b _ => ?_⟩
    · simp only [evalB, Bool.or_false, hx, badx_congr D y hy, badx_move]
      cases badx D x (inwV x f) <;> simp
    · simp only [evalP, hx, phx_congr y hy, phx_move]
      omega
  | natR p a m k s =>
    have hw : ∀ j < m, inwV (atom (p + 1) a m k) (evalV fr (rcross p m s) f) j =
        inwV (atom p a m k) f j := by
      intro j hj
      simp only [inwV, CL.pos, evalV_rcross]
      grind
    have hl : locV fr (atom (p + 1) a m k) (inwV (atom (p + 1) a m k) (evalV fr (rcross p m s) f))
        = locV fr (atom p a m k) (inwV (atom p a m k) f) := locV_congr fr (atom _ a m k) hw
    have hb : badx D (atom (p + 1) a m k) (inwV (atom (p + 1) a m k) (evalV fr (rcross p m s) f))
        = badx D (atom p a m k) (inwV (atom p a m k) f) := badx_congr D (atom _ a m k) hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalV, evalV_append, stepV, CL.pos, CL.ins, CL.outs]
      rw [hl, evalV_rcross, evalV_rcross]
      funext i
      simp only [placeV]
      grind
    · simp only [evalB, evalB_append, evalB_rcross, Bool.or_false, Bool.false_or, hb]
    · intro hbad i hi j hj
      simp only [evalB, evalB_rcross, Bool.or_false] at hbad
      simp only [evalP, evalP_append, evalP_rcross, phx, Int.zero_add, Int.add_zero]
      -- the strand `p + k` after the atom is the strand `p + m` before it
      have hd : stepV fr (atom p a m k) f (p + k) = f (p + m) := by
        rw [stepV_atom, ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        omega
      have ho : csum (fun t => (stepV fr (atom p a m k) f (p + t)).2) k =
          csum (fun t => (aout fr a m k (inwV (atom p a m k) f) t).2) k := csum_congr fun t ht => by
        rw [stepV_atom, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      have hcons : ∀ i, i < D → csum (fun t => (aout fr a m k (inwV (atom p a m k) f) t).2) k i =
          csum (fun t => (inwV (atom p a m k) f t).2) m i := by
        intro i hi
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [csum]
          exact (csum_of_not_bad D hbad hi).symm
        · rw [csum_aout fr a m k _ hk]
      have hin : csum (fun t => (f (p + t)).2) m = csum (fun t => (inwV (atom p a m k) f t).2) m :=
        rfl
      rw [hd, ho, hin]
      cases s
      · simp only [Bool.false_eq_true, ite_false, hcons i hi]
      · simp only [ite_true, hcons j hj]
  | natL q a m k s =>
    have hw : ∀ j < m, inwV (atom q a m k) (evalV fr (lcross q m s) f) j =
        inwV (atom (q + 1) a m k) f j := by
      intro j hj
      simp only [inwV, CL.pos, evalV_lcross]
      grind
    have hl : locV fr (atom q a m k) (inwV (atom q a m k) (evalV fr (lcross q m s) f))
        = locV fr (atom (q + 1) a m k) (inwV (atom (q + 1) a m k) f) :=
      locV_congr fr (atom _ a m k) hw
    have hb : badx D (atom q a m k) (inwV (atom q a m k) (evalV fr (lcross q m s) f))
        = badx D (atom (q + 1) a m k) (inwV (atom (q + 1) a m k) f) :=
      badx_congr D (atom _ a m k) hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalV, evalV_append, stepV, CL.pos, CL.ins, CL.outs]
      rw [hl, evalV_lcross, evalV_lcross]
      funext i
      simp only [placeV]
      grind
    · simp only [evalB, evalB_append, evalB_lcross, Bool.or_false, Bool.false_or, hb]
    · intro hbad i hi j hj
      simp only [evalB, evalB_lcross, Bool.or_false] at hbad
      simp only [evalP, evalP_append, evalP_lcross, phx, Int.zero_add, Int.add_zero]
      have hd : stepV fr (atom (q + 1) a m k) f q = f q := by
        simp [stepV, placeV, CL.pos]
      have ho : csum (fun t => (stepV fr (atom (q + 1) a m k) f (q + 1 + t)).2) k =
          csum (fun t => (aout fr a m k (inwV (atom (q + 1) a m k) f) t).2) k :=
        csum_congr fun t ht => by
          rw [stepV_atom, ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 3
          omega
      have hin : csum (fun t => (f (q + 1 + t)).2) m =
          csum (fun t => (inwV (atom (q + 1) a m k) f t).2) m := rfl
      have hcons : ∀ i, i < D →
          csum (fun t => (aout fr a m k (inwV (atom (q + 1) a m k) f) t).2) k i =
          csum (fun t => (inwV (atom (q + 1) a m k) f t).2) m i := by
        intro i hi
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [csum]
          exact (csum_of_not_bad D hbad hi).symm
        · rw [csum_aout fr a m k _ hk]
      rw [hd, ho, hin]
      cases s
      · simp only [Bool.false_eq_true, ite_false, hcons j hj]
      · simp only [ite_true, hcons i hi]

/-- **The braided reading is an invariant** of `Coupon.Equiv`. -/
theorem link_equiv {w v : List CL} (h : Coupon.Equiv w v) (f : Strands) : Agree fr D w v f := by
  induction h generalizing f with
  | rel x y hs =>
    obtain ⟨u, v, l, r, hb⟩ := hs
    obtain ⟨h₁, h₂, h₃⟩ := link_base fr D hb (evalV fr u f)
    refine ⟨by simp only [evalV_append, h₁], ?_, ?_⟩
    · simp only [evalB_append, evalV_append, h₁, h₂]
    · intro hbad i hi j hj
      simp only [evalB_append, Bool.or_eq_false_iff] at hbad
      simp only [evalP_append, evalV_append, h₁, h₃ hbad.1.2 i hi j hj]
  | refl => exact ⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih f
    exact ⟨h₁.symm, h₂.symm, fun hb i hi j hj => (h₃ (h₂ ▸ hb) i hi j hj).symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, h₃⟩ := ih₁ f
    obtain ⟨h₁', h₂', h₃'⟩ := ih₂ f
    exact ⟨h₁.trans h₁', h₂.trans h₂', fun hb i hi j hj =>
      (h₃ hb i hi j hj).trans (h₃' (h₂ ▸ hb) i hi j hj)⟩

end

/-! ## Refutation -/

/-- A charge from a list of coordinates. -/
def chOf (l : List Int) : Ch := fun i => l.getD i 0

/-- The charges `fr` from a table of terms and charges (zero off the table). -/
def frOf (t : List (List Nat × List Int)) : List Nat → Ch := fun x =>
  chOf (((t.find? fun e => e.1 == x).map Prod.snd).getD [])

/-- The source strands: strand `i` carries the variable `i` (as in `Coupon.init`) and the charge
`s[i]`. -/
def srcOf (s : List (List Int)) : Strands := fun i => ([0, i], chOf (s.getD i []))

/-- The refutation checker, with `D` coordinates, source charges `s` and the table `t`: the
reading of `w` is not zero, and the phases of `w` and `v` differ. -/
def refutes (D : Nat) (s : List (List Int)) (t : List (List Nat × List Int)) (w v : List CL) :
    Bool :=
  !evalB (frOf t) D w (srcOf s) &&
    (List.range D).any fun i => (List.range D).any fun j =>
      evalP (frOf t) w (srcOf s) i j != evalP (frOf t) v (srcOf s) i j

/-- **Refutation**: words that `refutes` separates are not equivalent. -/
theorem not_equiv_of_refutes {D : Nat} {s : List (List Int)} {t : List (List Nat × List Int)}
    {w v : List CL} (h : refutes D s t w v = true) : ¬ Coupon.Equiv w v := by
  intro e
  obtain ⟨-, -, h₃⟩ := link_equiv (frOf t) D e (srcOf s)
  simp only [refutes, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_true,
    List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨hb, i, hi, j, hj, hne⟩ := h
  exact hne (h₃ hb i hi j hj)

/-! ## Checks -/

/-- A crossing and its inverse below a multiplication: the symmetric reading does not separate
them (`Coupon.refutes`), the phases do. -/
example : refutes 2 [[1, 0], [0, 1]] [] [cross 0 false, atom 0 0 2 1] [cross 0 true, atom 0 0 2 1]
    = true := by decide

/-- A full twist below a multiplication is not the identity. -/
example : refutes 2 [[1, 0], [0, 1]] [] [cross 0 false, cross 0 false, atom 0 0 2 1]
    [atom 0 0 2 1] = true := by decide

/-- A crossing and its inverse below a pairing: the source charges must add up to zero. -/
example : refutes 1 [[1], [-1]] [] [cross 0 false, atom 0 0 2 0] [cross 0 true, atom 0 0 2 0]
    = true := by decide

/-- With source charges that do not add up to zero, the reading of a pairing is zero. -/
example : refutes 2 [[1, 0], [0, 1]] [] [cross 0 false, atom 0 0 2 0]
    [cross 0 true, atom 0 0 2 0] = false := by decide

/-- A crossing and its inverse above a copairing: its first output has a charge from the table,
its second the opposite charge. -/
example : refutes 1 [] [([1, 0, 0], [1])] [atom 0 0 0 2, cross 0 false]
    [atom 0 0 0 2, cross 0 true] = true := by decide

/-- A multiplication slides through a crossing (naturality): the phases agree. -/
example : refutes 3 [[1, 0, 0], [0, 1, 0], [0, 0, 1]] []
    [atom 0 0 2 1, cross 0 false] [cross 1 false, cross 0 false, atom 1 0 2 1] = false := by
  decide

end Diagram.Decide.Coupon.Link
