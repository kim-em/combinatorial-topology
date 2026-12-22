module

public import Diagram.Theory.Decide.BraidGroup
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Diagram.Theory.Decide.BraidCat — braid words in a braided category, by reflection (PLAN §7.2 N5)

A signed braid word (`BraidGroup.Letter`) acts on a list of objects `c` of a braided monoidal
category: `wordHom w c : tens c ⟶ tens (applyW w c)`, where `tens [a, b, …] = a ⊗ (b ⊗ (… ⊗ 𝟙_))`
and the letter `(p, s)` is the crossing of the strands `p, p + 1` (`crossAt`), inverse when `s`.
The strands may carry different objects: the target is the permuted list.

A certificate is a list of moves on words (`Move`): far commutation, Yang–Baxter (both signs),
cancellation and insertion of an inverse pair, each with its range condition on `n` strands.
`run n ms w` applies the moves, and `check n ms ms' w w'` tests that two words reach the same word.
Each move preserves the morphism (`Move.front_spec`, `runZ_heq`), so

* `wordHom_heq_of_check`: a successful `check` gives `HEq (wordHom w c) (wordHom w' c)` for every
  list `c` of `n` objects, which is an equation whenever the two targets agree definitionally
  (for a concrete `c`, always when the words have the same permutation).

`check` is evaluated by the kernel on natural-number lists only, so a proof of a braid identity
is one evaluation instead of a proved rewrite per move.  The word is kept as a zipper with a
cursor (`runZ`), so moves at nearby letters cost little.  The targets are dependent types, so the
move lemmas are stated with `HEq`.
-/

@[expose] public section

namespace Diagram.Decide.BraidCat

open CategoryTheory MonoidalCategory BraidedCategory
open Diagram.Decide.BraidGroup (Letter)

universe v u

/-! ## Lists of strands -/

section Lists

variable {α : Type u}

/-- Exchange the entries `p` and `p + 1` (unchanged out of range). -/
def swapAt : Nat → List α → List α
  | 0, a :: b :: l => b :: a :: l
  | p + 1, a :: l => a :: swapAt p l
  | _, l => l

/-- The strands after a word. -/
def applyW : List Letter → List α → List α
  | [], c => c
  | x :: w, c => applyW w (swapAt x.1 c)

theorem length_swapAt : ∀ (p : Nat) (c : List α), (swapAt p c).length = c.length
  | 0, _ :: _ :: _ => rfl
  | 0, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [] => rfl
  | p + 1, _ :: l => by simp [swapAt, length_swapAt p l]

theorem length_applyW : ∀ (w : List Letter) (c : List α), (applyW w c).length = c.length
  | [], _ => rfl
  | x :: w, c => by rw [applyW, length_applyW w, length_swapAt]

theorem applyW_append : ∀ (u v : List Letter) (c : List α),
    applyW (u ++ v) c = applyW v (applyW u c)
  | [], _, _ => rfl
  | x :: u, v, c => applyW_append u v (swapAt x.1 c)

theorem swapAt_swapAt : ∀ (p : Nat) (c : List α), swapAt p (swapAt p c) = c
  | 0, _ :: _ :: _ => rfl
  | 0, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [] => rfl
  | p + 1, a :: l => by simp [swapAt, swapAt_swapAt p l]

theorem swapAt_comm : ∀ (p q : Nat) (c : List α), p + 2 ≤ q →
    swapAt p (swapAt q c) = swapAt q (swapAt p c)
  | 0, q + 2, a :: b :: l, _ => rfl
  | 0, _, [], _ => by cases ‹Nat› <;> rfl
  | 0, q + 2, [a], _ => rfl
  | p + 1, q + 1, [], _ => rfl
  | p + 1, q + 1, a :: l, h => by
    simp [swapAt, swapAt_comm p q l (by omega)]

theorem swapAt_yb : ∀ (p : Nat) (c : List α), p + 2 < c.length →
    swapAt p (swapAt (p + 1) (swapAt p c)) = swapAt (p + 1) (swapAt p (swapAt (p + 1) c))
  | 0, _ :: _ :: _ :: _, _ => rfl
  | p + 1, a :: l, h => by
    simp only [swapAt]
    rw [swapAt_yb p l (by simp at h; omega)]

end Lists

/-! ## Moves on words -/

/-- A move on a word, at a 0-based letter position. -/
inductive Move where
  /-- Exchange letters `i`, `i + 1`, which are far apart. -/
  | comm (i : Nat)
  /-- Replace letters `i, i + 1, i + 2` (`σₚσ_qσₚ`, `p`, `q` adjacent, one sign) by `σ_qσₚσ_q`. -/
  | yb (i : Nat)
  /-- Delete letters `i`, `i + 1`, an inverse pair `σₚ^±σₚ^∓`. -/
  | cancel (i : Nat)
  /-- Insert the inverse pair `σₚ^s σₚ^(!s)` before letter `i`. -/
  | insert (i p : Nat) (s : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The letter position of a move. -/
def Move.pos : Move → Nat
  | .comm i | .yb i | .cancel i | .insert i _ _ => i

/-- Apply a move at the front of a word on `n` strands (`none` if it does not apply).  The tests
are Boolean operations on literals, which the kernel evaluates directly. -/
def Move.front (n : Nat) : Move → List Letter → Option (List Letter)
  | .comm _, (p, s) :: (q, t) :: r =>
    if (p + 2).ble q || (q + 2).ble p then some ((q, t) :: (p, s) :: r) else none
  | .yb _, (p, s) :: (q, t) :: (p', s') :: r =>
    if p.beq p' && s == t && s == s' && ((p + 1).beq q || (q + 1).beq p) &&
        (p + 2).ble n && (q + 2).ble n then
      some ((q, s) :: (p, s) :: (q, s) :: r)
    else none
  | .cancel _, (p, s) :: (q, t) :: r => if p.beq q && t == !s then some r else none
  | .insert _ p s, w => some ((p, s) :: (p, !s) :: w)
  | _, _ => none

/-- Move the cursor of a word `pre.reverse ++ post` forward by `d` letters. -/
def fwdN : Nat → List Letter → List Letter → Option (List Letter × List Letter)
  | 0, pre, post => some (pre, post)
  | d + 1, pre, x :: post => fwdN d (x :: pre) post
  | _ + 1, _, [] => none

/-- Move the cursor back by `d` letters. -/
def bwdN : Nat → List Letter → List Letter → Option (List Letter × List Letter)
  | 0, pre, post => some (pre, post)
  | d + 1, x :: pre, post => bwdN d pre (x :: post)
  | _ + 1, [], _ => none

/-- Move the cursor from letter `k` to letter `i`. -/
def seek (k i : Nat) (pre post : List Letter) : Option (List Letter × List Letter) :=
  if k.ble i then fwdN (i - k) pre post else bwdN (k - i) pre post

/-- Apply moves in order to the word `pre.reverse ++ post`, with the cursor at letter `k`.  Each
move is applied at its letter, the cursor moving there first, so a run of nearby moves costs
little. -/
def runZ (n : Nat) : List Move → Nat → List Letter → List Letter → Option (List Letter)
  | [], _, pre, post => some (pre.reverseAux post)
  | m :: ms, k, pre, post => match seek k m.pos pre post with
    | some (pre', post') => match m.front n post' with
      | some post'' => runZ n ms m.pos pre' post''
      | none => none
    | none => none

/-- Apply moves in order. -/
def run (n : Nat) (ms : List Move) (w : List Letter) : Option (List Letter) := runZ n ms 0 [] w

/-- Both words reach the same word. -/
def check (n : Nat) (ms ms' : List Move) (w w' : List Letter) : Bool :=
  match run n ms w, run n ms' w' with
  | some a, some b => a == b
  | _, _ => false

/-! ## Words as morphisms -/

section Cat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The tensor product of a list of strands, `a ⊗ (b ⊗ (… ⊗ 𝟙_))`. -/
def tens : List C → C
  | [] => 𝟙_ C
  | a :: l => a ⊗ tens l

/-- The crossing of the strands `p` and `p + 1` (inverse when `s`; the identity out of range). -/
def crossAt : (p : Nat) → Bool → (c : List C) → (tens c ⟶ tens (swapAt p c))
  | 0, s, a :: b :: l => (α_ a b (tens l)).inv ≫
      (if s then (β_ b a).inv else (β_ a b).hom) ▷ tens l ≫ (α_ b a (tens l)).hom
  | p + 1, s, a :: l => a ◁ crossAt p s l
  | 0, _, [] => 𝟙 _
  | 0, _, [_] => 𝟙 _
  | _ + 1, _, [] => 𝟙 _

/-- A word as a morphism: its letters, first letter first. -/
def wordHom : (w : List Letter) → (c : List C) → (tens c ⟶ tens (applyW w c))
  | [], _ => 𝟙 _
  | x :: w, c => crossAt x.1 x.2 c ≫ wordHom w (swapAt x.1 c)

/-! ### `HEq` of morphisms with different targets -/

omit [MonoidalCategory C] [BraidedCategory C] in
theorem heq_comp_left {X Y Z Z' : C} (f : X ⟶ Y) {g : Y ⟶ Z} {g' : Y ⟶ Z'} (hZ : Z = Z')
    (h : HEq g g') : HEq (f ≫ g) (f ≫ g') := by
  subst hZ; rw [eq_of_heq h]

omit [MonoidalCategory C] [BraidedCategory C] in
theorem heq_comp {X Y Y' Z Z' : C} {f : X ⟶ Y} {f' : X ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hY : Y = Y') (hZ : Z = Z') (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hY hZ; rw [eq_of_heq hf, eq_of_heq hg]

omit [BraidedCategory C] in
theorem heq_whiskerLeft (a : C) {X Y Y' : C} {f : X ⟶ Y} {f' : X ⟶ Y'} (hY : Y = Y')
    (h : HEq f f') : HEq (a ◁ f) (a ◁ f') := by
  subst hY; rw [eq_of_heq h]

theorem heq_wordHom (w : List Letter) {c c' : List C} (h : c = c') :
    HEq (wordHom w c) (wordHom w c') := by
  subst h; rfl

theorem wordHom_append : ∀ (u v : List Letter) (c : List C),
    HEq (wordHom (u ++ v) c) (wordHom u c ≫ wordHom v (applyW u c))
  | [], v, c => by simp [wordHom, applyW]
  | x :: u, v, c => by
    show HEq (crossAt x.1 x.2 c ≫ wordHom (u ++ v) (swapAt x.1 c))
      ((crossAt x.1 x.2 c ≫ wordHom u (swapAt x.1 c)) ≫ wordHom v (applyW u (swapAt x.1 c)))
    rw [Category.assoc]
    exact heq_comp_left _ (congrArg tens (applyW_append u v _)) (wordHom_append u v _)

/-- A move inside a word: if two subwords give the same morphism and the same strands, so do the
words around them. -/
theorem wordHom_congr (u v X Y : List Letter) (c : List C)
    (hs : applyW X (applyW u c) = applyW Y (applyW u c))
    (h : HEq (wordHom X (applyW u c)) (wordHom Y (applyW u c))) :
    HEq (wordHom (u ++ X ++ v) c) (wordHom (u ++ Y ++ v) c) := by
  rw [List.append_assoc, List.append_assoc]
  refine (wordHom_append u (X ++ v) c).trans (HEq.trans ?_ (wordHom_append u (Y ++ v) c).symm)
  refine heq_comp_left _ ?_ ?_
  · rw [applyW_append, applyW_append, hs]
  refine (wordHom_append X v _).trans (HEq.trans ?_ (wordHom_append Y v _).symm)
  exact heq_comp (congrArg tens hs) (by rw [hs]) h (heq_wordHom v hs)

/-! ### The relations -/

/-- The Yang–Baxter equation for inverse crossings. -/
theorem yang_baxter_inv (X Y Z : C) :
    (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫
      (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom =
      Z ◁ (β_ X Y).inv ≫ (α_ Z X Y).inv ≫ (β_ X Z).inv ▷ Y ≫ (α_ X Z Y).hom ≫
        X ◁ (β_ Y Z).inv := by
  have h := congrArg Iso.inv (yang_baxter_iso X Y Z)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Category.assoc] using h

omit [BraidedCategory C] in
/-- A crossing at the head commutes with any morphism on the tail. -/
theorem head_natural (a b : C) {T T' : C} (f : a ⊗ b ⟶ b ⊗ a) (g : T ⟶ T') :
    ((α_ a b T).inv ≫ f ▷ T ≫ (α_ b a T).hom) ≫ b ◁ a ◁ g =
      a ◁ b ◁ g ≫ (α_ a b T').inv ≫ f ▷ T' ≫ (α_ b a T').hom := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

theorem crossAt_comm (s t : Bool) : ∀ (p q : Nat) (c : List C), p + 2 ≤ q →
    HEq (crossAt p s c ≫ crossAt q t (swapAt p c)) (crossAt q t c ≫ crossAt p s (swapAt q c))
  | 0, q + 2, a :: b :: l, _ => heq_of_eq (head_natural a b _ _)
  | 0, q + 2, [], _ => by simp [crossAt, swapAt]
  | 0, q + 2, [a], _ => by simp [crossAt, swapAt]; rfl
  | p + 1, q + 1, [], _ => by simp [crossAt, swapAt]
  | p + 1, q + 1, a :: l, h => by
    show HEq (a ◁ crossAt p s l ≫ a ◁ crossAt q t (swapAt p l))
      (a ◁ crossAt q t l ≫ a ◁ crossAt p s (swapAt q l))
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    exact heq_whiskerLeft a (congrArg tens (swapAt_comm p q l (by omega))).symm
      (crossAt_comm s t p q l (by omega))

theorem crossAt_cancel (s : Bool) : ∀ (p : Nat) (c : List C),
    HEq (crossAt p s c ≫ crossAt p (!s) (swapAt p c)) (𝟙 (tens c))
  | 0, a :: b :: l => by
    apply heq_of_eq
    cases s <;> simp [crossAt, swapAt, tens]
  | 0, [] => by simp [crossAt, swapAt]
  | 0, [_] => by simp [crossAt, swapAt]
  | _ + 1, [] => by simp [crossAt, swapAt]
  | p + 1, a :: l => by
    show HEq (a ◁ crossAt p s l ≫ a ◁ crossAt p (!s) (swapAt p l)) (𝟙 (a ⊗ tens l))
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
    exact heq_whiskerLeft a (congrArg tens (swapAt_swapAt p l)) (crossAt_cancel s p l)

/-- Yang–Baxter at the head, with a tail. -/
theorem yb_head (s : Bool) (a b d : C) (l : List C) :
    crossAt 0 s (a :: b :: d :: l) ≫ crossAt 1 s (b :: a :: d :: l) ≫
        crossAt 0 s (b :: d :: a :: l) =
      crossAt 1 s (a :: b :: d :: l) ≫ crossAt 0 s (a :: d :: b :: l) ≫
        crossAt 1 s (d :: a :: b :: l) := by
  let T := tens l
  cases s
  · have key : ((α_ a b (d ⊗ T)).inv ≫ (β_ a b).hom ▷ (d ⊗ T) ≫ (α_ b a (d ⊗ T)).hom) ≫
        (b ◁ ((α_ a d T).inv ≫ (β_ a d).hom ▷ T ≫ (α_ d a T).hom)) ≫
        ((α_ b d (a ⊗ T)).inv ≫ (β_ b d).hom ▷ (a ⊗ T) ≫ (α_ d b (a ⊗ T)).hom) =
        (a ◁ ((α_ b d T).inv ≫ (β_ b d).hom ▷ T ≫ (α_ d b T).hom)) ≫
        ((α_ a d (b ⊗ T)).inv ≫ (β_ a d).hom ▷ (b ⊗ T) ≫ (α_ d a (b ⊗ T)).hom) ≫
        (d ◁ ((α_ a b T).inv ≫ (β_ a b).hom ▷ T ≫ (α_ b a T).hom)) := by
      calc _ = 𝟙 (a ⊗ (b ⊗ (d ⊗ T))) ⊗≫ ((α_ a b d).inv ≫ (β_ a b).hom ▷ d ≫ (α_ b a d).hom ≫
            b ◁ (β_ a d).hom ≫ (α_ b d a).inv ≫ (β_ b d).hom ▷ a ≫ (α_ d b a).hom) ▷ T ⊗≫
            𝟙 (d ⊗ (b ⊗ (a ⊗ T))) := by monoidal
        _ = 𝟙 (a ⊗ (b ⊗ (d ⊗ T))) ⊗≫ (a ◁ (β_ b d).hom ≫ (α_ a d b).inv ≫ (β_ a d).hom ▷ b ≫
            (α_ d a b).hom ≫ d ◁ (β_ a b).hom) ▷ T ⊗≫ 𝟙 (d ⊗ (b ⊗ (a ⊗ T))) := by
          rw [yang_baxter]
        _ = _ := by monoidal
    exact key
  · have key : ((α_ a b (d ⊗ T)).inv ≫ (β_ b a).inv ▷ (d ⊗ T) ≫ (α_ b a (d ⊗ T)).hom) ≫
        (b ◁ ((α_ a d T).inv ≫ (β_ d a).inv ▷ T ≫ (α_ d a T).hom)) ≫
        ((α_ b d (a ⊗ T)).inv ≫ (β_ d b).inv ▷ (a ⊗ T) ≫ (α_ d b (a ⊗ T)).hom) =
        (a ◁ ((α_ b d T).inv ≫ (β_ d b).inv ▷ T ≫ (α_ d b T).hom)) ≫
        ((α_ a d (b ⊗ T)).inv ≫ (β_ d a).inv ▷ (b ⊗ T) ≫ (α_ d a (b ⊗ T)).hom) ≫
        (d ◁ ((α_ a b T).inv ≫ (β_ b a).inv ▷ T ≫ (α_ b a T).hom)) := by
      calc _ = 𝟙 (a ⊗ (b ⊗ (d ⊗ T))) ⊗≫ ((α_ a b d).inv ≫ (β_ b a).inv ▷ d ≫ (α_ b a d).hom ≫
            b ◁ (β_ d a).inv ≫ (α_ b d a).inv ≫ (β_ d b).inv ▷ a ≫ (α_ d b a).hom) ▷ T ⊗≫
            𝟙 (d ⊗ (b ⊗ (a ⊗ T))) := by monoidal
        _ = 𝟙 (a ⊗ (b ⊗ (d ⊗ T))) ⊗≫ (a ◁ (β_ d b).inv ≫ (α_ a d b).inv ≫ (β_ d a).inv ▷ b ≫
            (α_ d a b).hom ≫ d ◁ (β_ b a).inv) ▷ T ⊗≫ 𝟙 (d ⊗ (b ⊗ (a ⊗ T))) := by
          rw [yang_baxter_inv d b a]
        _ = _ := by monoidal
    exact key

theorem crossAt_yb (s : Bool) : ∀ (p : Nat) (c : List C), p + 2 < c.length →
    HEq (crossAt p s c ≫ crossAt (p + 1) s (swapAt p c) ≫
        crossAt p s (swapAt (p + 1) (swapAt p c)))
      (crossAt (p + 1) s c ≫ crossAt p s (swapAt (p + 1) c) ≫
        crossAt (p + 1) s (swapAt p (swapAt (p + 1) c)))
  | 0, a :: b :: d :: l, _ => heq_of_eq (yb_head s a b d l)
  | 0, [], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | 0, [_, _], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)
  | p + 1, a :: l, h => by
    show HEq (a ◁ crossAt p s l ≫ a ◁ crossAt (p + 1) s (swapAt p l) ≫
        a ◁ crossAt p s (swapAt (p + 1) (swapAt p l)))
      (a ◁ crossAt (p + 1) s l ≫ a ◁ crossAt p s (swapAt (p + 1) l) ≫
        a ◁ crossAt (p + 1) s (swapAt p (swapAt (p + 1) l)))
    simp only [← MonoidalCategory.whiskerLeft_comp]
    exact heq_whiskerLeft a (congrArg tens (swapAt_yb p l (by simp at h; omega)))
      (crossAt_yb s p l (by simp at h; omega))

/-! ### Moves preserve the morphism -/

theorem wordHom_two (x y : Letter) (c : List C) :
    wordHom [x, y] c = crossAt x.1 x.2 c ≫ crossAt y.1 y.2 (swapAt x.1 c) := by
  dsimp only [wordHom]; erw [Category.comp_id]; rfl

theorem wordHom_three (x y z : Letter) (c : List C) :
    wordHom [x, y, z] c = crossAt x.1 x.2 c ≫ crossAt y.1 y.2 (swapAt x.1 c) ≫
      crossAt z.1 z.2 (swapAt y.1 (swapAt x.1 c)) := by
  dsimp only [wordHom]; erw [Category.comp_id]; rfl

/-- A move at the front: the subword `X` becomes `Y`. -/
theorem front_of {X Y r : List Letter} (c : List C) (hs : applyW X c = applyW Y c)
    (h : HEq (wordHom X c) (wordHom Y c)) :
    applyW (X ++ r) c = applyW (Y ++ r) c ∧ HEq (wordHom (X ++ r) c) (wordHom (Y ++ r) c) :=
  ⟨by rw [applyW_append, applyW_append, hs], wordHom_congr [] r X Y c hs h⟩

theorem Move.front_spec {n : Nat} {m : Move} {w w' : List Letter} (h : m.front n w = some w')
    (c : List C) (hc : c.length = n) :
    applyW w c = applyW w' c ∧ HEq (wordHom w c) (wordHom w' c) := by
  match m, w, h with
  | .comm _, (p, s) :: (q, t) :: r, h =>
    simp only [Move.front, Bool.or_eq_true, Nat.ble_eq] at h
    split at h
    · rename_i hf
      obtain rfl := Option.some.inj h
      refine front_of (X := [(p, s), (q, t)]) (Y := [(q, t), (p, s)]) (r := r) c ?_ ?_
      · rcases hf with hf | hf
        · exact (swapAt_comm p q _ hf).symm
        · exact swapAt_comm q p _ hf
      · rw [wordHom_two, wordHom_two]
        rcases hf with hf | hf
        · exact crossAt_comm s t p q _ hf
        · exact (crossAt_comm t s q p _ hf).symm
    · cases h
  | .yb _, (p, s) :: (q, t) :: (p', s') :: r, h =>
    simp only [Move.front, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
      beq_iff_eq] at h
    split at h
    · rename_i hc'
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hq⟩, hp⟩, hq'⟩ := hc'
      obtain rfl := Option.some.inj h
      refine front_of (X := [(p, s), (q, s), (p, s)]) (Y := [(q, s), (p, s), (q, s)]) (r := r)
        c ?_ ?_
      · rcases hq with rfl | rfl
        · exact swapAt_yb p _ (by omega)
        · exact (swapAt_yb q _ (by omega)).symm
      · rw [wordHom_three, wordHom_three]
        rcases hq with rfl | rfl
        · exact crossAt_yb s p _ (by omega)
        · exact (crossAt_yb s q _ (by omega)).symm
    · cases h
  | .cancel _, (p, s) :: (q, t) :: r, h =>
    simp only [Move.front, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    split at h
    · rename_i hc'
      obtain ⟨rfl, rfl⟩ := hc'
      obtain rfl := Option.some.inj h
      have := front_of (X := [(p, s), (p, !s)]) (Y := []) (r := r) c (swapAt_swapAt p _)
        (by rw [wordHom_two]; exact crossAt_cancel s p _)
      simpa using this
    · cases h
  | .insert _ p s, w, h =>
    simp only [Move.front, Option.some.injEq] at h
    subst h
    have := front_of (X := []) (Y := [(p, s), (p, !s)]) (r := w) c (swapAt_swapAt p _).symm
      (by rw [wordHom_two]; exact (crossAt_cancel s p _).symm)
    simpa using this
  | .comm _, [], h | .comm _, [_], h | .yb _, [], h | .yb _, [_], h | .yb _, [_, _], h
  | .cancel _, [], h | .cancel _, [_], h => simp [Move.front] at h

theorem prefix_spec {X Y : List Letter} : ∀ (u : List Letter) (c : List C),
    (applyW X (applyW u c) = applyW Y (applyW u c) ∧
      HEq (wordHom X (applyW u c)) (wordHom Y (applyW u c))) →
    applyW (u ++ X) c = applyW (u ++ Y) c ∧ HEq (wordHom (u ++ X) c) (wordHom (u ++ Y) c)
  | [], _, h => h
  | x :: u, c, h => by
    have ih := prefix_spec u (swapAt x.1 c) h
    exact ⟨ih.1, heq_comp_left _ (congrArg tens ih.1) ih.2⟩

theorem fwdN_spec : ∀ (d : Nat) {pre post pre' post' : List Letter},
    fwdN d pre post = some (pre', post') → pre'.reverse ++ post' = pre.reverse ++ post
  | 0, _, _, _, _, h => by simp only [fwdN, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1, h.2]
  | d + 1, pre, x :: post, _, _, h => by
    rw [fwdN_spec d h]; simp
  | _ + 1, _, [], _, _, h => by simp [fwdN] at h

theorem bwdN_spec : ∀ (d : Nat) {pre post pre' post' : List Letter},
    bwdN d pre post = some (pre', post') → pre'.reverse ++ post' = pre.reverse ++ post
  | 0, _, _, _, _, h => by simp only [bwdN, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1, h.2]
  | d + 1, x :: pre, post, _, _, h => by
    rw [bwdN_spec d h]; simp
  | _ + 1, [], _, _, _, h => by simp [bwdN] at h

theorem seek_spec {k i : Nat} {pre post pre' post' : List Letter}
    (h : seek k i pre post = some (pre', post')) : pre'.reverse ++ post' = pre.reverse ++ post := by
  unfold seek at h
  split at h
  · exact fwdN_spec _ h
  · exact bwdN_spec _ h

theorem runZ_heq {n : Nat} : ∀ {ms : List Move} {k : Nat} {pre post w' : List Letter},
    runZ n ms k pre post = some w' → ∀ (c : List C), c.length = n →
    HEq (wordHom (pre.reverse ++ post) c) (wordHom w' c)
  | [], _, pre, post, w', h, c, _ => by
    simp only [runZ, Option.some.injEq] at h
    subst h
    rw [List.reverseAux_eq]
  | m :: ms, k, pre, post, w', h, c, hc => by
    simp only [runZ] at h
    split at h
    · rename_i pre' post' hs
      split at h
      · rename_i post'' hf
        have e := seek_spec hs
        have hm := prefix_spec pre'.reverse c
          (Move.front_spec hf (applyW pre'.reverse c) (by rw [length_applyW, hc]))
        rw [← e]
        exact hm.2.trans (runZ_heq h c hc)
      · cases h
    · cases h

theorem run_heq {n : Nat} {ms : List Move} {w w' : List Letter} (h : run n ms w = some w')
    (c : List C) (hc : c.length = n) : HEq (wordHom w c) (wordHom w' c) :=
  runZ_heq h c hc

/-- **A braid identity by one evaluation.** If both words reach the same word by the moves, they
give the same morphism on every list of `n` strands. -/
theorem wordHom_heq_of_check {n : Nat} {ms ms' : List Move} {w w' : List Letter}
    (h : check n ms ms' w w' = true) (c : List C) (hc : c.length = n) :
    HEq (wordHom w c) (wordHom w' c) := by
  unfold check at h
  split at h
  · rename_i a b ha hb
    obtain rfl := beq_iff_eq.mp h
    exact (run_heq ha c hc).trans (run_heq hb c hc).symm
  · cases h

end Cat

end Diagram.Decide.BraidCat
