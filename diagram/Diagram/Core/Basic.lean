module

/-!
# Diagram.Core.Basic — generators, orientations, boundaries and heights

Lean/Std only.  Everything here is finite, first-order and computable, and every
function is structurally recursive so that small instances reduce in the kernel
(`decide`/`rfl`).

Conventions (PLAN §2.2):

* A zigzag of length `k` has `k` singular heights `S0 … S(k-1)` and `k+1` regular
  heights `R0 … Rk`, interleaved `R0 S0 R1 … S(k-1) Rk`.  Length `0` is allowed: one
  regular height and no singular one.
* `Height.toNat` is the interleaved position: `Rᵢ ↦ 2i`, `Sᵢ ↦ 2i+1`
  (the homotopy-rs encoding).  A zigzag of length `k` therefore has `2k+1` positions.
* `HeightIn k` is the *checked* height: a tagged `Fin (k+1)` (regular) or `Fin k`
  (singular).  The raw `Height` is what codecs carry; `HeightIn.decode?` is the
  partial decoder and the round-trip theorems below are the codec contract.
-/

@[expose] public section

namespace Diagram.Core

/-- Point orientation (homotopy-rs `Orientation`).  `zero` marks a cancelled
occurrence and needs cancellation evidence wherever it is introduced. -/
inductive Orientation where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr, Inhabited

namespace Orientation

/-- The orientation monoid: `zero` absorbs, `pos` is the unit, `neg * neg = pos`. -/
def mul : Orientation → Orientation → Orientation
  | zero, _ => zero
  | _, zero => zero
  | pos, o => o
  | neg, pos => neg
  | neg, neg => pos

instance : Mul Orientation := ⟨mul⟩

theorem pos_mul (o : Orientation) : pos * o = o := by cases o <;> rfl
theorem mul_pos (o : Orientation) : o * pos = o := by cases o <;> rfl
theorem mul_assoc (a b c : Orientation) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl

end Orientation

/-- A generator reference: a stable numeric name and its dimension. -/
structure Gen where
  id : Nat
  dim : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Which end of a globular boundary. -/
inductive Boundary where
  | source
  | target
  deriving DecidableEq, Repr, Inhabited

/-- An iterated boundary `∂^(depth+1)_b`: take the `b`-boundary `depth + 1` times.
For a generator of dimension `n` the selected boundary diagram has dimension
`n - 1 - depth`.  (By globularity the iterated `b`-boundary does not depend on
which boundary was taken at the inner steps.) -/
structure BoundaryPath where
  boundary : Boundary
  depth : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A raw height, as carried by codecs: not yet checked against a length. -/
inductive Height where
  | regular (i : Nat)
  | singular (i : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Height

/-- Interleaved position: `Rᵢ ↦ 2i`, `Sᵢ ↦ 2i+1`. -/
def toNat : Height → Nat
  | regular i => 2 * i
  | singular i => 2 * i + 1

/-- Inverse of `toNat`. -/
def ofNat (n : Nat) : Height :=
  if n % 2 = 0 then regular (n / 2) else singular (n / 2)

theorem ofNat_toNat (h : Height) : ofNat h.toNat = h := by
  cases h with
  | regular i =>
    have h1 : 2 * i % 2 = 0 := by omega
    have h2 : 2 * i / 2 = i := by omega
    simp [toNat, ofNat, h2]
  | singular i =>
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [toNat, ofNat, h1, h2]

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n := by
  unfold ofNat
  split <;> simp only [toNat] <;> omega

theorem toNat_injective {h h' : Height} (e : h.toNat = h'.toNat) : h = h' := by
  rw [← ofNat_toNat h, e, ofNat_toNat]

/-- Validity in a zigzag of length `k`. -/
def valid (k : Nat) : Height → Bool
  | regular i => decide (i ≤ k)
  | singular i => decide (i < k)

theorem valid_iff_toNat_lt (k : Nat) (h : Height) : h.valid k = true ↔ h.toNat < 2 * k + 1 := by
  cases h <;> simp [valid, toNat] <;> omega

/-- Lexicographic strict order on coordinate vectors (by `toNat`), structurally
recursive so that it reduces in the kernel. -/
def lexLt : List Height → List Height → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat = b.toNat then lexLt as bs else false

end Height

/-- A checked height in a zigzag of length `k`. -/
inductive HeightIn (k : Nat) where
  | regular (i : Fin (k + 1))
  | singular (i : Fin k)
  deriving DecidableEq, Repr

namespace HeightIn

variable {k : Nat}

/-- Total erasure to the raw code. -/
def toHeight : HeightIn k → Height
  | regular i => .regular i.val
  | singular i => .singular i.val

/-- Partial decoding of a raw height, rejecting out-of-range indices. -/
def decode? (k : Nat) : Height → Option (HeightIn k)
  | .regular i => if h : i < k + 1 then some (regular ⟨i, h⟩) else none
  | .singular i => if h : i < k then some (singular ⟨i, h⟩) else none

theorem decode?_toHeight (h : HeightIn k) : decode? k h.toHeight = some h := by
  cases h with
  | regular i => simp [toHeight, decode?, i.isLt]
  | singular i => simp [toHeight, decode?, i.isLt]

theorem toHeight_of_decode? {r : Height} {h : HeightIn k} (e : decode? k r = some h) :
    h.toHeight = r := by
  cases r with
  | regular i =>
    simp only [decode?] at e
    split at e
    · cases e; rfl
    · cases e
  | singular i =>
    simp only [decode?] at e
    split at e
    · cases e; rfl
    · cases e

theorem decode?_isSome_iff (r : Height) : (decode? k r).isSome = r.valid k := by
  cases r with
  | regular i =>
    simp only [decode?, Height.valid]
    by_cases h : i < k + 1
    · simp [h]; omega
    · simp [h]; omega
  | singular i =>
    simp only [decode?, Height.valid]
    by_cases h : i < k <;> simp [h]

/-- Interleaved position of a checked height; always `< 2k+1`. -/
def toNat (h : HeightIn k) : Nat := h.toHeight.toNat

theorem toNat_lt (h : HeightIn k) : h.toNat < 2 * k + 1 := by
  cases h with
  | regular i => have := i.isLt; simp only [toNat, toHeight, Height.toNat]; omega
  | singular i => have := i.isLt; simp only [toNat, toHeight, Height.toNat]; omega

/-- Decode an interleaved position. -/
def ofNat? (k n : Nat) : Option (HeightIn k) := decode? k (Height.ofNat n)

theorem ofNat?_toNat (h : HeightIn k) : ofNat? k h.toNat = some h := by
  simp [ofNat?, toNat, Height.ofNat_toNat, decode?_toHeight]

theorem toNat_of_ofNat? {n : Nat} {h : HeightIn k} (e : ofNat? k n = some h) : h.toNat = n := by
  simp only [toNat, toHeight_of_decode? e, Height.toNat_ofNat]

end HeightIn

/-- Slice index of the *closed* (compactified) zigzag: the two boundaries plus
the interior heights.  The open zigzag (interior only) is what checking uses. -/
inductive SliceIndex (k : Nat) where
  | boundary (b : Boundary)
  | interior (h : HeightIn k)
  deriving DecidableEq, Repr

end Diagram.Core
