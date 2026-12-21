module

public import Diagram.Core.Check

/-!
# Diagram.Core.Address — locations in a diagram and their codecs

A `Location` is a boundary selector (or none, for the interior) and an interior
point: one raw height per remaining dimension, outermost first.  It is checked
against a diagram by `checkLocation`; a checked location is an `Address d`.

Codecs:

* `Address.decode? : Location → Option (Address d)` and `Address.loc` (erasure),
  with `decode?_loc` and `loc_of_decode?`;
* `Location.toNats`/`Location.ofNats?` to the flat `List Nat` wire form
  (`none ↦ 0`, `∂⁻ depth k ↦ 2k+1`, `∂⁺ depth k ↦ 2k+2`, then `Height.toNat`),
  a bijection onto non-empty lists (`ofNats?_toNats`, `toNats_of_ofNats?`);
* the composite `Address.ofNats?` / `Address.toNats` with both round trips.
-/

@[expose] public section

namespace Diagram.Core

/-- A boundary selector and interior point. -/
structure Location where
  boundary : Option BoundaryPath := none
  point : List Height
  deriving DecidableEq, Repr

/-- The `b`-boundary of an `(n+1)`-diagram. -/
def Diag.boundary (sig : Signature) {n : Nat} (d : Diag (n + 1)) : Boundary → Except CoreError (Diag n)
  | .source => .ok d.src
  | .target => d.tgt sig

/-- Check a location against an `n`-diagram. -/
def checkLocation (sig : Signature) : (n : Nat) → Diag n → Location → Except CoreError Unit
  | n, d, ⟨none, p⟩ => (ops sig n).checkAddr d p
  | 0, _, ⟨some bp, _⟩ => raise 0 (.boundaryDepth bp.depth 0)
  | n + 1, d, ⟨some ⟨b, 0⟩, p⟩ => do
    let bd ← d.boundary sig b
    (ops sig n).checkAddr bd p
  | n + 1, d, ⟨some ⟨b, k + 1⟩, p⟩ => do
    let bd ← d.boundary sig b
    match checkLocation sig n bd ⟨some ⟨b, k⟩, p⟩ with
    | .ok u => .ok u
    | .error e =>
      match e.kind with
      | .boundaryDepth _ _ => raise (n + 1) (.boundaryDepth (k + 1) (n + 1))
      | _ => .error e

/-- A checked location in `d`. -/
structure Address (sig : Signature) {n : Nat} (d : Diag n) where
  loc : Location
  valid : isOk (checkLocation sig n d loc) = true

namespace Address

variable {sig : Signature} {n : Nat} {d : Diag n}

/-- Partial decoding of a location. -/
def decode? (sig : Signature) {n : Nat} (d : Diag n) (l : Location) : Option (Address sig d) :=
  if h : isOk (checkLocation sig n d l) = true then some ⟨l, h⟩ else none

theorem ext' {a b : Address sig d} (h : a.loc = b.loc) : a = b := by
  cases a; cases b; cases h; rfl

theorem decode?_loc (a : Address sig d) : decode? sig d a.loc = some a := by
  simp only [decode?, a.valid, dite_true]

theorem loc_of_decode? {l : Location} {a : Address sig d} (h : decode? sig d l = some a) :
    a.loc = l := by
  unfold decode? at h
  split at h
  · cases h; rfl
  · cases h

end Address

namespace Location

/-- Wire code of a boundary selector. -/
def encB : Option BoundaryPath → Nat
  | none => 0
  | some ⟨.source, k⟩ => 2 * k + 1
  | some ⟨.target, k⟩ => 2 * k + 2

/-- Inverse of `encB`. -/
def decB (n : Nat) : Option BoundaryPath :=
  if n = 0 then none
  else if n % 2 = 1 then some ⟨.source, (n - 1) / 2⟩ else some ⟨.target, (n - 2) / 2⟩

theorem decB_encB (b : Option BoundaryPath) : decB (encB b) = b := by
  rcases b with _ | ⟨_ | _, k⟩
  · rfl
  · simp [decB, encB]
  · simp [decB, encB]

theorem encB_decB (n : Nat) : encB (decB n) = n := by
  unfold decB
  split
  · subst_vars; rfl
  · split <;> simp only [encB] <;> omega

/-- Flat wire form. -/
def toNats (l : Location) : List Nat := encB l.boundary :: l.point.map Height.toNat

/-- Decode the flat wire form; fails only on the empty list. -/
def ofNats? : List Nat → Option Location
  | [] => none
  | b :: hs => some ⟨decB b, hs.map Height.ofNat⟩

theorem ofNats?_toNats (l : Location) : ofNats? l.toNats = some l := by
  rcases l with ⟨b, p⟩
  simp only [toNats, ofNats?, decB_encB, List.map_map, Option.some.injEq, Location.mk.injEq,
    true_and]
  have : (Height.ofNat ∘ Height.toNat) = id := funext Height.ofNat_toNat
  rw [this, List.map_id]

theorem toNats_of_ofNats? {ns : List Nat} {l : Location} (h : ofNats? ns = some l) :
    l.toNats = ns := by
  cases ns with
  | nil => cases h
  | cons b hs =>
    simp only [ofNats?, Option.some.injEq] at h
    subst h
    simp only [toNats, encB_decB, List.map_map, List.cons.injEq, true_and]
    have : (Height.toNat ∘ Height.ofNat) = id := funext Height.toNat_ofNat
    rw [this, List.map_id]

end Location

namespace Address

variable {sig : Signature} {n : Nat} {d : Diag n}

/-- Erase to the flat wire form. -/
def toNats (a : Address sig d) : List Nat := a.loc.toNats

/-- Decode the flat wire form against a diagram. -/
def ofNats? (sig : Signature) {n : Nat} (d : Diag n) (ns : List Nat) : Option (Address sig d) :=
  (Location.ofNats? ns).bind (decode? sig d)

theorem ofNats?_toNats (a : Address sig d) : ofNats? sig d a.toNats = some a := by
  simp [ofNats?, toNats, Location.ofNats?_toNats, decode?_loc]

theorem toNats_of_ofNats? {ns : List Nat} {a : Address sig d} (h : ofNats? sig d ns = some a) :
    a.toNats = ns := by
  unfold ofNats? at h
  cases hl : Location.ofNats? ns with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h
    simp only [Option.bind_some] at h
    rw [toNats, loc_of_decode? h, Location.toNats_of_ofNats? hl]

end Address

end Diagram.Core
