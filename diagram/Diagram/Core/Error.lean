module

public import Diagram.Core.Code

/-!
# Diagram.Core.Error — typed errors

Every total check returns `Except CoreError _`.  The error names the *first*
violated invariant, the dimension of the level that detected it and a trace of
indices (outermost first) locating it: cospan index, cone index, slice position.
-/

@[expose] public section

namespace Diagram.Core

/-- Why a frame label was rejected. -/
inductive LabelError where
  /-- A framed generator received an incidence without a label. -/
  | missing
  /-- An unframed generator received a labelled incidence. -/
  | unexpected
  /-- `depth + 1` exceeds the dimension of the target generator. -/
  | depth (depth dim : Nat)
  /-- The coordinate class is empty. -/
  | emptyClass
  /-- A coordinate vector has the wrong length for the selected boundary. -/
  | arity (expected actual : Nat)
  /-- The class is not strictly increasing (not canonical, or has duplicates). -/
  | notCanonical
  /-- Well formed, but not one of the generator's declared ports. -/
  | notAPort
  /-- A declared port, but the incidence comes from the wrong generator: the port carries
  `expected`, the incidence's source is `actual`. -/
  | portGenerator (expected actual : Gen)
  deriving DecidableEq, Repr

/-- The violated invariant. -/
inductive ErrorKind where
  | unknownGenerator (g : Gen)
  /-- An incidence must strictly raise dimension (or be a cancellation step of an invertible
  generator). -/
  | dimensionOrder (src tgt : Gen)
  /-- A point of a directed generator is not positively oriented (decision 13: only an
  invertible generator has negative and zero points). -/
  | orientation (g : Gen) (o : Orientation)
  /-- The rewrite's source does not match the slice it is applied to. -/
  | rewriteDomain
  /-- The rewrite's target does not match the slice it is matched against. -/
  | rewriteCodomain
  | label (e : LabelError) (tgt : Gen) (label : Option FrameLabel)
  /-- No row of the label composition table applies. -/
  | labelComposition (first : Option FrameLabel) (mid : Gen) (second : Option FrameLabel) (tgt : Gen)
  /-- Composing rewrites whose middle diagrams differ. -/
  | composeMismatch
  /-- Cone at `index` starts before position `pos` (out of order or overlapping). -/
  | coneOrder (index pos : Nat)
  /-- Cone at `index` of length `len` leaves a source of `size` singular heights. -/
  | coneRange (index len size : Nat)
  /-- The cone's source cospans differ from the diagram's at `index`. -/
  | coneSource (index : Nat)
  /-- The cone's target cospan is not found in the codomain. -/
  | coneTarget (index : Nat)
  /-- Wrong number of slice witnesses: expected/actual singular, expected/actual regular. -/
  | coneArity (index expSing actSing expReg actReg : Nat)
  /-- A slice witness has the wrong target. -/
  | coneSlice (index position : Nat)
  /-- Commutativity fails at the given regular position of the cone. -/
  | coneEquation (index position : Nat)
  /-- An identity cone in a canonical sparse rewrite. -/
  | identityCone (index : Nat)
  /-- Forward and backward legs of the cospan at this height disagree. -/
  | cospanMismatch (height : Nat)
  /-- Address component `position` out of range `bound` (interleaved positions). -/
  | address (position bound : Nat)
  /-- Address has the wrong number of components. -/
  | addressLength (expected actual : Nat)
  /-- Boundary depth too large for the dimension. -/
  | boundaryDepth (depth dim : Nat)
  /-- Malformed external code. -/
  | decode
  deriving DecidableEq, Repr

/-- A typed error: invariant, dimension of the detecting level, index trace. -/
structure CoreError where
  kind : ErrorKind
  dim : Nat
  trace : List Nat := []
  deriving DecidableEq, Repr

/-- Raise an error at dimension `dim`. -/
def raise {α : Type} (dim : Nat) (k : ErrorKind) : Except CoreError α :=
  .error { kind := k, dim }

/-- Prefix an index to the trace of any error. -/
def withCtx {α : Type} (i : Nat) : Except CoreError α → Except CoreError α
  | .ok a => .ok a
  | .error e => .error { e with trace := i :: e.trace }

/-- Decidable equality of results, so tests can state exact outputs and errors.
(Core does not provide this instance for `Except`.) -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- `Bool` view, convenient for kernel-checked tests. -/
def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The error kind, if any. -/
def errKind? {α : Type} : Except CoreError α → Option ErrorKind
  | .ok _ => none
  | .error e => some e.kind

/-- Structural list lookup (kernel friendly). -/
def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nth? as n

/-- Lookup with an address-style error. -/
def nthE {α : Type} (dim : Nat) (l : List α) (i : Nat) : Except CoreError α :=
  match nth? l i with
  | some a => .ok a
  | none => raise dim (.address i l.length)

end Diagram.Core
