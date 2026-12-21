import Diagram.Tactic.Internal

/-!
# Eckmann–Hilton shapes in dimensions 2 and 3 (smoke tests)

Two scalars `a b : id x ⇒ id x`.  In dimension 2: the vertical composites `a ; b`, `b ; a`,
the horizontal composites (equal to the vertical ones, as whiskering by `id x` is trivial)
and the *side-by-side* diagram with both scalars at one height.  In dimension 3: the
interchange contraction `a ; b ⇛ a|b` and the half braid `a ; b ⇛ b ; a` (contract, then
expand), written as codes and checked against the **computed** signature: the contraction
witnesses insert the other scalar, and every commutativity square holds with exact labels.
These are homotopies built from the free presentation; no generator is added for them.
-/

open Diagram.Core Diagram.Internal

namespace K1EckmannHiltonTest

diagram_signature EH where
  object x
  cell a b : id x => id x

/-- The single port of a scalar: its surrounding region (the source and target of a
length-0 boundary are one stratum). -/
def L : FrameLabel := ⟨⟨.source, 1⟩, [[]]⟩

example : (EH.sig.find? ⟨1, 2⟩).map (·.ports) = some [(L, ⟨0, 0⟩)] := by decide

def px : Cell0 := ⟨⟨0, 0⟩, .pos⟩
def pa : Cell0 := ⟨⟨1, 2⟩, .pos⟩
def pb : Cell0 := ⟨⟨2, 2⟩, .pos⟩

/-- Insert a scalar point `p` into a 1-diagram at index `i`. -/
def ins (p : Cell0) (i : Nat) : Cone (Rew 0) :=
  ⟨i, { source := [], target := ⟨.step px p (some L), .step px p (some L)⟩,
        reg := [.step px p (some L)], sing := [] }⟩

/-- The identity 1-diagram on `x`. -/
def idx : Diag 1 := Diag.identity (Diag.point px)

example : EH.a = Diag.mk idx [⟨Rew.mk [ins pa 0], Rew.mk [ins pa 0]⟩] := by decide

/-! ## Dimension 2 -/

def ab : Diag 2 := diagram% EH (a ; b)
def ba : Diag 2 := diagram% EH (b ; a)

/-- Horizontal composition of scalars is vertical composition (whiskering by `id x`). -/
example : diagram% EH (a ⊗ b) = ab := by decide

/-- Both scalars at the same height. -/
def side : Diag 2 :=
  Diag.mk idx [⟨Rew.mk [ins pa 0, ins pb 0], Rew.mk [ins pa 0, ins pb 0]⟩]

example : isOk (ab.check EH.sig) = true := by decide
example : isOk (side.check EH.sig) = true := by decide
example : ab ≠ ba := by decide

/-! ## Dimension 3 -/

/-- The cospans of `a ; b`, and of the side-by-side diagram. -/
def ca : Cospan (Rew 1) := ⟨Rew.mk [ins pa 0], Rew.mk [ins pa 0]⟩
def cb : Cospan (Rew 1) := ⟨Rew.mk [ins pb 0], Rew.mk [ins pb 0]⟩
def cab : Cospan (Rew 1) := ⟨Rew.mk [ins pa 0, ins pb 0], Rew.mk [ins pa 0, ins pb 0]⟩

/-- Contract `a ; b` (or `b ; a`, with `first` the upper scalar) onto `side`: one cone over
both heights; the singular witnesses insert the other scalar on the correct side. -/
def contract (first : Bool) : Rew 2 := Rew.mk
  [⟨0, { source := if first then [ca, cb] else [cb, ca], target := cab,
         sing := if first then [Rew.mk [ins pb 1], Rew.mk [ins pa 0]]
                 else [Rew.mk [ins pa 0], Rew.mk [ins pb 1]],
         reg := [cab.fwd, cab.fwd, cab.fwd] }⟩]

/-- The interchange contraction `a ; b ⇛ side`. -/
def interchange : Diag 3 := Diag.mk ab [⟨contract true, Rew.id 2⟩]

/-- The half braid `a ; b ⇛ b ; a`: contract, then expand. -/
def halfBraid : Diag 3 := Diag.mk ab [⟨contract true, Rew.id 2⟩, ⟨Rew.id 2, contract false⟩]

example : interchange.check EH.sig = .ok () := by decide
example : interchange.tgt EH.sig = .ok side := by decide
example : halfBraid.check EH.sig = .ok () := by decide
example : halfBraid.tgt EH.sig = .ok ba := by decide

/-- As a checked 3-cell. -/
def halfBraidCell : Cell EH 3 ab ba := ⟨halfBraid, by decide, by decide⟩

/-- The same expansion with the scalars on the wrong sides is rejected: the witnesses do
not commute with the cospans (exact label comparison catches the swapped insertion). -/
def badContract : Rew 2 := Rew.mk
  [⟨0, { source := [ca, cb], target := cab,
         sing := [Rew.mk [ins pb 0], Rew.mk [ins pa 0]],
         reg := [cab.fwd, cab.fwd, cab.fwd] }⟩]

example : isOk ((Diag.mk ab [⟨badContract, Rew.id 2⟩] : Diag 3).check EH.sig) = false := by decide

end K1EckmannHiltonTest
