module

public meta import Diagram.Conventional.Select
public import Diagram.Conventional.Select

/-!
# Layered string diagrams for 2-cells of a bicategory (T1 breadth)

The bicategory backend of the conventional adapter.  A 2-cell `η : f ⟶ g` between 1-cells
`f g : a ⟶ b` of a bicategory `B` is read as a layered diagram exactly as in the monoidal case
(`Diagram.Conventional.reify`): one non-structural atom per layer, with ordered wires (atomic
1-cells).  The *regions* between the wires are the objects of `B`; they are recorded in the types
of the wires and printed by `diagram_show`.

* whiskering is `Bicategory.whiskerLeft` / `whiskerRight`, composition with coherence is
  `bicategoricalComp` (`⊗≫`), structural isomorphisms are `BicategoricalCoherence.iso`;
* there is no `⊗ₘ` to split;
* the coherence closer is Mathlib's `bicategory`.

The proof discipline is unchanged (PLAN §8.2 C2): factor by coherence, `congrArg` on an explicit
one-hole context, redisplay by coherence.  The whole engine (data types, reading, windowed
exchanges and rewrites, selections) is `Diagram.Conventional.Layered` and
`Diagram.Conventional.Select`, which dispatch on the kind of morphism; this file keeps the
bicategory entry points and the region-annotated `diagram_show` table.
-/

public meta section

namespace Diagram.Conventional.Bicat

open Lean Meta Elab
open CategoryTheory Bicategory
open Diagram.Tactic.MathlibCompat
open Diagram.Conventional (Layer LDiagram homEnds Occurrence)

/-! The engine is shared with the monoidal case: `Diagram.Conventional.Layered` dispatches on the
kind of morphism (see "Monoidal categories and bicategories" there), so 2-cells get the same
windowed steps, caches, block exchanges and auxiliary coherence lemmas.  Only the coherence closer
differs (`bicategory` instead of the compiled monoidal prover and `monoidal`).  The names below
are the bicategory entry points used by `Diagram.Tactic.Bicategory` and the widget. -/

/-- `f₁ ◁ … ◁ fₙ ◁ (x ▷ g₁ ▷ … ▷ gₖ)` in a bicategory. -/
def wrap (left : List Expr) (x : Expr) (right : List Expr) : MetaM Expr :=
  Conventional.wrap left x right

/-- The expression of a single layer. -/
def layerExpr (ℓ : Layer) : MetaM Expr := ℓ.toExpr

/-- The structural 2-isomorphism `⊗𝟙.hom : f ⟶ g` chosen by `BicategoricalCoherence`. -/
def coherenceHom (f g : Expr) : MetaM Expr := Conventional.coherenceHom f g

/-- Compose 2-cells from `src` to `tgt`, with `≫` where the boundaries agree and `⊗≫` where they
only agree up to coherence. -/
def glue (src tgt : Expr) (fs : List Expr) : MetaM Expr := Conventional.glue src tgt fs

/-- The denotation of a layered diagram of 2-cells. -/
def denote (D : LDiagram) : MetaM Expr := D.denote

/-- Prove `lhs = rhs` between 2-cells with the same layered diagram, by `bicategory`. -/
def proveCoherent (lhs rhs : Expr) : MetaM Expr := Conventional.proveCoherent lhs rhs

/-- Read a 2-cell as a layered diagram. -/
def reify (e : Expr) : MetaM LDiagram := Conventional.reify e

/-- Replace `e` by the canonical display `denote (reify e)`, with proof. -/
def canonicalize (e : Expr) : MetaM (Expr × Expr) := Conventional.canonicalize e

/-- The objects `a, b` of a 1-cell `f : a ⟶ b`. -/
def morEnds (f : Expr) : MetaM (Expr × Expr) := homEnds f

/-- A human-readable table of the layers, with the regions (objects) on either side of each
atom. -/
def toMessageData (D : LDiagram) : MetaM MessageData := do
  let mut lines : Array MessageData := #[]
  let mut k : Nat := 1
  for ℓ in D.layers do
    let (s, _) ← homEnds ℓ.atom
    let (a, b) ← morEnds s
    lines := lines.push m!"{k}: {ℓ.atom}  — wires {ℓ.pos}..{ℓ.pos + ℓ.src.length} of \
      {ℓ.left.length + ℓ.src.length + ℓ.right.length} ({ℓ.src.length} → {ℓ.tgt.length}), \
      regions {a} | {b}"
    k := k + 1
  if lines.isEmpty then lines := #[m!"(no non-structural layers)"]
  return m!"{D.src} ⟶ {D.tgt}{indentD (MessageData.joinSep lines.toList Format.line)}"

/-! ## Exchange and rewriting (shared engine) -/

/-- Exchange layers `i` and `i+1` (1-based) of the 2-cell `e`, when their atoms are on disjoint
wires (`Bicategory.whisker_exchange`).  Returns `(e', proof of e = e')`. -/
def exchangeLayers (e : Expr) (i : Nat) : MetaM (Expr × Expr) := Conventional.exchangeLayers e i

/-- Exchange normal form (as `Diagram.Conventional.exchangeNormalize`). -/
def exchangeNormalize (e : Expr) : MetaM (Expr × Expr) := Conventional.exchangeNormalize e

/-- Prove `lhs = rhs` up to coherence and interchange of independent layers. -/
def proveCoherentModExchange (lhs rhs : Expr) : MetaM Expr :=
  Conventional.proveCoherentModExchange lhs rhs

/-- Is `i` one of the structural 2-isomorphisms of a bicategory? -/
def isStructuralIso (i : Expr) : Bool := Conventional.isStructuralIso i

/-- The non-structural leaves of a 2-cell expression, in layer order. -/
def ruleAtoms (e : Expr) : MetaM (List Expr) := Conventional.ruleAtoms e

/-- The wires of a 1-cell that may contain metavariables (a metavariable counts as one wire). -/
def patternWires (f : Expr) : MetaM (List Expr) := Conventional.patternWires f

/-- Rewrite layers `i..j` of the 2-cell `e` with `h : l = r`. -/
def rewriteBlock (e : Expr) (i j : Nat) (h : Expr) : MetaM (Expr × Expr) :=
  Conventional.rewriteBlock e i j h

/-- The wires of the boundary below the first `k` layers. -/
def boundaryWires (D : LDiagram) (k : Nat) : MetaM (List Expr) := D.boundaryWires k

/-- Insert the right-hand side of a rule with no layers on its left-hand side, below layer `k`. -/
def insertAt (e : Expr) (k : Nat) (h : Expr) (left : Option Nat := none) :
    MetaM (Expr × Expr) := Conventional.insertAt e k h left

/-- The occurrences of the left-hand side of `h : l = r` in the 2-cell `e` that can be exposed
by interchanges. -/
def findOccurrences (e h : Expr) : MetaM (LDiagram × Array Occurrence) :=
  Conventional.findOccurrences e h

/-- Rewrite with `h` at the unique (or `occ`-th) occurrence of its left-hand side, exposing it by
interchanges. -/
def rewriteAuto (e h : Expr) (occ : Option Nat := none) : MetaM (Expr × Expr) := do
  let (e', p, _) ← Conventional.rewriteAuto e h occ
  return (e', p)

end Diagram.Conventional.Bicat
