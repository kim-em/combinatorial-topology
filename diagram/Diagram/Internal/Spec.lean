module

public import Diagram.Internal.Build

/-!
# Diagram.Internal.Spec — presentations from boundary terms

A `Spec` is what `diagram_signature` parses: declarations whose boundaries are `ITerm`s
over the earlier declarations.  `Spec.elaborate` evaluates each boundary against the
generators declared so far (the lower signature), then checks the declaration with
`compileDecl`, and returns the presentation, its compiled signature and cones.  The kernel
recheck of the result is `Presentation.compile` (see `CheckedPres`).
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

/-- A declaration of a spec. -/
structure SpecDecl where
  name : String
  kind : GenKind := .cell
  /-- `none` for a 0-cell (object). -/
  bdry : Option (ITerm × ITerm) := none
  /-- The declared dimension, if the keyword fixes it (`arrow`: 1). -/
  dim? : Option Nat := none
  /-- `invertible cell …`, or a later `invertible α` line (decision 13). -/
  invertible : Bool := false
  deriving Repr, Inhabited

/-- Why a spec was rejected. -/
inductive SpecError where
  | term (name : String) (which : Boundary) (e : TermError)
  | dims (name : String) (src tgt : Nat)
  | pres (e : PresError)
  deriving Repr

/-- The environment of the generators declared so far. -/
def specEnv (names : List String) (kinds : List GenKind) (diags : List (Option (Σ n, Diag n)))
    (s : String) : Except TermError (Σ n, Diag n) :=
  match (names.zip (kinds.zip diags)).find? (·.1 == s) with
  | some (_, .relation, _) => .error (.relation s)
  | some (_, _, some d) => pure d
  | some (_, _, none) => .error (.relation s)
  | none => .error (.unknown s)

/-- Elaborate a spec, one declaration at a time. -/
def elabSpecAux (acc : List GenDecl) (sig : Signature) (names : List String) (kinds : List GenKind)
    (diags : List (Option (Σ n, Diag n))) : Nat → List SpecDecl →
    Except SpecError (Presentation × Compiled)
  | _, [] => pure (⟨acc⟩, { sig, diags })
  | i, d :: ds => do
    if names.contains d.name then .error (.pres { id := i, name := d.name, kind := .duplicateName })
    let env := specEnv names kinds diags
    let bdry ← match d.bdry with
      | none => pure none
      | some (s, t) => do
        let a ← (s.eval sig env).mapError (.term d.name .source)
        let b ← (t.eval sig env).mapError (.term d.name .target)
        -- a lower-dimensional boundary is lifted by identities
        let a := liftTo (max a.1 b.1) a
        let b := liftTo (max a.1 b.1) b
        match asDim a.1 b with
        | some b' => pure (some (⟨a.1, a.2, b'⟩ : BdryPair))
        | none => .error (.dims d.name a.1 b.1)
    let decl : GenDecl := { name := d.name, kind := d.kind, bdry, invertible := d.invertible }
    if let some k := d.dim? then
      if decl.dim ≠ k then .error (.dims d.name k decl.dim)
    match compileDecl sig i decl with
    | .ok (sig', dg) =>
      elabSpecAux (acc ++ [decl]) sig' (names ++ [d.name]) (kinds ++ [d.kind]) (diags ++ [dg]) (i + 1) ds
    | .error k => .error (.pres { id := i, name := d.name, kind := k })

/-- Elaborate a spec to a presentation with its compiled data. -/
def elabSpec (ds : List SpecDecl) : Except SpecError (Presentation × Compiled) :=
  elabSpecAux [] { gens := [] } [] [] [] 0 ds

end Diagram.Internal
