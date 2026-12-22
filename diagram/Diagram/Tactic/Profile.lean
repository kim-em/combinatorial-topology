module

public import Lean

/-!
# Normalization profiles of `normalize <profile>` (`docs/Syntax.md`, PLAN §7.2, §8.2 C3)

A profile names the relation a normal form answers (`docs/Conventions.md` §5) and the theorem
behind it.  Each `diagram` mode accepts its own profiles; a profile of the other mode is
`unsupported/profile`.

| Profile | Mode | Relation | Backed by |
|---|---|---|---|
| `internal` | internal | `Equiv internal`: tower coarsenings of the label level (N3/N4) | `Diagram.Internal.CodeEquiv`, kernel certificates |
| `monoidal` | conventional | `InterpEq`: equal up to structural isomorphisms | Mathlib's monoidal coherence (`monoidal`) |
| `bicategory` | conventional (2-cells) | `InterpEq`: equal up to structural 2-isomorphisms | Mathlib's bicategory coherence (`bicategory`) |
| `planar` | conventional | `InterpEq`: as `monoidal`, plus interchange of independent layers | coherence and `whisker_exchange` steps |
| `braided` | conventional | `InterpEq`: as `planar`, plus permutation braids | coherence, exchanges and Yang–Baxter (Matsumoto) |
| `action` | conventional (action mode) | `InterpEq`: equal up to action coherence | `action_close` |
-/

public meta section

namespace Diagram.Tactic.Profile

open Lean

/-- A normalization profile. -/
declare_syntax_cat diagProfile
/-- The internal n-category profile (N3/N4 over the label level). -/
syntax (name := profInternal) &"internal" : diagProfile
/-- Mathlib monoidal coherence. -/
syntax (name := profMonoidal) &"monoidal" : diagProfile
/-- Mathlib bicategory coherence. -/
syntax (name := profBicategory) &"bicategory" : diagProfile
/-- Monoidal coherence and interchange. -/
syntax (name := profPlanar) &"planar" : diagProfile
/-- Planar, and permutation braids. -/
syntax (name := profBraided) &"braided" : diagProfile
/-- Action coherence. -/
syntax (name := profAction) &"action" : diagProfile
/-- Any other name (rejected with `unsupported/profile`). -/
syntax (name := profOther) ident : diagProfile

/-- The profiles. -/
inductive Profile where
  | internal | monoidal | bicategory | planar | braided | action
  deriving DecidableEq, Repr, Inhabited

/-- The profile's name, as written in scripts. -/
def Profile.name : Profile → String
  | .internal => "internal"
  | .monoidal => "monoidal"
  | .bicategory => "bicategory"
  | .planar => "planar"
  | .braided => "braided"
  | .action => "action"

/-- The profiles of a mode: internal mode has `internal`, conventional mode the others. -/
def conventionalProfiles : List Profile := [.monoidal, .bicategory, .planar, .braided, .action]

/-- The profile named `s`. -/
def ofName? (s : String) : Option Profile :=
  [Profile.internal, .monoidal, .bicategory, .planar, .braided, .action].find? (·.name == s)

/-- The text of a profile name (an identifier, or a keyword such as `monoidal` when Mathlib's
tactic of that name is in scope); a choice node is read through its first alternative. -/
partial def text (stx : Syntax) : String :=
  if stx.isOfKind choiceKind then text stx[0]
  else match stx with
    | .ident _ _ n _ => n.toString
    | .atom _ v => v.trimAscii.toString
    | .node _ _ args => match args[0]? with
      | some a => text a
      | none => ""
    | _ => ""

/-- Parse a profile, or return the text of an unknown name. -/
def parse (stx : TSyntax `diagProfile) : Except String Profile :=
  let t := text stx.raw
  match ofName? t with
  | some p => .ok p
  | none => .error t

/-- The message for an unknown profile name. -/
def unknownMsg (mode : String) (p : String) : String :=
  let ps := if mode == "internal" then "internal"
    else ", ".intercalate (conventionalProfiles.map Profile.name)
  s!"diagram [unsupported/profile]: `{p}` is not a normalization profile; {mode} mode has: {ps}"

end Diagram.Tactic.Profile
