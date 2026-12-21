import Diagram.Tactic.Internal
import Diagram.Core.Examples
import Diagram.Core.Rules

open Diagram.Core Diagram.Internal

namespace K1MonoidTest

/-- A monoid in a one-object 2-category: multiplication, unit, and the associator and
unitors as 3-cells. -/
diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m
  cell lunit : (e f) ; m => f
  cell runit : (f e) ; m => f

/-- The computed atomic cone of `m` is K0's hand-written `mult`, labels included: K1's
canonical labels agree with K0's table, and the table is computed, not written. -/
example : Mon.m = Diagram.Core.Examples.mult := by decide
example : Mon.f = Diagram.Core.Examples.fDiag := by decide

/-- The computed table contains K0's six rows for `m`. -/
example : Diagram.Core.Examples.monoidSig.rules.all (Mon.sig.rules.contains ·) = true := by decide
/-- …and `m`'s ports are exactly K0's. -/
example : (Mon.sig.find? Diagram.Core.Examples.gm).map (·.ports.length) = some 6 := by decide

/-- The two equal inputs of `m` stay distinct ports. -/
example : (Diagram.Core.Examples.mIn0, Diagram.Core.Examples.gf) ∈
      ((Mon.sig.find? Diagram.Core.Examples.gm).map (·.ports)).getD [] ∧
    (Diagram.Core.Examples.mIn1, Diagram.Core.Examples.gf) ∈
      ((Mon.sig.find? Diagram.Core.Examples.gm).map (·.ports)).getD [] := by
  decide

section
open Diagram.Core.Examples in
/-- Ports are typed by the computed signature: `m`'s left region `mL` is where `x` sits, so an
incidence `f → m` labelled `mL` is rejected (and `x → m` labelled `mL` is accepted). -/
example : checkLabel Mon.sig gx gm (some mL) = .ok () := by decide
open Diagram.Core.Examples in
example : (ops0 Mon.sig).checkR (.step Examples.f Examples.m (some mL)) Examples.f =
    .error { kind := .label (.portGenerator gx gf) gm (some mL), dim := 0 } := by decide
end

/-- K1's computed label table is typed (`Signature.rulesTyped`). -/
example : Mon.sig.rulesTyped = true := by decide

/-! ## Building cells -/

/-- `m ; m : f f f ⇒ f` by two attachments; the first is ambiguous without `#k`. -/
example : Cell Mon 2 (diagram% Mon (f f f)) Mon.f := by
  diagram internal using Mon
    start diagram% Mon (f f f)
    attach m at target #1
    attach m at target
    finish Mon.f

/-- The other bracketing. -/
example : Cell Mon 2 (diagram% Mon (f f f)) Mon.f := by
  diagram internal using Mon
    start diagram% Mon (f f f)
    attach m at target #2
    attach m at target
    finish Mon.f

/-- The two bracketings are different codes: no relation is applied. -/
example : diagram% Mon ((m f) ; m) ≠ diagram% Mon ((f m) ; m) := by decide

/-- Attaching at the source. -/
example : Cell Mon 2 (diagram% Mon (id x)) Mon.f := by
  diagram internal using Mon
    start Mon.f
    attach e at source
    finish Mon.f

/-- The unit followed by multiplication, then the left unitor as a 3-cell. -/
example : Cell Mon 3 (diagram% Mon ((e f) ; m)) (diagram% Mon (id f)) := by
  diagram internal using Mon
    start diagram% Mon ((e f) ; m)
    attach lunit at target
    finish diagram% Mon (id f)

/-- The associator, attached at the target of the left bracketing. -/
example : Cell Mon 3 (diagram% Mon ((m f) ; m)) (diagram% Mon ((f m) ; m)) := by
  diagram internal using Mon
    start diagram% Mon ((m f) ; m)
    attach assoc at target
    finish diagram% Mon ((f m) ; m)

/-- Whiskering a 2-cell by an arrow. -/
example : Cell Mon 2 (diagram% Mon (f f f)) (diagram% Mon (f f)) := by
  diagram internal using Mon
    start diagram% Mon (f f)
    attach m at target
    attach f at target.target
    finish diagram% Mon (f f)

/-! ## Library constructors with proofs -/

/-- `Cell.comp` is total: validity of a composite is a theorem (`Diag.comp_ok`). -/
def mf : Cell Mon 2 (diagram% Mon (f f f)) (diagram% Mon (f f)) :=
  ⟨diagram% Mon (m f), by decide, by decide⟩

def mm : Cell Mon 2 (diagram% Mon (f f f)) Mon.f :=
  Cell.comp mf ⟨Mon.m, by decide, by decide⟩

example : mm.code = diagram% Mon ((m f) ; m) := by decide

/-! ## Rejections (exact messages) -/

/-- error: diagram [select/ambiguous]: `m` attaches at 2 positions [[0], [1]]; add #k to choose -/
#guard_msgs in
example : Cell Mon 2 (diagram% Mon (f f f)) Mon.f := by
  diagram internal using Mon
    start diagram% Mon (f f f)
    attach m at target
    attach m at target
    finish Mon.f

/-- error: diagram [type/parallel]: boundary target is f f, expected f -/
#guard_msgs in
example : Cell Mon 2 (diagram% Mon (f f f)) Mon.f := by
  diagram internal using Mon
    start diagram% Mon (f f f)
    attach m at target #1
    finish Mon.f

/-- error: diagram [type/dimension]: `assoc` has dimension 3, expected 2 -/
#guard_msgs in
example : Cell Mon 2 (diagram% Mon (f f)) Mon.f := by
  diagram internal using Mon
    start diagram% Mon (f f)
    attach assoc at target
    finish Mon.f

/-- error: diagram [type/parallel]: the source of `m` does not occur in boundary target, which is f -/
#guard_msgs in
example : Cell Mon 2 Mon.f Mon.f := by
  diagram internal using Mon
    start Mon.f
    attach m at target
    finish Mon.f

end K1MonoidTest
