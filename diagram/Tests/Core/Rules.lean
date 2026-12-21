import Diagram.Core.Examples
import Diagram.Core.Rules

/-!
Typed label tables (`Signature.rulesTyped`), kernel-checked: the K0 monoid table is typed;
a hand-written row whose result is a port of the wrong generator is caught.
-/

namespace Diagram.Core.Tests.Rules

open Diagram.Core Diagram.Core.Examples

example : monoidSig.rulesTyped = true := by decide

/-- The row `x → f → m ↦ mIn0`: `mIn0` is where `f` sits, but the composite comes from `x`. -/
def badSig : Signature :=
  { monoidSig with rules := ⟨some fSrc, gf, some mIn0, gm, some mIn0⟩ :: monoidSig.rules.tail }

example : badSig.rulesTyped = false := by decide

/-- Under `badSig` the composite of two checked incidences fails to check. -/
example : (ops0 badSig).comp x (.step x f (some fSrc)) (.step f m (some mIn0)) =
    .ok (.step x m (some mIn0)) := by decide
example : isOk ((ops0 badSig).checkR (.step x m (some mIn0)) x) = false := by decide

end Diagram.Core.Tests.Rules
