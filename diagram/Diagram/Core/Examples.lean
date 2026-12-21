module

public import Diagram.Core.Check

/-!
# Diagram.Core.Examples — the K0 example codes

Signature `monoidSig`: a 0-generator `x`, a 1-generator `f : x → x` and a
2-generator `m : f ⊗ f → f` (a monoid in a one-object setting).

Frame labels follow homotopy-rs: an incidence into `g` records the boundary of `g`
and the coordinate class of the source point in that boundary diagram.

* into `f` (dim 1; both boundaries are points, coordinate vectors of length 0):
  `fSrc = (∂⁻, depth 0, {[]})`, `fTgt = (∂⁺, depth 0, {[]})`;
* into `m` (dim 2; `∂⁻ m = f f`, `∂⁺ m = f`, both 1-diagrams):
  the two input wires `mIn0 = (∂⁻,0,{[S0]})`, `mIn1 = (∂⁻,0,{[S1]})`,
  the output wire `mOut = (∂⁺,0,{[S0]})`, and the three regions:
  left `mL = (∂⁻,1,{[]})`, right `mR = (∂⁺,1,{[]})` (the iterated boundaries) and
  middle `mM = (∂⁻,0,{[R1]})`.

The two equal inputs of `m` stay distinguishable: `mIn0 ≠ mIn1`.

The composition table lists `(x →f) ≫ (f → m)` for each pair, which is exactly
the geometry of `∂m`: e.g. the target end of the first input wire is the middle
region.  K1 will compute these tables from boundaries; here they are data.
-/

@[expose] public section

namespace Diagram.Core.Examples

open Diagram.Core

def gx : Gen := ⟨0, 0⟩
def gf : Gen := ⟨1, 1⟩
def gm : Gen := ⟨2, 2⟩

def x : Cell0 := { gen := gx }
def f : Cell0 := { gen := gf }
def m : Cell0 := { gen := gm }

def fSrc : FrameLabel := ⟨⟨.source, 0⟩, [[]]⟩
def fTgt : FrameLabel := ⟨⟨.target, 0⟩, [[]]⟩
def mIn0 : FrameLabel := ⟨⟨.source, 0⟩, [[.singular 0]]⟩
def mIn1 : FrameLabel := ⟨⟨.source, 0⟩, [[.singular 1]]⟩
def mOut : FrameLabel := ⟨⟨.target, 0⟩, [[.singular 0]]⟩
def mL : FrameLabel := ⟨⟨.source, 1⟩, [[]]⟩
def mR : FrameLabel := ⟨⟨.target, 1⟩, [[]]⟩
def mM : FrameLabel := ⟨⟨.source, 0⟩, [[.regular 1]]⟩

def monoidSig : Signature where
  gens :=
    [ { gen := gx, ports := [] },
      { gen := gf, ports := [(fSrc, gx), (fTgt, gx)] },
      { gen := gm, ports := [(mIn0, gf), (mIn1, gf), (mOut, gf), (mL, gx), (mR, gx), (mM, gx)] } ]
  rules :=
    [ ⟨some fSrc, gf, some mIn0, gm, some mL⟩,
      ⟨some fTgt, gf, some mIn0, gm, some mM⟩,
      ⟨some fSrc, gf, some mIn1, gm, some mM⟩,
      ⟨some fTgt, gf, some mIn1, gm, some mR⟩,
      ⟨some fSrc, gf, some mOut, gm, some mL⟩,
      ⟨some fTgt, gf, some mOut, gm, some mR⟩ ]

/-! ## Zero dimension -/

/-- **zero**: the point `x`, a 0-diagram. -/
def zero : Diag 0 := Diag.point x

/-! ## Dimension one -/

/-- **identity**: the length-0 zigzag on `x` — one regular height, no singular one.
Distinct from `zero`, which is the closed point. -/
def identity : Diag 1 := Diag.identity zero

/-- **weak unit**: one cospan of identity legs on `x`. -/
def weakUnit : Diag 1 := Diag.weakUnit zero

/-- The cospan `x → f ← x` of the wire `f`. -/
def cf : Cospan (Rew 0) := ⟨.step x f (some fSrc), .step x f (some fTgt)⟩

/-- The 1-diagram of the generator `f`. -/
def fDiag : Diag 1 := Diag.mk zero [cf]

/-- **two-cospan**: `f ⊗ f` (composite of two wires), the source of `m`. -/
def twoCospan : Diag 1 := Diag.mk zero [cf, cf]

/-! ## Dimension two -/

/-- The cospan `x → m ← x` of the singular slice of `m`. -/
def cm : Cospan (Rew 0) := ⟨.step x m (some mL), .step x m (some mR)⟩

/-- Forward leg of `m`: collapse both input wires onto `m`. -/
def mFwd : Rew 1 := Rew.mk
  [⟨0, { source := [cf, cf], target := cm,
         sing := [.step f m (some mIn0), .step f m (some mIn1)],
         reg := [.step x m (some mL), .step x m (some mM), .step x m (some mR)] }⟩]

/-- Backward leg of `m`: collapse the output wire onto `m`. -/
def mBwd : Rew 1 := Rew.mk
  [⟨0, { source := [cf], target := cm,
         sing := [.step f m (some mOut)],
         reg := [.step x m (some mL), .step x m (some mR)] }⟩]

/-- **multiplication**: the 2-diagram of `m : f ⊗ f → f`. -/
def mult : Diag 2 := Diag.mk twoCospan [⟨mFwd, mBwd⟩]

/-- The identity 2-diagram on `f ⊗ f`, and the weak unit on `f`. -/
def identityTwo : Diag 2 := Diag.identity twoCospan
def weakUnitTwo : Diag 2 := Diag.weakUnit fDiag

/-- The body of a unit cone (inserts an identity cospan). -/
def unitBody : ConeBody (Rew 0) :=
  { source := [], target := ⟨Rew0.id, Rew0.id⟩, sing := [], reg := [Rew0.id] }

/-- Unit cone: insert an identity cospan into the length-0 zigzag on `x`. -/
def unitIns : Rew 1 := Rew.mk [⟨0, unitBody⟩]

/-- 3-dimensional identity and weak unit on `m`. -/
def identityThree : Diag 3 := Diag.identity mult
def weakUnitThree : Diag 3 := Diag.weakUnit mult

end Diagram.Core.Examples
