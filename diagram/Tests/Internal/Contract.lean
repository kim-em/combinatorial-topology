import Diagram.Internal.Contract
import Diagram.Tactic.Internal
import Diagram.Typing.Typed

/-! # K4 contraction: the RV examples

`1902.03831` §3 (`section3-contraction.tex`), Examples 1–4, on K1 presentations:

1. two beads on parallel wires contract to one height;
2. opposing counit and unit (`[1] ← [0] → [1]` in `Δ`) has no colimit, with a proved
   certificate;
3. with a wire in between (`[2] ← [1] → [2]`) it contracts, to three heights;
4. two endomorphisms on a wire do not fuse: with frame labels the cocone does not commute
   (RV's untyped text has a colimit that only the type checker blocks).

Proposer outputs are evaluated (`#guard`); the checker is also run by the kernel
(`decide +kernel`) on the literal witness. -/

open Diagram.Core Diagram.Internal Diagram.Internal.Contract Diagram.Theory.Contract
open Diagram.Typing

namespace K4ContractTest

open Lean Elab Term Meta in
/-- `contract% P (t) i len`: the literal contraction rewrite proposed for cospans `i … i+len-1`
of the 2-diagram `t` (elaboration-time evaluation of the proposer). -/
elab "contract% " p:ident " (" t:term ") " i:num len:num : term => do
  let Pe ← elabTerm p (some (mkConst ``CheckedPres))
  let P ← Diagram.Tactic.Internal.evalCheckedPres (← instantiateMVars Pe)
  let te ← elabTerm t (some (toTypeExpr (Diag 2)))
  let d ← Diagram.Tactic.Internal.evalDiag 2 (← instantiateMVars te)
  match contractBase P.sig d i.getNat len.getNat with
  | .ok w => pure (toExpr (show Rew 2 from w))
  | .error e => throwError "contraction failed: {repr e}"

/-- The contraction cell: the identity on `t` followed by the cospan `⟨w, id⟩`. -/
def cell (t : Diag 2) (w : Rew 2) : Diag 3 := Diag.mk t [⟨w, Rew.id 2⟩]

/-! ## Example 1: two beads -/

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

def beads : Diag 2 := diagram% Beads ((α b) ; (a β))

#guard isOk (contractBase Beads.sig beads 0 2)

def beadsW : Rew 2 := contract% Beads (beads) 0 2

theorem beads_check : checkContract Beads.sig beads 0 2 beadsW = true := by decide +kernel

-- The contracted diagram has one height with both beads.
#guard (Rew.check Beads.sig beadsW beads).map (fun d => (Diag.cospans d).length) = .ok 1

-- The contraction cell is a well-formed, locally typed 3-diagram (a homotopy).
#guard isOk (Diag.check Beads.sig (cell beads beadsW))
#guard checkLocal Beads 3 (cell beads beadsW)

/-! ## Example 2: opposing counit and unit -/

diagram_signature UC where
  object x
  arrow f g : x -> x
  cell e : f => id x
  cell u : id x => f

def opposing : Diag 2 := diagram% UC (e ; u)

-- The proposer stops at `Δ` with a no-colimit certificate …
#guard match contractBase UC.sig opposing 0 2 with
  | .error (.noDeltaColimit D a b Sa Sb) => D.checkNoColim a b Sa Sb
  | _ => false

/-- … which is exposed, with its proof, only through `deltaNoColim?`. -/
theorem opposing_noColim : ∃ D, (∃ G, contractGraph UC.sig opposing 0 2 = .ok G ∧ deltaOf G = .ok D) ∧
    ¬ ∃ m c, D.IsColimit m c := by
  have h : (deltaNoColim? UC.sig opposing 0 2).isSome = true := by decide +kernel
  obtain ⟨⟨D, a, b, Sa, Sb⟩, hs⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨G, hG, hD, hno⟩ := deltaNoColim?_sound UC.sig hs
  exact ⟨D, ⟨G, hG, hD⟩, hno⟩

/-! ## Example 3: a wire in between -/

def separated : Diag 2 := diagram% UC ((e g) ; (g u))

def separatedW : Rew 2 := contract% UC (separated) 0 2

theorem separated_check : checkContract UC.sig separated 0 2 separatedW = true := by decide +kernel

-- The singular ordinal colimit has three elements: `[2] ← [1] → [2]`.
#guard (Rew.check UC.sig separatedW separated).map
  (fun d => (Diag.cospans d).length) = .ok 1
#guard match contractCert UC.sig separated 0 2 separatedW with
  | .ok (_, m, _) => m = 3
  | .error _ => false
#guard isOk (Diag.check UC.sig (cell separated separatedW))
#guard checkLocal UC 3 (cell separated separatedW)

/-! ## Example 4: two endomorphisms on a wire

RV's untyped construction fuses them.  With frame labels the cocone does not commute: the middle
wire meets the first `α` at its target port and the second at its source port, so the two
candidate legs of the wire disagree and no contraction is proposed.  homotopy-rs refuses too
(its test `inverses_2d`; error `Orientation`: two positive copies of the top generator in one
subslice), so RV's text is looser than both implementations. -/

diagram_signature Endo where
  object x
  arrow f : x -> x
  cell α : f => f

def twoEndo : Diag 2 := diagram% Endo (α ; α)

#guard checkLocal Endo 2 twoEndo
#guard match contractBase Endo.sig twoEndo 0 2 with
  | .error .labelInconsistency => true
  | _ => false

/-! ## A 3-diagram: the contraction followed by its inverse

`there w ; back w` (slices `beads → C ← C → C ← beads`) contracts to one cospan `⟨w, w⟩`.  This
runs the successor level twice (the subproblems are 2-diagrams with their own `Δ` step). -/

def thereBack : Diag 3 := Diag.mk beads [⟨beadsW, Rew.id 2⟩, ⟨Rew.id 2, beadsW⟩]

#guard isOk (Diag.check Beads.sig thereBack)
#guard match contractBase Beads.sig thereBack 0 2 with
  | .ok w => checkContract Beads.sig thereBack 0 2 w &&
      match (show List (Cone (Rew 2)) from w) with
      | [c] => c.body.target == ⟨beadsW, beadsW⟩
      | _ => false
  | .error _ => false

/-! ## Contraction inside a slice

Contracting the two beads inside the regular slice `R₀` of `thereBack` inserts a unit cone;
inside the singular slice `S₀` (already contracted) there is nothing left to contract. -/

#guard match contractIn Beads.sig 2 thereBack [.regular 0] 0 2 with
  | .ok w => isOk (Rew.check Beads.sig w thereBack)
  | .error _ => false
#guard isOk (contractIn Beads.sig 2 thereBack [.singular 0] 0 2) = false

/-! ## Contraction of 1-diagrams: the apex is a least upper bound -/

-- `a` followed by a weak unit contracts to `a`: the apex is the unique point of maximal dimension.
def aUnit : Diag 1 := Diag.comp (diagram% Beads (a)) (Diag.weakUnit Beads.x)

#guard match contractBase Beads.sig aUnit 0 2 with
  | .ok w => checkContract0 Beads.sig aUnit 0 2 w
  | .error _ => false

-- Two points of maximal dimension: unsupported (not "no colimit").
def word : Diag 1 := diagram% Beads (a b)

#guard match contractBase Beads.sig word 0 2 with
  | .error .nonUniqueMax => true
  | _ => false

/-! ## Errors -/

#guard match contractBase Beads.sig beads 0 3 with
  | .error .outOfBounds => true
  | _ => false
#guard match contractBase Beads.sig beads 0 1 with
  | .error .outOfBounds => true
  | _ => false

end K4ContractTest
