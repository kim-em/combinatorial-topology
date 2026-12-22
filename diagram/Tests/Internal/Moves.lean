import Diagram.Tactic.Internal
import Diagram.Widget
import Diagram.Tactic.Block

/-! # Internal-mode steps `contract` and `expand` (K4, K5)

* **Interchange of two beads** as a 3-cell: contract the two heights, then split them in the
  other order (`beads ⇛ beads'`), or in the same order (`beads ⇛ beads`).
* **At the source**: the same moves on the source build the interchange backwards
  (`beads' ⇛ beads`); moves at both ends combine; an iterated boundary is refused.
* **Bias**: two scalars `φ ; ψ` have no unbiased contraction (proved); `bias higher` / `lower`
  orders them, `same` merges them (unsupported: two labels of maximal dimension).  The biased
  checker accepts exactly the contraction of its own bias.  Contracting and splitting the other
  way round swaps the scalars.
* **Smoothing** (`contract … smooth`), on examples cross-checked against homotopy-rs
  (`DiagramN::contract`): two weak units contract and smooth to the identity (coarse), and a weak
  point next to a bead is smoothed away (cone-wise).  Without `smooth` the contraction keeps them.
  Through a path (`smoothIn`): weak units in a singular slice smooth to the identity, and through a
  regular height the smoothing is a bubble.
* **Orientations**: `α ; α⁻¹` counts to orientation `zero` (homotopy-rs); the cancelling
  contraction is always smoothed, so it contracts to `id f` (homotopy-rs) at both ends, with or
  without `smooth`; the move cell is `LocalTypedP`.  `α ; α⁻¹ ; α` counts to `+`: it contracts to
  `α` (apex `α⁺`, reached from `α⁻` by a cancellation step), typed by the mixed references.
* **Refusals** with their codes: no colimit (proved, and label inconsistency), out of
  bounds, a well-formed but untyped expansion (the typing gate), no expansion, `#k` out of
  range, at the target and at the source.
* **Grammar**: the steps parse in `diagram internal` blocks only: they are not steps of the
  conventional block (`diagram conventional using T`) and not tactics.
* **Editor**: `movesAt` and the widget's `candidatesAt` offer exactly the gated steps, at the
  target and at the source, and a refused contraction of two cospans with each bias that passes;
  `smooth` only where it changes the result; contractions whose range has the picked
  coordinate as a regular end, and through a regular height of the path.
-/

open Lean Elab Command
open Diagram.Core Diagram.Internal Diagram.Internal.Moves Diagram.Widget

namespace MovesTest

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

def beads : Diag 2 := diagram% Beads ((α b) ; (a β))
def beads' : Diag 2 := diagram% Beads ((a β) ; (α b))

/-! ## Interchange -/

/-- `α` past `β`: contract, then split with `α` moved later. -/
def interchange : Cell Beads 3 beads beads' := by
  diagram internal using Beads
    start beads
    contract at target s0 2
    expand at target s0 s0 forward
    finish beads'

/-- Contract and split back. -/
def roundTrip : Cell Beads 3 beads beads := by
  diagram internal using Beads
    start beads
    contract at target s0 2
    expand at target s0 s1 forward
    finish beads

-- Two cospans each: the contraction and the expansion.
#guard (Diag.cospans interchange.code).length = 2
#guard (Diag.cospans roundTrip.code).length = 2
-- the whole cells are homotopies (`checkLocalF = checkLocal`, `checkLocalF_eq`)
#guard Diagram.Typing.checkLocalF Beads 3 interchange.code
#guard Diagram.Typing.checkLocalF Beads 3 roundTrip.code

/-- The same with an explicit `#1`. -/
example : Cell Beads 3 beads beads' := by
  diagram internal using Beads
    start beads
    contract at target s0 2
    expand at target s0 s0 forward #1
    finish beads'

/-! ## At the source -/

/-- The interchange built from its target end: contract the source, then split it with `α`
moved later.  The source of the cell is the split, `beads'`. -/
def interchangeSrc : Cell Beads 3 beads' beads := by
  diagram internal using Beads
    start beads
    contract at source s0 2
    expand at source s0 s0 forward
    finish beads

/-- Moves at both ends: the cell runs `beads' ⇛ (contracted) ⇛ beads ⇛ (contracted) ⇛ beads'`. -/
def bothEnds : Cell Beads 3 beads' beads' := by
  diagram internal using Beads
    start beads
    contract at source s0 2
    expand at source s0 s0 forward
    contract at target s0 2
    expand at target s0 s0 forward
    finish beads'

#guard (Diag.cospans interchangeSrc.code).length = 2
#guard (Diag.cospans bothEnds.code).length = 4
#guard Diagram.Typing.checkLocalF Beads 3 interchangeSrc.code
#guard Diagram.Typing.checkLocalF Beads 3 bothEnds.code
-- the source moves prepend the mirror images of the target moves: the cospans of
-- `interchangeSrc` are those of `interchange`, swapped and in reverse order
#guard (Diag.cospans interchangeSrc.code) =
  ((Diag.cospans interchange.code).map fun x => (⟨x.bwd, x.fwd⟩ : Cospan (Rew 2))).reverse
-- the target of `bothEnds` is untouched by the source moves
#guard (Diag.cospans bothEnds.code).drop 2 = Diag.cospans interchange.code

/-! ## Refusals -/

def code {α : Type} : MM α → String
  | .ok _ => "ok"
  | .error e => e.code

diagram_signature UC where
  object x
  arrow f g : x -> x
  cell e : f => id x
  cell u : id x => f

-- opposing counit and unit: proved no colimit
#guard code (contractStep UC (Diag.identity (diagram% UC (e ; u))) [] 0 2) = "move/no-colimit"
-- with a wire in between it contracts
#guard code (contractStep UC (Diag.identity (diagram% UC ((e g) ; (g u)))) [] 0 2) = "ok"

diagram_signature Endo where
  object x
  arrow f : x -> x
  cell α : f => f
  cell m : f f => f

-- two endomorphisms do not fuse (label inconsistency)
#guard code (contractStep Endo (Diag.identity (diagram% Endo (α ; α))) [] 0 2) = "move/no-colimit"
-- out of bounds, and a single cospan
#guard code (contractStep Beads (Diag.identity beads) [] 1 2) = "select/out-of-range"
#guard code (contractStep Beads (Diag.identity beads) [] 0 1) = "select/out-of-range"
#guard code (contractStep Beads (Diag.identity beads) [.regular 9] 0 2) = "select/out-of-range"
-- two distinct labels of maximal dimension (`a b`): unsupported, not "no colimit"
-- (`Diagram.Theory.Contract.two_max_upper`: every upper bound lies strictly above)
#guard code (contractStep Beads (Diag.identity (diagram% Beads (a b))) [] 0 2) = "unsupported/colimit"
-- `f f` does not merge into one `f`: the ports disagree
#guard code (contractStep Endo (Diag.identity (diagram% Endo (f f))) [] 0 2) = "move/no-colimit"

/-- `bubble`: one cospan whose legs are the same unit cone, `u` followed by its mirror image.
Removing the matching pair is a well-formed expansion (it passes `checkExpand`), but neither the
bubble nor its removal is locally typed (there is no inverse of `u`): the typing gate refuses. -/
diagram_signature U1 where
  object x
  arrow f : x -> x
  cell u : id x => f

def bubble : Diag 2 :=
  match Diag.cospans (diagram% U1 (u)) with
  | [c] => Diag.mk (Diag.src (diagram% U1 (u))) [⟨c.fwd, c.fwd⟩]
  | _ => default

#guard (Diagram.Internal.Expand.expandCandidates U1.sig bubble [] (.regular 0, .regular 0) true).length = 1
#guard code (expandStep U1 (Diag.identity bubble) [] (.regular 0, .regular 0) true none) = "type/untyped"
-- expansion: one component, a missing component, a mixed location, a 1-diagram target
#guard code (expandStep Beads (Diag.identity (diagram% Beads (α b))) [] (.singular 0, .singular 0) true none) =
  "move/no-expansion"
#guard code (expandStep Beads (Diag.identity (diagram% Beads (α b))) [] (.singular 0, .regular 0) true none) =
  "move/no-expansion"
#guard code (expandStep Endo (Diag.identity (diagram% Endo (f f))) [] (.singular 0, .singular 0) true none) =
  "move/no-expansion"

-- the same refusals at the source
#guard code (contractStep UC (Diag.identity (diagram% UC (e ; u))) [] 0 2 .source) = "move/no-colimit"
#guard code (contractStep UC (Diag.identity (diagram% UC ((e g) ; (g u)))) [] 0 2 .source) = "ok"
#guard code (contractStep Endo (Diag.identity (diagram% Endo (α ; α))) [] 0 2 .source) = "move/no-colimit"
#guard code (contractStep Beads (Diag.identity beads) [] 1 2 .source) = "select/out-of-range"
#guard code (contractStep Beads (Diag.identity beads) [.regular 9] 0 2 .source) = "select/out-of-range"
#guard code (expandStep U1 (Diag.identity bubble) [] (.regular 0, .regular 0) true none .source) =
  "type/untyped"
#guard code (expandStep Beads (Diag.identity (diagram% Beads (α b))) [] (.singular 0, .singular 0) true none
  .source) = "move/no-expansion"
-- a move at one end reads that end only: after a contraction of the target the source is
-- still `beads`, which has nothing to split
#guard code (contractStep Beads (Diag.identity beads) [] 0 2 .target >>= fun c =>
  expandStep Beads c [] (.singular 0, .singular 0) true none .source) = "move/no-expansion"

/-- The contracted cell. -/
def contracted : Diag 3 := match contractStep Beads (Diag.identity beads) [] 0 2 with
  | .ok d => d
  | .error _ => default

-- `#1` and `#2` are exercised by the blocks above and below
#guard code (expandStep Beads contracted [] (.singular 0, .singular 0) true (some 0)) = "select/out-of-range"

/-- error: diagram [unsupported/boundary]: contraction and expansion act `at source` or `at target` of the cell -/
#guard_msgs in
example : Cell Beads 3 beads beads := by
  diagram internal using Beads
    start beads
    contract at source.source s0 2
    finish beads

/-- error: diagram [decode/version]: `middle` is not a boundary selector (source/target) -/
#guard_msgs in
example : Cell Beads 3 beads beads := by
  diagram internal using Beads
    start beads
    expand at middle s0 s0 forward
    finish beads

/-- error: diagram [move/no-colimit]: the singular heights have no colimit (proved: two separating cocones) -/
#guard_msgs in
example : Cell UC 3 (diagram% UC (e ; u)) (diagram% UC (e ; u)) := by
  diagram internal using UC
    start diagram% UC (e ; u)
    contract at source s0 2
    finish diagram% UC (e ; u)

/-- error: diagram [select/out-of-range]: #2, but the expansion has only 1 checked candidates -/
#guard_msgs in
example : Cell Beads 3 beads beads := by
  diagram internal using Beads
    start beads
    contract at target s0 2
    expand at target s0 s0 forward #2
    finish beads

/-- error: diagram [move/no-colimit]: the singular heights have no colimit (proved: two separating cocones) -/
#guard_msgs in
example : Cell UC 3 (diagram% UC (e ; u)) (diagram% UC (e ; u)) := by
  diagram internal using UC
    start diagram% UC (e ; u)
    contract at target s0 2
    finish diagram% UC (e ; u)

/-- error: diagram [select/no-match]: `contract` starts at the singular height of its first cospan (`sN`) -/
#guard_msgs in
example : Cell Beads 3 beads beads := by
  diagram internal using Beads
    start beads
    contract at target r0 2
    finish beads

/-! ## Bias -/

diagram_signature Sc where
  object x
  cell φ ψ : id x => id x

def scalars : Diag 2 := diagram% Sc (φ ; ψ)

#guard code (contractStep Sc (Diag.identity scalars) [] 0 2) = "move/no-colimit"
#guard code (contractStep Sc (Diag.identity scalars) [] 0 2 .target (some .higher)) = "ok"
#guard code (contractStep Sc (Diag.identity scalars) [] 0 2 .target (some .lower)) = "ok"
#guard code (contractStep Sc (Diag.identity scalars) [] 0 2 .source (some .lower)) = "ok"
#guard code (contractStep Sc (Diag.identity scalars) [] 0 2 .target (some .same)) = "unsupported/colimit"
-- a bias is for two cospans only
#guard code (contractStep Sc (Diag.identity (diagram% Sc (φ ; ψ ; φ))) [] 0 3 .target (some .higher)) =
  "unsupported/bias"
-- where the order is determined, the bias changes nothing
#guard (contractStep Beads (Diag.identity beads) [] 0 2 .target (some .higher)).toOption ==
  (contractStep Beads (Diag.identity beads) [] 0 2).toOption

/-- The two biased contractions of the scalars. -/
def wOf (b : Diagram.Theory.Contract.Bias) : Rew 2 :=
  match Diagram.Internal.Contract.contractInB Sc.sig (some b) 1 scalars [] 0 2 with
  | .ok w => w
  | .error _ => default

#guard wOf .higher != wOf .lower
-- the biased checker accepts the contraction of its own bias only; the unbiased one neither
#guard Diagram.Internal.Contract.checkContract Sc.sig scalars 0 2 (wOf .higher) (some .higher)
#guard Diagram.Internal.Contract.checkContract Sc.sig scalars 0 2 (wOf .lower) (some .lower)
#guard !Diagram.Internal.Contract.checkContract Sc.sig scalars 0 2 (wOf .higher) (some .lower)
#guard !Diagram.Internal.Contract.checkContract Sc.sig scalars 0 2 (wOf .higher)
#guard !Diagram.Internal.Contract.checkContract Sc.sig scalars 0 2 (wOf .lower)

/-- `φ` past `ψ`: contract with `φ` above, then split `ψ` off first. -/
def swap : Cell Sc 3 (diagram% Sc (φ ; ψ)) (diagram% Sc (ψ ; φ)) := by
  diagram internal using Sc
    start diagram% Sc (φ ; ψ)
    contract at target s0 2 bias higher
    expand at target s0 s0 backward
    finish diagram% Sc (ψ ; φ)

#guard Diagram.Typing.checkLocalF Sc 3 swap.code

/-- error: diagram [unsupported/bias]: a bias is supported for a contraction of two cospans only -/
#guard_msgs in
example : Cell Sc 3 (diagram% Sc (φ ; ψ ; φ)) (diagram% Sc (φ ; ψ ; φ)) := by
  diagram internal using Sc
    start diagram% Sc (φ ; ψ ; φ)
    contract at target s0 3 bias lower
    finish diagram% Sc (φ ; ψ ; φ)

/-! ## Smoothing

Both examples are homotopy-rs tests (`homotopy-core`, `DiagramN::contract` with its smoothing),
built there with the same codes: `coarse_two_weak_units` gives a target of size 0, and
`conewise_weak_point_next_to_bead` gives `a ⊗ β`. -/

diagram_signature Sm where
  object x
  arrow a b : x -> x
  cell β : b => b

/-- Two weak units on the wire `a`. -/
def units : Diag 2 := Diag.mk (diagram% Sm (a)) [⟨Rew.id 1, Rew.id 1⟩, ⟨Rew.id 1, Rew.id 1⟩]

/-- Coarse: the contracted cospan `⟨id, id⟩` is redundant and is removed. -/
def unitsSmooth : Cell Sm 3 units (Diag.identity (diagram% Sm (a))) := by
  diagram internal using Sm
    start units
    contract at target s0 2 smooth
    finish Diag.identity (diagram% Sm (a))

/-- Without `smooth`, the target is the weak unit. -/
def unitsPlain : Cell Sm 3 units (Diag.weakUnit (diagram% Sm (a))) := by
  diagram internal using Sm
    start units
    contract at target s0 2
    finish Diag.weakUnit (diagram% Sm (a))

/-- A weak point inserted between `a` and `b`, then the bead `β` on `b`. -/
def ins : Rew 1 := show List (Cone (Rew 0)) from
  [⟨1, { source := [], target := ⟨Rew.id 0, Rew.id 0⟩, reg := [Rew.id 0], sing := [] }⟩]

def aβ : Diag 2 := diagram% Sm (a β)

def pointBead : Diag 2 := Diag.mk (diagram% Sm (a b)) ([⟨ins, ins⟩] ++ (Diag.cospans aβ).take 1)

#guard isOk (Diag.check Sm.sig pointBead)

/-- Cone-wise: the two insertion cones of the weak point are equal and redundant; they are removed
and the target is `a ⊗ β`. -/
def pointBeadSmooth : Cell Sm 3 pointBead aβ := by
  diagram internal using Sm
    start pointBead
    contract at target s0 2 smooth
    finish aβ

-- without `smooth` the weak point stays: one cospan whose apex has three points
#guard match contractStep Sm (Diag.identity pointBead) [] 0 2 with
  | .ok d => match d.tgt Sm.sig with
    | .ok t => (Diag.cospans t).length == 1 && t != aβ
    | .error _ => false
  | .error _ => false
-- at the source, the mirror image
#guard match contractStep Sm (Diag.identity pointBead) [] 0 2 .source none true with
  | .ok d => Diag.src d == aβ && (Diag.cospans d).length == 1
  | .error _ => false
-- nothing to smooth: the same cell as without `smooth`
#guard (contractStep Beads (Diag.identity beads) [] 0 2 .target none true).toOption ==
  (contractStep Beads (Diag.identity beads) [] 0 2).toOption
-- the cells are homotopies
#guard Diagram.Typing.checkLocalF Sm 3 unitsSmooth.code
#guard Diagram.Typing.checkLocalF Sm 3 pointBeadSmooth.code

/-! ### Smoothing through a path

homotopy-rs `contract_in_path`: the contracted cospan at the end of the path is smoothed
coarsely, and the smoothing is propagated out by `expand_propagate` (normalising at a singular
height, not at a regular one).  Cross-checked against homotopy-core (`DiagramN::contract` with the
same interior path, scratch build): the smoothed boundaries below have the same slices, labels and
orientations at every level, and homotopy-core typechecks each move cell.

* `unitsIn = id a → units ← id a`, contracted in `s0`: the propagation normalises the redundant
  cospan away, and the target is `id (id a)`.
* `id units`, contracted in `r0`: the smoothing is a bubble `units → w ← id a → w ← units`
  (`w` the weak unit); it is not redundant, so the target has two cospans.
* `id loop` (`α ; α⁻¹`), contracted in `r0`: the same bubble through the cancellation, below. -/

/-- Two weak units inserted into `a`. -/
def ins2 : Rew 2 := show List (Cone (Rew 1)) from
  [⟨0, { source := [], target := ⟨Rew.id 1, Rew.id 1⟩, reg := [Rew.id 1], sing := [] }⟩,
   ⟨0, { source := [], target := ⟨Rew.id 1, Rew.id 1⟩, reg := [Rew.id 1], sing := [] }⟩]

def idA : Diag 2 := Diag.identity (diagram% Sm (a))

/-- `id a → units ← id a`. -/
def unitsIn : Diag 3 := Diag.mk idA [⟨ins2, ins2⟩]

#guard isOk (Diag.check Sm.sig unitsIn)
#guard (Diag.slices Sm.sig unitsIn).toOption.map (·.getD 1 default) == some units

/-- The units contract inside `s0`, and the smoothing propagates out to the identity. -/
def unitsInSmooth : Cell Sm 4 unitsIn (Diag.identity idA) := by
  diagram internal using Sm
    start unitsIn
    contract at target s0 2 smooth in s0
    finish Diag.identity idA

#guard Diagram.Typing.checkLocalF Sm 4 unitsInSmooth.code
-- without `smooth` the contracted weak unit stays: one cospan
#guard match contractStep Sm (Diag.identity unitsIn) [.singular 0] 0 2 with
  | .ok d => ((d.tgt Sm.sig).toOption.map (Diag.cospans · |>.length)) == some 1
  | .error _ => false
-- at the source, the mirror image
#guard match contractStep Sm (Diag.identity unitsIn) [.singular 0] 0 2 .source none true with
  | .ok d => Diag.src d == Diag.identity idA && (Diag.cospans d).length == 1
  | .error _ => false
-- through a regular height: the smoothing is a bubble, two cospans
#guard match contractStep Sm (Diag.identity (Diag.identity units)) [.regular 0] 0 2 .target none true with
  | .ok d => ((d.tgt Sm.sig).toOption.map (Diag.cospans · |>.length)) == some 2
  | .error _ => false
-- the smoothing proposer: coarse at the end of the path, `none` out of bounds
#guard (smoothIn Sm.sig none 2 unitsIn [.singular 0] 0 2).isSome
#guard (smoothIn Sm.sig none 2 unitsIn [.singular 3] 0 2).isNone
-- nothing to smooth through a path: the same cell as without `smooth`
#guard (contractStep Beads (Diag.identity (Diag.identity beads)) [.regular 0] 0 2 .target none true).toOption ==
  (contractStep Beads (Diag.identity (Diag.identity beads)) [.regular 0] 0 2).toOption
#guard (contractStep Beads (Diag.identity (Diag.identity beads)) [.regular 0] 0 2).toOption.isSome
-- the editor offers the smoothed contraction through the path
#guard ((movesAt Sm (Diag.identity unitsIn) [1, 0, 1]).map (·.1)).filter (·.startsWith "contract") ==
  ["contract at target s0 2 in s0", "contract at target s0 2 smooth in s0"]

/-! ## Orientations

`α ; α⁻¹` for an invertible `α` (the second cospan is the first one reversed, with `α`
negatively oriented; `Diag.check` accepts it only because `α` is invertible): the
two points of maximal dimension are `α⁺` and `α⁻`.  homotopy-rs counts them to orientation `zero`,
and so does the core: the apex is `α⁰`, reached from `α⁺` and `α⁻` by cancellation steps.  The
contraction cancels (`Contract.cancels`), so it is smoothed even without `smooth`, as homotopy-rs
smooths every contraction: the coarse smoothing removes the zero cone `f → α⁰ ← f` (which the
homotopy-rs typechecker rejects), and the move is `α ; α⁻¹ ⇛ id f`, the inverse bubble, as
homotopy-core's `contract` gives (K2, `wt/briefs/K2-zero-B.md`). -/

diagram_signature Wk where
  object A B
  arrow f g : A -> B
  invertible cell α : f => g

/-- Negate the orientation of the 2-dimensional points a 1-rewrite reaches. -/
def negR (r : Rew 1) : Rew 1 :=
  let n0 : Rew0 → Rew0
    | .step a b l => .step a (if b.gen.dim > 1 then { b with ori := .neg } else b) l
    | .id => .id
  show List (Cone (Rew 0)) from (show List (Cone (Rew 0)) from r).map fun c =>
    { c with body := { c.body with target := ⟨n0 c.body.target.fwd, n0 c.body.target.bwd⟩,
                                   reg := c.body.reg.map n0, sing := c.body.sing.map n0 } }

def loop : Diag 2 := match Diag.cospans (diagram% Wk (α)) with
  | [c] => Diag.mk (Diag.src (diagram% Wk (α))) [c, ⟨negR c.bwd, negR c.fwd⟩]
  | _ => default

#guard isOk (Diag.check Wk.sig loop)
#guard match Diagram.Internal.Contract.contractBase Wk.sig loop 0 2 with
  | .ok _ => true
  | .error _ => false
-- the contraction cancels: its apex reaches `α⁰`
#guard match Diagram.Internal.Contract.contractIn Wk.sig 1 loop [] 0 2 with
  | .ok w => Diagram.Internal.Contract.cancels 2 w
  | .error _ => false
-- the move cell is a homotopy (`LocalTypedP`), and its target is `id f` (no cospans): the zero
-- cone is smoothed away
#guard match contractStep Wk (Diag.identity loop) [] 0 2 with
  | .ok m => Diagram.Typing.checkLocalPF Wk 3 m && (Diag.cospans m).length == 1 &&
      (m.tgt Wk.sig).toOption == some (Diag.identity Wk.f)
  | .error _ => false
-- with `smooth`, the same cell
#guard (contractStep Wk (Diag.identity loop) [] 0 2 .target none true).toOption ==
  (contractStep Wk (Diag.identity loop) [] 0 2).toOption
-- at the source, the mirror image: the new source is `id f`
#guard match contractStep Wk (Diag.identity loop) [] 0 2 .source with
  | .ok m => Diagram.Typing.checkLocalPF Wk 3 m && Diag.src m == Diag.identity Wk.f
  | .error _ => false
-- through a path the cancelling contraction is smoothed by `smoothIn`: the smoothed boundary is
-- the bubble `loop → Z ← id f → Z ← loop` through the zero cone `Z = f → α⁰ ← f` (homotopy-core
-- gives the same, and typechecks it).  The move itself is refused (`type/untyped`), a known
-- limit of the finite zero-point reference list (`zeroRefs`, low-dimensional neighbourhoods only;
-- `docs/Syntax.md`): the 4-cell move cell is not `LocalTypedP`, also with the zeroRefs of #297.
-- The check takes about 5 minutes, so it is not run here.
#guard match Diagram.Internal.Contract.contractIn Wk.sig 2 (Diag.identity loop) [.regular 0] 0 2 with
  | .ok w => Diagram.Internal.Contract.cancels 3 w &&
      match smoothRew Wk.sig none 0 2 3 (Diag.identity loop) w [.regular 0] with
      | .ok (_, t'') => (Diag.cospans t'').length == 2
      | .error _ => false
  | .error _ => false
-- the editor offers it once (plain and smoothed are the same cell)
#guard ((movesAt Wk (Diag.identity loop) [0, 1]).map (·.1)).filter (·.startsWith "contract") ==
  ["contract at target s0 2"]

/-- The cancellation in the tactic: `α ; α⁻¹ ⇛ id f`. -/
def cancel : Cell Wk 3 loop (Diag.identity Wk.f) := by
  diagram internal using Wk
    start loop
    contract at target s0 2
    finish Diag.identity Wk.f

#guard Diagram.Typing.checkLocalPF Wk 3 cancel.code

/-! Mixed counts.  `α ; α⁻¹ ; α` counts to `+` (homotopy-rs `colimit_base`): the apex is `α⁺`, and
the `α⁻` point reaches it by the cancellation step `α⁻ → α⁺`.  The contraction does not cancel,
so it is not smoothed: the move is `α ; α⁻¹ ; α ⇛ α`, typed against the mixed references
(`Diagram.Typing.mixRefs`; homotopy-core accepts the same cell and its inverse). -/

/-- The inverse cospan of `α`. -/
def icosp : Cospan (Rew 1) := match Diag.cospans (diagram% Wk (α)) with
  | [c] => ⟨negR c.bwd, negR c.fwd⟩
  | _ => default

def acosp : Cospan (Rew 1) := match Diag.cospans (diagram% Wk (α)) with
  | [c] => c
  | _ => default

/-- `α ; α⁻¹ ; α`, `α⁻¹ ; α ; α⁻¹` and `α ; α⁻¹ ; α ; α⁻¹ ; α`. -/
def loop3 : Diag 2 := Diag.mk (Diag.src (diagram% Wk (α))) [acosp, icosp, acosp]
def loop3n : Diag 2 := Diag.mk Wk.g [icosp, acosp, icosp]
def loop5 : Diag 2 := Diag.mk (Diag.src (diagram% Wk (α))) [acosp, icosp, acosp, icosp, acosp]

#guard isOk (Diag.check Wk.sig loop3) && isOk (Diag.check Wk.sig loop3n) &&
  isOk (Diag.check Wk.sig loop5)
-- the move cell passes the typing gate (`checkLocalPF`, inside `contractStep`), has target `α`
-- (resp. `α⁻¹`), and is the reference
#guard match contractStep Wk (Diag.identity loop3) [] 0 3 with
  | .ok m => (m.tgt Wk.sig).toOption == some (diagram% Wk (α)) &&
      (Diagram.Typing.tripleContract Wk.sig (diagram% Wk (α))).toOption == some m
  | .error _ => false
#guard match contractStep Wk (Diag.identity loop3n) [] 0 3 with
  | .ok m => (m.tgt Wk.sig).toOption == some (Diag.mk Wk.g [icosp])
  | .error _ => false
-- at the source: the expansion `α ⇛ α ; α⁻¹ ; α`
#guard match contractStep Wk (Diag.identity loop3) [] 0 3 .source with
  | .ok m => Diag.src m == diagram% Wk (α)
  | .error _ => false
-- the longer word counts to `+` too, and homotopy-core typechecks its contraction, but it is not
-- a reference here (a known limit, `docs/Syntax.md`)
#guard code (contractStep Wk (Diag.identity loop5) [] 0 5) = "type/untyped"
-- its last two cospans cancel instead (`α⁻¹ ; α` counts to `zero`, smoothed to `id g`): the
-- target is `α` too, by a different cell
#guard match contractStep Wk (Diag.identity loop3) [] 1 2 with
  | .ok m => (m.tgt Wk.sig).toOption == some (diagram% Wk (α)) &&
      (Diagram.Typing.tripleContract Wk.sig (diagram% Wk (α))).toOption != some m
  | .error _ => false

/-- The mixed contraction in the tactic (gated like every move): `α ; α⁻¹ ; α ⇛ α`. -/
def mixed : Cell Wk 3 loop3 (diagram% Wk (α)) := by
  diagram internal using Wk
    start loop3
    contract at target s0 3
    finish diagram% Wk (α)

/-! ## Grammar: internal mode only -/

/-- Does `s` parse in category `cat`? -/
def parses (cat : Name) (s : String) : CommandElabM Bool := do
  return (Parser.runParserCategory (← getEnv) cat s).isOk

run_cmd do
  -- the new steps are steps of the internal block, with every optional part
  for s in ["contract at target s0 2", "contract at target s1 3 in s0 r2",
            "expand at target s0 s1 forward", "expand at target r1 r0 backward in s0 #2",
            "contract at source s0 2", "expand at source s0 s1 backward #1",
            "contract at target s0 2 bias higher", "contract at source s1 2 bias same in s0 r2",
            "contract at target s0 2 smooth", "contract at source s0 2 bias lower smooth",
            "attach α at target #1", "attach α⁻¹ at target", "attach bubble α at source #2",
            "start beads", "finish beads"] do
    unless ← parses `diagramInternalStep s do throwError "not an internal step: {s}"
  unless ← parses `tactic "diagram internal using Beads\n  start beads\n  contract at target s0 2\n  expand at target s0 s0 forward #1\n  finish beads'" do
    throwError "the internal block does not parse"
  -- conventional mode (`diagram conventional using T`, `Diagram.Tactic.Block`) does not take them:
  -- they are not conventional steps, and a conventional block containing one does not parse
  -- (while the same block with a conventional step does)
  for s in ["contract at target s0 2", "expand at target s0 s1 forward", "lhs contract at target s0 2"] do
    if ← parses `diagramConvStep s then throwError "a conventional step: {s}"
  unless ← parses `tactic "diagram conventional using Beads\n  select 1\n  close" do
    throwError "the conventional block does not parse"
  -- nor are they tactics, or steps of the conventional editor marker `diagram?`
  for s in ["contract at target s0 2", "expand at target s0 s1 forward",
            "diagram conventional using Beads\n  contract at target s0 2\n  close",
            "diagram?\n  contract at target s0 2"] do
    if ← parses `tactic s then throwError "accepted outside internal mode: {s}"
  -- a malformed step
  for s in ["contract at target s0", "expand at target s0 s1", "expand at target s0 s1 sideways"] do
    if ← parses `diagramInternalStep s then throwError "accepted: {s}"

/-! ## Editor -/

#guard (movesAt Beads (Diag.identity beads) [1, 1]).map (·.1) = ["contract at target s0 2"]
#guard (movesAt Beads contracted [1, 1]).map (·.1) =
  ["expand at target s0 s0 forward", "expand at target s0 s0 backward"]
#guard (movesAt Beads contracted [1, 3]).map (·.1) =
  ["expand at target s0 s1 forward", "expand at target s0 s1 backward"]
-- every offered line is the step's own result
#guard (movesAt Beads contracted [1, 1]).all fun (_, d) =>
  [expandStep Beads contracted [] (.singular 0, .singular 0) true none,
   expandStep Beads contracted [] (.singular 0, .singular 0) false none].any fun
    | .ok d' => decide (d' = d)
    | .error _ => false

-- at the source
#guard (movesAt Beads (Diag.identity beads) [1, 1] .source).map (·.1) = ["contract at source s0 2"]
#guard (movesAt Beads contracted [1, 1] .source).map (·.1) = ["contract at source s0 2"]
/-- The identity on the contracted beads: its source can be split again. -/
def contractedId : Diag 3 := match contracted.tgt Beads.sig with
  | .ok t => Diag.identity t
  | .error _ => default
#guard (movesAt Beads contractedId [1, 1] .source).map (·.1) =
  ["expand at source s0 s0 forward", "expand at source s0 s0 backward"]
#guard (movesAt Beads contractedId [1, 1] .source).all fun (line, d) =>
  [(expandLine [] (.singular 0, .singular 0) true none .source, expandStep Beads contractedId [] (.singular 0, .singular 0) true none .source),
   (expandLine [] (.singular 0, .singular 0) false none .source, expandStep Beads contractedId [] (.singular 0, .singular 0) false none .source)].any fun
    | (l, .ok d') => l == line && decide (d' = d)
    | (_, .error _) => false
-- a contraction refused without a bias is offered with each bias that passes (`same` is
-- refused: `unsupported/colimit`)
#guard (movesAt Sc (Diag.identity scalars) [1, 1]).map (·.1) =
  ["contract at target s0 2 bias higher", "contract at target s0 2 bias lower"]
#guard (movesAt Sc (Diag.identity scalars) [1, 1] .source).map (·.1) =
  ["contract at source s0 2 bias higher", "contract at source s0 2 bias lower"]
#guard (movesAt Sc (Diag.identity scalars) [1, 1]).all fun (line, d) =>
  [Diagram.Theory.Contract.Bias.higher, .lower].any fun b =>
    line == contractLine [] 0 2 (some b) && (contractStep Sc (Diag.identity scalars) [] 0 2 .target (some b)).toOption == some d

-- `smooth` is offered only where it changes the result: for the weak units and the weak point
-- (at both ends), not for `beads` or the biased scalars (above)
#guard (movesAt Sm (Diag.identity units) [1, 1]).map (·.1) =
  ["contract at target s0 2", "contract at target s0 2 smooth"]
#guard (movesAt Sm (Diag.identity units) [1, 1] .source).map (·.1) =
  ["contract at source s0 2", "contract at source s0 2 smooth"]
#guard (movesAt Sm (Diag.identity pointBead) [1, 1]).map (·.1) =
  ["contract at target s0 2", "contract at target s0 2 smooth", "contract at target s0 2 in s0",
   "contract at target s0 2 smooth in s0"]
-- through the path `s0`: the contraction merges the weak point into `a`, the cospan becomes an
-- identity and the normalising propagation removes it, so the target is `a ⊗ β`, as at the top
-- level (homotopy-core gives `a ⊗ β` too)
#guard match contractStep Sm (Diag.identity pointBead) [.singular 0] 0 2 .target none true with
  | .ok d => d.tgt Sm.sig == .ok aβ
  | .error _ => false
#guard (movesAt Sm (Diag.identity units) [1, 1]).all fun (line, d) =>
  [false, true].any fun sm =>
    line == contractLine [] 0 2 none sm && (contractStep Sm (Diag.identity units) [] 0 2 .target none sm).toOption == some d

/-- `beads → side ← beads` (both legs the contraction): its backward split inside `s0` propagates
to a redundant cospan, which `expand … smooth` removes (`Tests/Internal/Expand.lean`). -/
def twice : Diag 3 := match Diag.cospans contracted with
  | [c] => Diag.mk beads [⟨c.fwd, c.fwd⟩]
  | _ => default

-- the smoothed backward split is offered; the forward one has nothing to smooth
#guard (movesAt Beads (Diag.identity twice) [1, 1, 1]).map (·.1) =
  ["expand at target s0 s0 forward in s0", "expand at target s0 s0 backward in s0",
   "expand at target s0 s0 backward smooth in s0"]
#guard match (movesAt Beads (Diag.identity twice) [1, 1, 1]).getLast? with
  | some (line, d) => line == expandLine [.singular 0] (.singular 0, .singular 0) false none .target true &&
      (expandStep Beads (Diag.identity twice) [.singular 0] (.singular 0, .singular 0) false none .target true).toOption == some d &&
      d.tgt Beads.sig == .ok (Diag.identity beads)
  | none => false

-- a contraction is offered when the picked coordinate is a regular end of its singular range
-- (the wire below or above the two beads), also inside a path
#guard (movesAt Beads (Diag.identity beads) [0, 1]).map (·.1) = ["contract at target s0 2"]
#guard (movesAt Beads (Diag.identity beads) [4, 1]).map (·.1) = ["contract at target s0 2"]
#guard (movesAt Sm (Diag.identity pointBead) [1, 0]).map (·.1) =
  ["contract at target s0 2", "contract at target s0 2 smooth", "contract at target s0 2 in s0",
   "contract at target s0 2 smooth in s0"]
-- a path through a regular height: the contraction inside the regular slice `beads` of `twice`
#guard match movesAt Beads (Diag.identity twice) [0, 1, 1] with
  | [(line, d)] => line == contractLine [.regular 0] 0 2 &&
      (contractStep Beads (Diag.identity twice) [.regular 0] 0 2).toOption == some d
  | _ => false

/-- The identity on `beads`, in the editor. -/
def v : ViewData := { title := "t", sig := Beads.sig, gens := gensOf Beads, diag := ⟨3, Diag.identity beads⟩,
                      cones := Beads.cones }
def ctx : InternalEditCtx := { marker := default, insertAt := default, indent := 4, n := 2,
                               goalTgt := beads', closeText? := some "beads'", closed := false, P? := some Beads }

-- at the top slice: the contraction (and no attachment of a 3-cell: there is none)
-- (the identity's top slice is also its bottom slice: the source moves too)
#guard ((candidatesAt v ctx [0, 1, 1]).map (·.line)) = #["contract at target s0 2", "contract at source s0 2"]
#guard ((candidatesAt v ctx [0, 1, 1]).map (·.boundary?)) = #[some "target", some "source"]
-- at the bottom slice of the contraction: the source moves only
#guard ((candidatesAt { v with diag := ⟨3, contracted⟩ } ctx [0, 1, 1]).map (·.line)) =
  #["contract at source s0 2"]
#guard (candidatesAt v ctx [0, 1, 1]).all fun c => c.ok && c.kind == "contract"
-- without the presentation the homotopy moves are not offered
#guard (candidatesAt v { ctx with P? := none } [0, 1, 1]).isEmpty
-- after the contraction, the two splits and, with the goal's target, nothing to close yet
#guard ((candidatesAt { v with diag := ⟨3, contracted⟩ } ctx [2, 1, 1]).map (·.line)) =
  #["expand at target s0 s0 forward", "expand at target s0 s0 backward"]

end MovesTest
