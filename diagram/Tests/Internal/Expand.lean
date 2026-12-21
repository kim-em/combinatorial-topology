import Diagram.Internal.Expand
import Diagram.Tactic.Internal
import Diagram.Typing.Typed

/-! # K5 expansion

* **Split** two beads at one height into two heights, in either order; the
  expansion cell is well formed and locally typed (a homotopy).  A lone component does not
  split.
* **Matching pair**: a forward and a backward cone with equal bodies over one height is
  removed; unequal ones are not.
* **Propagation**: inside the singular slice of a 3-diagram, both legs factor through the
  split (`h ≫ e = f`).
* **Anticontraction**: when only one leg factors, the expansion propagates by an antipushout
  (homotopy-rs `antipushout`); the result passes `checkExpand` and replays from its branch.
* **Bubble insertion**: when neither leg factors and both are homotopies, the cospan is replaced
  by a bubble; it replays only from its own branch, and a leg reaching a 3-cell is not a
  homotopy.
* **Smoothing** (`expand … smooth`): a redundant new cospan is removed, as homotopy-core does.
* **Typing in dimension 4**: the move cells of these expansions are homotopies, also
  through the tactic.
* **Factorisation**: level-zero labels are solved from the composition table; an impossible
  reordering has no factorisation.
* **Replay**: every candidate is rebuilt from its branch alone, and a wrong branch fails. -/

open Diagram.Core Diagram.Internal Diagram.Internal.Expand Diagram.Typing

namespace K5ExpandTest

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

/-- `α` then `β`, and `β` then `α`. -/
def beads : Diag 2 := diagram% Beads ((α b) ; (a β))
def beads' : Diag 2 := diagram% Beads ((a β) ; (α b))

/-- Concatenate the cones of two 1-rewrites. -/
def cat (r s : Rew 1) : Rew 1 :=
  show List (Cone (Rew 0)) from (show List (Cone (Rew 0)) from r) ++ (show List (Cone (Rew 0)) from s)

/-- Both beads at one height: the cones of the two cospans of `beads` in one cospan. -/
def side : Diag 2 :=
  match Diag.cospans beads with
  | [c₀, c₁] => Diag.mk (Diag.src beads)
      [⟨cat c₀.fwd c₁.fwd, cat c₀.bwd c₁.bwd⟩]
  | _ => default

#guard isOk (Diag.check Beads.sig side)

#guard (Diag.cospans side).length = 1

/-- The expansion cell: the identity on `t` followed by `⟨id, w⟩`; its target is `w`'s source. -/
def cell (t : Diag 2) (w : Rew 2) : Diag 3 := Diag.mk t [⟨Rew.id 2, w⟩]

/-- The source of an expansion of `t`. -/
def srcOf (t : Diag 2) (w : Rew 2) : Except CoreError (Diag 2) := (ops Beads.sig 2).bwd w t

/-! ## Split -/

def splitF : List (Rew 2 × List Nat) := expandCandidates Beads.sig side [] (.singular 0, .singular 0) true
def splitB : List (Rew 2 × List Nat) := expandCandidates Beads.sig side [] (.singular 0, .singular 0) false

#guard splitF.length = 1
#guard splitB.length = 1
-- forward moves the chosen component (`α`) to the later cospan, backward to the earlier one
#guard splitF.all fun (w, _) => srcOf side w == .ok beads'
#guard splitB.all fun (w, _) => srcOf side w == .ok beads
-- the expansion cells are homotopies
#guard (splitF ++ splitB).all fun (w, _) =>
  isOk (Diag.check Beads.sig (cell side w)) && checkLocal Beads 3 (cell side w)
-- splitting at the other component
#guard (expandCandidates Beads.sig side [] (.singular 0, .singular 1) true).all fun (w, _) =>
  srcOf side w == .ok beads

-- A lone component does not split.
#guard expandBaseSingular (diagram% Beads (α b)) 0 0 true = .error .singleComponent
#guard expandBaseSingular (diagram% Beads (α b)) 0 5 true = .error .noComponent
#guard expandCandidates Beads.sig (diagram% Beads (α b)) [] (.singular 0, .singular 0) true = []

/-! ## Matching pair

`bubble` has one cospan whose legs are the same unit cone (an `f` created from nothing, with
an empty source): the pair is removed and the height disappears.  Unequal cones, or cones with
a non-empty source, are not a matching pair. -/

diagram_signature UC where
  object x
  arrow f : x -> x
  cell u : id x => f

def bubble : Diag 2 :=
  match Diag.cospans (diagram% UC (u)) with
  | [c] => Diag.mk (Diag.src (diagram% UC (u))) [⟨c.fwd, c.fwd⟩]
  | _ => default

#guard isOk (Diag.check UC.sig bubble)
#guard match expandBaseRegular bubble 0 0 true with
  | .ok w => checkExpand UC.sig bubble w &&
      ((ops UC.sig 2).bwd w bubble).map (fun d => (Diag.cospans d).length) == .ok 0
  | .error _ => false
#guard expandBaseRegular (diagram% UC (u)) 0 0 true = .error .unsmoothable
#guard expandBaseRegular (diagram% Beads (α)) 0 0 true = .error .unsmoothable

/-! ## Propagation through a 3-diagram

`twice` has slices `beads → side ← beads` (both legs the contraction `w`).  Splitting its
singular slice by `e` factors both legs: `h ≫ e = w` with `h = id`.  The result is the weak
unit on `beads`. -/

def w : Rew 2 := match splitB with
  | (w, _) :: _ => w
  | [] => default

def twice : Diag 3 := Diag.mk beads [⟨w, w⟩]

#guard isOk (Diag.check Beads.sig twice)

def prop : List (Rew 3 × List Nat) :=
  expandCandidates Beads.sig twice [.singular 0] (.singular 0, .singular 0) false

#guard prop.length = 1
-- the other split does not propagate: `beads → side` does not factor through `beads' → side`
-- (and neither does the backward leg, so there is no anticontraction; see below)
#guard prop.all fun (r, _) => (ops Beads.sig 3).bwd r twice == .ok (Diag.weakUnit beads)

/-! ## Anticontraction

`half` is `beads → side ← side` (the contraction `w`, then the identity) and `cross` is
`beads → side ← beads'` (`w`, then the other contraction `wF`).  Splitting the singular slice by
`e = w : beads → side` factors the forward leg (`id ≫ e = w`) but not the backward one
(`side → beads` and `beads' → beads` do not exist), so the factorisation search alone finds
nothing.  Anticontraction splits the backward leg through its join (`side`, with `incl = id`)
and takes the antipushout `beads ← beads → side` of `e` and `incl`: the new source has two
cospans, `beads → beads ← beads` and `beads → side ← …`. -/

def wF : Rew 2 := match splitF with
  | (w, _) :: _ => w
  | [] => default

def half : Diag 3 := Diag.mk beads [⟨w, Rew.id 2⟩]
def cross : Diag 3 := Diag.mk beads [⟨w, wF⟩]

#guard isOk (Diag.check Beads.sig half)
#guard isOk (Diag.check Beads.sig cross)

-- no pair of factorisations: the backward legs do not factor through `e`
#guard (factorize Beads.sig searchS 2 side (Rew.id 2) w []).isEmpty
#guard (factorize Beads.sig searchS 2 beads' wF w []).isEmpty

-- the sink factorisation of `wF` is through `side` itself
#guard match factorizeSink Beads.sig 2 [beads'] side [wF] with
  | some ([p], q, J) => J == side && q == Rew.id 2 && Rew.comp Beads.sig beads' p q == .ok wF
  | _ => false
-- the antipushout of `e` and the identity is `beads ← beads → side`
#guard (antipushout Beads.sig 2 beads side side w (Rew.id 2)).head? ==
  some (beads, Rew.id 2, w)

def antiHalf : List (Rew 3 × List Nat) :=
  expandCandidates Beads.sig half [.singular 0] (.singular 0, .singular 0) false
def antiCross : List (Rew 3 × List Nat) :=
  expandCandidates Beads.sig cross [.singular 0] (.singular 0, .singular 0) false
/-- The other split: the backward leg `wF` factors, the forward one does not. -/
def antiCrossF : List (Rew 3 × List Nat) :=
  expandCandidates Beads.sig cross [.singular 0] (.singular 0, .singular 0) true

/-- The source of an expansion of a 3-diagram. -/
def srcOf3 (d : Diag 3) (r : Rew 3) : Except CoreError (Diag 3) := (ops Beads.sig 3).bwd r d

#guard antiHalf.map (srcOf3 half ·.1) == [.ok (Diag.mk beads [⟨Rew.id 2, Rew.id 2⟩, ⟨w, Rew.id 2⟩])]
#guard antiCross.map (srcOf3 cross ·.1) == [.ok (Diag.mk beads [⟨Rew.id 2, Rew.id 2⟩, ⟨w, wF⟩])]
#guard antiCrossF.map (srcOf3 cross ·.1) == [.ok (Diag.mk beads [⟨w, wF⟩, ⟨Rew.id 2, Rew.id 2⟩])]
-- every candidate passed `checkExpand`; each replays from its branch
#guard antiHalf.all fun (r, br) =>
  expandReplay Beads.sig half [.singular 0] (.singular 0, .singular 0) false br == some r
#guard antiCross.all fun (r, br) =>
  expandReplay Beads.sig cross [.singular 0] (.singular 0, .singular 0) false br == some r
#guard antiCrossF.all fun (r, br) =>
  expandReplay Beads.sig cross [.singular 0] (.singular 0, .singular 0) true br == some r
/-! ## Typing in dimension 4

The move cells of the expansions inside a 3-diagram are homotopies (`checkLocalF`, the typing
gate), and the `expand … in s0` step passes all its gates. -/

/-- The move cell of an expansion `r` of the target `d`. -/
def cell4 (d : Diag 3) (r : Rew 3) : Diag 4 := Diag.mk d [⟨Rew.id 3, r⟩]

#guard prop.all fun (r, _) => checkLocalF Beads 4 (cell4 twice r)
#guard antiHalf.all fun (r, _) => checkLocalF Beads 4 (cell4 half r)
#guard antiCross.all fun (r, _) => checkLocalF Beads 4 (cell4 cross r)
#guard antiCrossF.all fun (r, _) => checkLocalF Beads 4 (cell4 cross r)
-- the step: propagation (`twice`), anticontraction (`half`, `cross`) and, for the other split
-- of `twice` and `half`, bubble insertion (below)
#guard [twice, half, cross].map (fun d => [true, false].map fun fw =>
  match Diagram.Internal.Moves.expandStep Beads (Diag.identity d) [.singular 0]
    (.singular 0, .singular 0) fw none with
  | .ok _ => "ok"
  | .error e => e.code) =
  [["ok", "ok"], ["ok", "ok"], ["ok", "ok"]]

/-- The split inside `twice`, through the tactic (the path `in s0` ends at the line break). -/
def twiceSplit : Cell Beads 4 twice (Diag.weakUnit beads) := by
  diagram internal using Beads
    start twice
    expand at target s0 s0 backward in s0
    finish Diag.weakUnit beads

#guard checkLocalF Beads 4 twiceSplit.code

/-! ## Bubble insertion

Neither leg of `twice` (`w : beads → side`, twice) factors through the other split
`wF : beads' → side`, and neither arm of anticontraction applies.  Both legs are homotopies (the
2-cells `α`, `β` are not above the dimension of the slices), so the cospan is replaced by the
bubble `beads → side ← beads' → side ← beads` (homotopy-rs `expand_propagate`, last arm). -/

def bub : List (Rew 3 × List Nat) :=
  expandCandidates Beads.sig twice [.singular 0] (.singular 0, .singular 0) true

#guard bub.map (fun (r, br) => (br, srcOf3 twice r)) == [([0], .ok (Diag.mk beads [⟨w, wF⟩, ⟨wF, w⟩]))]
#guard bub.all fun (r, br) =>
  expandReplay Beads.sig twice [.singular 0] (.singular 0, .singular 0) true br == some r
-- another arm's branch does not replay as a bubble
#guard expandReplay Beads.sig twice [.singular 0] (.singular 0, .singular 0) true [7] = none
#guard expandReplay Beads.sig twice [.singular 0] (.singular 0, .singular 0) true [] = none
-- the bubble is a homotopy, through the step and the tactic
#guard bub.all fun (r, _) => checkLocalF Beads 4 (cell4 twice r)

/-- The bubble inside `twice`, through the tactic. -/
def twiceBubble : Cell Beads 4 twice (Diag.mk beads [⟨w, wF⟩, ⟨wF, w⟩]) := by
  diagram internal using Beads
    start twice
    expand at target s0 s0 forward in s0
    finish Diag.mk beads [⟨w, wF⟩, ⟨wF, w⟩]

#guard checkLocalF Beads 4 twiceBubble.code

-- the homotopy test: the legs of `twice` are homotopies; a leg reaching a 3-cell is not
#guard isHomotopy 2 w && isHomotopy 2 wF
#guard maxDims 2 w = (some 2, some 2)

diagram_signature Beads3 where
  object x
  arrow a : x -> x
  cell α : a => a
  cell γ : α => α

#guard match Diag.cospans (diagram% Beads3 (γ)) with
  | [c] => !isHomotopy 2 c.fwd && !isHomotopy 2 c.bwd && maxDims 2 c.fwd = (some 2, some 3)
  | _ => false

/-! ## Smoothing (`expand … smooth`)

The backward split inside `twice` propagates with `hf = hb = id`: a redundant new cospan.  Without
`smooth` it is kept (`twice ⇛ Diag.weakUnit beads`, above); with `smooth` it is removed, as
homotopy-core does (`expand_in_path(twice, [s0], [s0, s0], Backward)` gives a source with no
cospans): `twice ⇛ beads`. -/

def propS : List (Rew 3 × List Nat) :=
  expandCandidates Beads.sig twice [.singular 0] (.singular 0, .singular 0) false (smooth := true)

#guard propS.map (fun (r, br) => (br, srcOf3 twice r)) == [([], .ok (Diag.identity beads))]
#guard propS.all fun (r, br) =>
  expandReplay Beads.sig twice [.singular 0] (.singular 0, .singular 0) false br (smooth := true) == some r
#guard propS.all fun (r, _) => checkLocalF Beads 4 (cell4 twice r)
-- where nothing is redundant, `smooth` changes nothing
#guard expandCandidates Beads.sig twice [.singular 0] (.singular 0, .singular 0) true (smooth := true) == bub
#guard expandCandidates Beads.sig half [.singular 0] (.singular 0, .singular 0) false (smooth := true) ==
  antiHalf

/-- The smoothed split inside `twice`, through the tactic. -/
def twiceSplitSmooth : Cell Beads 4 twice (Diag.identity beads) := by
  diagram internal using Beads
    start twice
    expand at target s0 s0 backward smooth in s0
    finish Diag.identity beads

#guard checkLocalF Beads 4 twiceSplitSmooth.code

/-- error: diagram [unsupported/smooth]: smoothing applies to an expansion propagated through a path (`in h …`) -/
#guard_msgs in
example : Cell Beads 3 beads beads := by
  diagram internal using Beads
    start beads
    expand at target s0 s0 forward smooth
    finish beads

/-! ## Factorisation -/

-- `h ≫ g = f` with `f = g` is the identity; the reordering `beads → beads'` does not exist.
#guard (factorize Beads.sig searchS 2 beads w w []).map (·.1) = [Rew.id 2]
#guard (factorize Beads.sig searchS 2 beads w (match splitF with | (w, _) :: _ => w | [] => default) []).isEmpty

/-- `padded` is `beads` with a weak unit inserted before `β`; `absorb : padded → beads` merges the
unit into `β`'s cospan (one cone of width two).  For `f = absorb ≫ w`, the search must find a
monotone map `[2] → [1]` and solve every slice equation; `absorb` is among the solutions. -/
def padded : Diag 2 := match Diag.cospans beads with
  | [c₀, c₁] => Diag.mk (Diag.src beads) [c₀, ⟨Rew.id 1, Rew.id 1⟩, c₁]
  | _ => default

def absorb : Rew 2 := match Diag.cospans beads with
  | [_, c₁] => show List (Cone (Rew 1)) from
      [⟨1, { source := [⟨Rew.id 1, Rew.id 1⟩, c₁], target := c₁,
             reg := [c₁.fwd, c₁.fwd, c₁.bwd], sing := [c₁.fwd, Rew.id 1] }⟩]
  | _ => default

#guard isOk (Diag.check Beads.sig padded)
#guard Rew.check Beads.sig absorb padded == .ok beads

def absorbW : Rew 2 := match Rew.comp Beads.sig padded absorb w with
  | .ok r => r
  | .error _ => default

#guard ((factorize Beads.sig searchS 2 padded absorbW w []).map (·.1)).contains absorb
#guard (factorize Beads.sig searchS 2 padded absorbW w []).all fun (h, _) =>
  checkFactor Beads.sig padded absorbW w h
-- replay of each solution takes exactly its recorded choices
#guard (factorize Beads.sig searchS 2 padded absorbW w []).all fun (h, br) =>
  (factorize Beads.sig replayS 2 padded absorbW w br).any (·.1 == h)

/-- Level zero: for every row `l₁ ∘ l₂ = l` of the composition table (with a typed first
port), the label `l₁` is found from `l` and `l₂`. -/
def rowSolved (r : LabelRule) : Bool :=
  match r.first with
  | none => true
  | some l₁ =>
    match (Beads.sig.find? r.mid).bind (fun e => (e.ports.find? (·.1 == l₁)).map (·.2)) with
    | none => true
    | some src =>
      let a : Cell0 := ⟨src, .pos⟩
      let b : Cell0 := ⟨r.mid, .pos⟩
      let c : Cell0 := ⟨r.tgt, .pos⟩
      ((factorize0 Beads.sig searchS (.step a c r.result) (.step b c r.second)) []).any
        (·.1 == .step a b (some l₁))

#guard !Beads.sig.rules.isEmpty
#guard Beads.sig.rules.all rowSolved

/-! ## Replay -/

#guard (splitF ++ splitB).all fun (w, br) =>
  expandReplay Beads.sig side [] (.singular 0, .singular 0) true br == some w ||
  expandReplay Beads.sig side [] (.singular 0, .singular 0) false br == some w
#guard prop.all fun (r, br) =>
  expandReplay Beads.sig twice [.singular 0] (.singular 0, .singular 0) false br == some r
-- a branch that names no candidate fails instead of searching
#guard expandReplay Beads.sig twice [.singular 0] (.singular 0, .singular 0) false [7, 7, 7] = none

end K5ExpandTest
