module

public import Diagram.Internal.Contract
public import Diagram.Internal.Expand
public import Diagram.Typing.Typed
public import Diagram.Typing.Orient

/-!
# Diagram.Internal.Moves — contraction and expansion as internal-mode steps (K4, K5)

The steps `contract at b …` and `expand at b …` of `diagram internal using P`
(`docs/Syntax.md` §1, internal only) extend the current cell by one cospan on its boundary
`b`, the target `t` or the source `s`:

* **contract** `s_i len [bias β] [smooth] [in path]`: `w : t → t'` is the contraction of cospans `i … i+len-1` of
  the slice of `t` at `path` (`Contract.contractIn`).  The cell gets the last cospan
  `⟨w, id⟩`; its new target is `t'`.  At the source, `w : s → s'` and the cell gets the first
  cospan `⟨id, w⟩`; its new source is `s'`.  A bias (two cospans) resolves components that the
  singular heights leave unordered (`Contract.contractGraph`); the checker is then the biased
  one.  With `smooth` (and always for a cancelling contraction) the cospan is `⟨w, sm⟩`
  (target) or `⟨sm, w⟩` (source), with `sm` the smoothing (`smoothRew`, `smoothIn`), checked
  as an expansion of the contracted boundary.
* **expand** `h₀ h₁ fwd? [in path] [#k]`: `w : t' → t` is an expansion at `(h₀, h₁)` of the
  slice at `path` (`Expand.expandCandidates`).  The cell gets the last cospan `⟨id, w⟩`; its
  new target is `t'`.  At the source, `w : s' → s` and the cell gets the first cospan
  `⟨w, id⟩`; its new source is `s'`.  `#k` (1-based) picks among several checked expansions;
  without `#k` several candidates are an error.

A move at the source is the move at the target read backwards: its move cell is the mirror
image of the target move cell on the same boundary, so both are gated the same way.

**The gate.**  The proposers are not trusted.  Each move passes, in order:

1. its checker: `checkContract` (an RV colimit of singular heights, for a contraction of a
   slice of dimension ≥ 2), `checkContract0` (a least upper bound of labels, dimension 1), or
   `Rew.check` (for a contraction below the top level); `checkExpand` for an expansion;
2. `Diag.check` of the **move cell** (`Diag.mk t [cospan]` at the target,
   `Diag.mk s' [cospan]` at the source);
3. the typing gate `typingGate P` of the move cell (K2): `checkLocalF P` for a directed
   presentation (`Diagram.Typing.LocalTyped`; the fast evaluation of N5, equal to `checkLocal`
   by `checkLocalF_eq`, so no new trust), and `checkLocalPF P` (equal to `checkLocalP` by
   `checkLocalIF_eq`) when some generator is invertible (`LocalTypedP`, which also types negative and zero points; decision 13). The move is a
   homotopy of `P`, not just a well-formed diagram;
4. `Diag.check` of the extended cell.

The elaborated term is a literal code: the kernel rechecks `Diag.check` and the boundaries
(`Cell.mk … rfl rfl`); it never searches.  `#k` is resolved at elaboration time by rerunning
the deterministic, bounded search; the list it indexes is the list of candidates that pass
the gate, in search order.

Heights are written `sN` (singular) and `rN` (regular), 0-based, as `Height`
(`docs/Conventions.md` §4).  A path lists heights outermost first.
-/

@[expose] public section

namespace Diagram.Internal.Moves

open Diagram.Core Diagram.Internal Diagram.Typing
open Diagram.Theory.Contract (Bias)

/-- A rejected move: an error code of `docs/Syntax.md` §4 and its message. -/
structure MoveErr where
  code : String
  msg : String
  deriving Repr, Inhabited

/-- The move monad. -/
abbrev MM := Except MoveErr

/-- The name of a height: `sN` or `rN`. -/
def heightName : Height → String
  | .regular i => s!"r{i}"
  | .singular i => s!"s{i}"

/-- Parse `sN` / `rN`. -/
def parseHeight (s : String) : Option Height :=
  match s.toList with
  | 'r' :: ds => (String.ofList ds).toNat?.map .regular
  | 's' :: ds => (String.ofList ds).toNat?.map .singular
  | _ => none

/-- ` in h₁ h₂ …`, or nothing for the top level. -/
def pathText (path : List Height) : String :=
  if path.isEmpty then "" else " in " ++ " ".intercalate (path.map heightName)

/-- The name of a bias. -/
def biasName : Bias → String
  | .higher => "higher"
  | .same => "same"
  | .lower => "lower"

/-- The name of a boundary in a step line. -/
def boundaryName : Boundary → String
  | .target => "target"
  | .source => "source"

/-- The step line of a contraction. -/
def contractLine (path : List Height) (i len : Nat) (bias : Option Bias := none)
    (smooth : Bool := false) (b : Boundary := .target) : String :=
  s!"contract at {boundaryName b} s{i} {len}{match bias with | some b => s!" bias {biasName b}" | none => ""}\
    {if smooth then " smooth" else ""}{pathText path}"

/-- The step line of an expansion (`k` is 1-based; `none` omits `#k`). -/
def expandLine (path : List Height) (pt : Height × Height) (forward : Bool) (k : Option Nat)
    (b : Boundary := .target) (smooth : Bool := false) : String :=
  s!"expand at {boundaryName b} {heightName pt.1} {heightName pt.2} {if forward then "forward" else "backward"}\
    {if smooth then " smooth" else ""}{pathText path}{match k with | some k => s!" #{k}" | none => ""}"

/-- Lift a core result. -/
def liftCore {α : Type} (what : String) : Except CoreError α → MM α
  | .ok a => .ok a
  | .error e => .error ⟨"shape/commute", s!"{what}: {repr e}"⟩

/-- Extend a cell by one cospan at its target. -/
def appendCospan {n : Nat} (c : Diag (n + 1)) (x : Cospan (Rew n)) : Diag (n + 1) :=
  Diag.mk (Diag.src c) (Diag.cospans c ++ [x])

/-- The typing gate: `checkLocalF` (fast, positive points only) for a directed presentation;
with invertible generators (decision 13) `checkLocalPF` (fast `checkLocalP`), which also types
their negative and zero points. -/
def typingGate (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  if directed P.sig then checkLocalF P m d else checkLocalPF P m d

/-- The typing gate means `LocalTypedP`: typed with the presentation's invertible generators. -/
theorem typingGate_iff (P : CheckedPres) (m : Nat) (d : Diag m) :
    typingGate P m d = true ↔ LocalTypedP P m d := by
  unfold typingGate
  split
  · rename_i hd
    rw [checkLocalF_eq, checkLocal_iff, localTypedP_directed hd]
  · exact checkLocalPF_iff P m d

/-- Gates 2 and 3: the move cell is well formed and locally typed. -/
def homotopyOk (P : CheckedPres) {n : Nat} (move : Diag (n + 1)) : Bool :=
  isOk (Diag.check P.sig move) && typingGate P (n + 1) move

/-- Gates 2 and 3 mean: well formed and locally typed (with the presentation's invertible
generators). -/
theorem homotopyOk_iff (P : CheckedPres) {n : Nat} (move : Diag (n + 1)) :
    homotopyOk P move = true ↔ isOk (Diag.check P.sig move) = true ∧ LocalTypedP P (n + 1) move := by
  simp only [homotopyOk, Bool.and_eq_true, typingGate_iff]

/-- For a directed presentation the gates mean: well formed and `LocalTyped`. -/
theorem homotopyOk_iff_directed (P : CheckedPres) (hd : directed P.sig = true) {n : Nat}
    (move : Diag (n + 1)) :
    homotopyOk P move = true ↔ isOk (Diag.check P.sig move) = true ∧ LocalTyped P (n + 1) move := by
  rw [homotopyOk_iff, localTypedP_directed hd]

/-- Gates 2 and 3, with the reason. -/
def homotopyGate (P : CheckedPres) {n : Nat} (move : Diag (n + 1)) (what : String) : MM Unit := do
  match Diag.check P.sig move with
  | .ok () => pure ()
  | .error e => throw ⟨"shape/commute", s!"the {what} cell does not check: {repr e}"⟩
  unless typingGate P (n + 1) move do
    throw ⟨"type/untyped", s!"the {what} is not locally typed: it is not a homotopy of the presentation"⟩

/-- Extend a cell by one cospan at its source; `s'` is the new source. -/
def prependCospan {n : Nat} (c : Diag (n + 1)) (s' : Diag n) (x : Cospan (Rew n)) : Diag (n + 1) :=
  Diag.mk s' (x :: Diag.cospans c)

/-- Gate 4 and the result, for a cell `next` extended by a move. -/
def checkExtended (P : CheckedPres) {n : Nat} (next : Diag (n + 1)) : MM (Diag (n + 1)) :=
  match Diag.check P.sig next with
  | .ok () => pure next
  | .error e => throw ⟨"shape/commute", s!"the extended cell does not check: {repr e}"⟩

/-- Gate 4 and the result, at the target. -/
def extendChecked (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (x : Cospan (Rew n)) :
    MM (Diag (n + 1)) :=
  checkExtended P (appendCospan c x)

/-- Gate 4 and the result, at the source; `s'` is the new source. -/
def extendCheckedSrc (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (s' : Diag n)
    (x : Cospan (Rew n)) : MM (Diag (n + 1)) :=
  checkExtended P (prependCospan c s' x)

/-! ## Contraction -/

/-- Why a contraction was not proposed, as a move error. -/
def contractErr : Contract.CErr → MoveErr
  | .outOfBounds => ⟨"select/out-of-range",
      "contraction needs at least two cospans, inside the slice; the heights or the path are out of bounds"⟩
  | .noDeltaColimit .. => ⟨"move/no-colimit",
      "the singular heights have no colimit (proved: two separating cocones)"⟩
  | .deltaUnknown => ⟨"move/no-colimit", "no colimit of the singular heights was found (absence not proved)"⟩
  | .nonUniqueMax => ⟨"unsupported/colimit",
      "two distinct labels share the maximal dimension: every upper bound lies above that dimension, \
        and whether a least one exists depends on the signature (not computed)"⟩
  | .notConnected => ⟨"move/no-colimit", "the contraction diagram is not connected"⟩
  | .labelInconsistency => ⟨"move/no-colimit", "the cocone does not commute on labels"⟩
  | .emptyFibre k => ⟨"move/no-colimit", s!"an empty fibre over height {k} with different legs"⟩
  | .orientation g o => ⟨"unsupported/orientation", match o with
      | some o => s!"the points of maximal dimension are generator {g.id} with several orientations; \
          they count to orientation {repr o} (homotopy-rs), but the generator is not invertible"
      | none => s!"the points of maximal dimension are generator {g.id} with several orientations, \
          and they do not cancel to one orientation (homotopy-rs counting)"⟩
  | .biasAmbiguous => ⟨"move/no-colimit",
      "the bias does not order the singular heights: two unordered components of equal priority, \
        one of them with no bias or a mixed one"⟩
  | .biasArity => ⟨"unsupported/bias", "a bias is supported for a contraction of two cospans only"⟩
  | .invalid msg => ⟨"move/no-colimit", msg⟩
  | .core e => ⟨"shape/commute", s!"{repr e}"⟩

/-- Gate 1 of a contraction `w` of the slice at `path` of `t` (with a bias: the biased
colimit, `Contract.checkContract … bias`). -/
def certifyContract (sig : Signature) (bias : Option Bias := none) :
    (n : Nat) → Diag n → List Height → Nat → Nat → Rew n → Bool
  | 0, _, _, _, _, _ => false
  | 1, t, [], i, len, w => Contract.checkContract0 sig t i len w
  | _ + 2, t, [], i, len, w => Contract.checkContract sig t i len w bias
  | _ + 1, t, _ :: _, _, _, w => isOk (Rew.check sig w t)

/-- The checked contraction of cospans `i … i+len-1` of the slice at `path` of `t`. -/
def contractRew (sig : Signature) (bias : Option Bias := none) :
    (n : Nat) → Diag n → List Height → Nat → Nat → MM (Rew n)
  | 0, _, _, _, _ => throw ⟨"type/dimension", "a point has no cospans to contract"⟩
  | m + 1, t, path, i, len =>
    match Contract.contractInB sig bias m t path i len with
    | .error e => throw (contractErr e)
    | .ok w =>
      if certifyContract sig bias (m + 1) t path i len w then pure w
      else throw ⟨"move/no-colimit", "the proposed contraction does not pass its checker"⟩

/-- **The smoothing through a path** (homotopy-rs `contract_in_path`, the `expand` part): the
rewrite `sm : t'' → t'` into the contracted `t'` of a contraction of cospans `i … i+len-1` of the
slice at `path` of `t`.

* At the end of the path the contracted cospan is smoothed coarsely
  (`Contract.coarseSmoothing`; homotopy-rs passes `cone_wise_smooth = false` below the top).
* At each height `h` of the path, outermost last, the smoothing `e` of the slice is lifted to
  the contracted diagram at this level (`Rew.check` of the level's contraction,
  `Contract.contractInB`) by propagation at the height of the new cospan
  (`Expand.expandPropagate` without anticontraction, the first candidate; homotopy-rs
  `expand_propagate(…, normalize, false)`).  At a regular `h` the contraction is a unit cone, so
  `h` becomes singular, and the propagation does not normalise; at a singular `h` it normalises
  (a redundant new cospan is removed).

`none` when a level does not propagate.  This is a proposal: the move checks `sm` as an
expansion of `t'` (`Expand.checkExpand`) and gates the whole move cell. -/
def smoothIn (sig : Signature) (bias : Option Bias) :
    (n : Nat) → Diag (n + 1) → List Height → Nat → Nat → Option (Rew (n + 1))
  | n, d, [], i, len => do
    let w ← (Contract.contractBase sig d i len bias).toOption
    match (show List (Cone (Rew n)) from w) with
    | [cone] => pure (Contract.coarseSmoothing n cone.index cone.body.target)
    | _ => none
  | 0, _, _ :: _, _, _ => none
  | n + 1, d, h :: rest, i, len => do
    let sl ← (Diag.slices sig d).toOption
    let s ← sl[h.toNat]?
    let e ← smoothIn sig bias n s rest i len
    let w ← (Contract.contractInB sig bias (n + 1) d (h :: rest) i len).toOption
    let d' ← (Rew.check sig w d).toOption
    let (j, normalize) := match h with
      | .regular j => (j, false)
      | .singular j => (j, true)
    (((Expand.expandPropagate sig Expand.searchS normalize d' j e (anticontract := false)) []).head?).map (·.1)

/-- The smoothing of a contraction `w` of cospans `i … i+len-1` of the slice at `path` of `t`,
and the smoothed diagram: `(smooth, t'')` with `smooth : t'' → t'`, checked as an expansion of
the contracted `t'` (`Expand.checkExpand`).  At the top level it is `Contract.smoothing`
(homotopy-rs `contract_base`, coarse and cone-wise); through a path, `smoothIn`. -/
def smoothRew (sig : Signature) (bias : Option Bias) (i len : Nat) :
    (n : Nat) → Diag n → Rew n → List Height → MM (Rew n × Diag n)
  | 0, _, _, _ => throw ⟨"type/dimension", "a point has no cospans to contract"⟩
  | m + 1, t, w, path => do
    let t' ← liftCore "the contracted diagram" (Rew.check sig w t)
    let sm : Rew (m + 1) ← match path with
      | [] => match (show List (Cone (Rew m)) from w) with
        | [cone] => pure (Contract.smoothing m cone.index cone.body.target)
        | _ => throw ⟨"move/no-colimit", "the contraction is not one cone"⟩
      | _ :: _ => match smoothIn sig bias m t path i len with
        | some sm => pure sm
        | none => throw ⟨"move/no-expansion",
            "the smoothing of the contraction does not propagate through the path"⟩
    let _ : DecidableEq (Rew (m + 1)) := instDecEqRew (m + 1)
    if sm = Rew.id (m + 1) then pure (sm, t')
    else
      unless Expand.checkExpand sig t' sm do
        throw ⟨"move/no-colimit", "the smoothing of the contraction does not pass its checker"⟩
      match (ops sig (m + 1)).bwd sm t' with
      | .ok t'' => pure (sm, t'')
      | .error e => throw ⟨"shape/commute", s!"the smoothing has no source: {repr e}"⟩

/-- **The `contract` step** on the boundary `b` of the current cell `c`; with `smooth`, the
contracted boundary is also smoothed (`smoothRew`; through a path, `smoothIn`).  A contraction
that cancels (`Contract.cancels`: its apex reaches a zero-oriented point, as `α ; α⁻¹ ⇛ α⁰`) is
smoothed even without `smooth`, as homotopy-rs does: `α ; α⁻¹` contracts to `id f`. -/
def contractStep (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (path : List Height)
    (i len : Nat) (b : Boundary := .target) (bias : Option Bias := none) (smooth : Bool := false) :
    MM (Diag (n + 1)) := do
  -- a cancelling contraction is always smoothed
  let smoothW (w : Rew n) : Bool := smooth || Contract.cancels n w
  match b with
  | .target =>
    let t ← liftCore "the current target" (c.tgt P.sig)
    let w ← contractRew P.sig bias n t path i len
    let sm ← if smoothW w then (·.1) <$> smoothRew P.sig bias i len n t w path else pure (Rew.id n)
    homotopyGate P (Diag.mk t [⟨w, sm⟩]) "contraction"
    extendChecked P c ⟨w, sm⟩
  | .source =>
    let s := Diag.src c
    let w ← contractRew P.sig bias n s path i len
    let (sm, s') ← if smoothW w then smoothRew P.sig bias i len n s w path
      else do pure (Rew.id n, ← liftCore "the contracted source" (Rew.check P.sig w s))
    homotopyGate P (Diag.mk s' [⟨sm, w⟩]) "contraction"
    extendCheckedSrc P c s' ⟨sm, w⟩

/-! ## Expansion -/

/-- The expansions of the slice at `path` of `t` that pass gate 1, in search order. -/
def expandRews (sig : Signature) (smooth : Bool := false) : (n : Nat) → Diag n → List Height →
    Height × Height → Bool → List (Rew n)
  | 0, _, _, _, _ => []
  | _ + 1, t, path, pt, fw => (Expand.expandCandidates sig t path pt fw (smooth := smooth)).map (·.1)

/-- Why the base move at the top level fails, when it does. -/
def expandReason : (n : Nat) → Diag n → Height × Height → Bool → Option Expand.EErr
  | _ + 2, t, pt, fw => match Expand.expandBase t pt fw with
    | .error e => some e
    | .ok _ => none
  | _, _, _, _ => none

/-- An `EErr` as a message. -/
def expandErrMsg : Expand.EErr → String
  | .outOfBounds => "the heights are out of bounds"
  | .noComponent => "no component of the singular slice is at that height"
  | .singleComponent => "the singular height has a single component: there is nothing to split"
  | .unsmoothable => "there is no matching pair of equal cones at that regular height"
  | .wrongLocation => "the two heights must both be singular (split) or both regular (matching pair)"

/-- The source `t'` of an expansion `w : t' → t`, recovered from its target. -/
def expandSource (sig : Signature) {n : Nat} (t : Diag n) (w : Rew n) : Option (Diag n) :=
  match (ops sig n).bwd w t with
  | .ok t' => some t'
  | .error _ => none

/-- The move cell of an expansion `w : t' → t` of the boundary `b`: `Diag.mk t [⟨id, w⟩]` at the
target, `Diag.mk t' [⟨w, id⟩]` at the source, with `t'` the source of `w`. -/
def expandMoveCell (sig : Signature) {n : Nat} (b : Boundary) (t : Diag n) (w : Rew n) :
    Option (Diag (n + 1)) :=
  match b with
  | .target => some (Diag.mk t [⟨Rew.id n, w⟩])
  | .source => (expandSource sig t w).map fun t' => Diag.mk t' [⟨w, Rew.id n⟩]

/-- The **checked** expansions of the boundary `t` (the `b` boundary of the cell): they pass all
gates (1–3), in search order.  `#k` indexes this list. -/
def expandChecked (P : CheckedPres) {n : Nat} (t : Diag n) (path : List Height)
    (pt : Height × Height) (forward : Bool) (b : Boundary := .target) (smooth : Bool := false) :
    List (Rew n) :=
  (expandRews P.sig smooth n t path pt forward).filter fun w =>
    match expandMoveCell P.sig b t w with
    | some m => homotopyOk P m
    | none => false

/-- **The `expand` step** on the boundary `b` of the current cell `c`, with the 1-based choice
`pick`. -/
def expandStep (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (path : List Height)
    (pt : Height × Height) (forward : Bool) (pick : Option Nat) (b : Boundary := .target)
    (smooth : Bool := false) : MM (Diag (n + 1)) := do
  if smooth && path.isEmpty then
    throw ⟨"unsupported/smooth", "smoothing applies to an expansion propagated through a path (`in h …`)"⟩
  let t ← match b with
    | .target => liftCore "the current target" (c.tgt P.sig)
    | .source => pure (Diag.src c)
  let raw := expandRews P.sig smooth n t path pt forward
  let ws := expandChecked P t path pt forward b smooth
  let w ← match ws, pick with
    | [], _ =>
      if !raw.isEmpty then
        throw ⟨"type/untyped", s!"none of the {raw.length} expansion(s) is locally typed: \
          none is a homotopy of the presentation"⟩
      else match (if path.isEmpty then expandReason n t pt forward else none) with
        | some e => throw ⟨"move/no-expansion", expandErrMsg e⟩
        | none => throw ⟨"move/no-expansion", "no expansion at these heights (no propagation through the path)"⟩
    | [w], none => pure w
    | ws, none => throw ⟨"select/ambiguous", s!"the expansion has {ws.length} checked candidates; add #k to choose"⟩
    | ws, some k =>
      if k = 0 then throw ⟨"select/out-of-range", "#k is 1-based"⟩
      else match ws[k - 1]? with
        | some w => pure w
        | none => throw ⟨"select/out-of-range", s!"#{k}, but the expansion has only {ws.length} checked candidates"⟩
  -- `w` passed gates 1–3 in `expandChecked`
  match b with
  | .target => extendChecked P c ⟨Rew.id n, w⟩
  | .source => match expandSource P.sig t w with
    | some t' => extendCheckedSrc P c t' ⟨w, Rew.id n⟩
    | none => throw ⟨"shape/commute", "the expansion has no source"⟩

/-! ## Moves at a point (the editor) -/

/-- The number of cospans of the slice at `path`. -/
def sliceSize (sig : Signature) : (n : Nat) → Diag n → List Height → Option Nat
  | 0, _, _ => none
  | _ + 1, d, [] => some (Diag.cospans d).length
  | m + 1, d, h :: rest => match Diag.slices sig d with
    | .ok sl => sl[h.toNat]?.bind fun s => sliceSize sig m s rest
    | .error _ => none

/-- The checked moves whose location contains the point `coord` (interleaved heights) of the
boundary `b` of `c` (the target, or the source): for every prefix of `coord` as the path, the
contractions of intervals `i … i+len-1` with `2i ≤ h ≤ 2(i+len)` for the next coordinate `h`
(the singular range contains `h`, or `h` is one of its two regular ends), and the expansions at
the next two coordinates (both directions, every checked candidate), below a singular path.  A contraction of two
cospans that is refused without a bias is retried with each bias (`higher`, `same`, `lower`),
and each one that passes is offered.

`smooth` is offered only where it changes the result: after each contraction, its smoothed
version (through a path: `smoothIn`) when that passes and gives a different cell; after the expansions
of one direction through a path, the smoothed candidates that are not plain ones (`#k` indexes
the smoothed list, as in `expandStep … smooth`).  So a move with nothing to smooth is offered
once.

Each move is the step line and the resulting cell; every one is the result of `contractStep` /
`expandStep` on that line.

**Cost.** Contractions are tried at every prefix of `coord`, regular heights included: a
contraction inside a regular slice is a real move (`contractInB` inserts a cospan with both legs
the slice's contraction), so the prefixes are not bounded to singular heights.  There are at most
`n + 1` prefixes; at each, every interval of at least two cospans that meets `h` is tried, which
is quadratic in the slice size, and every try that passes its checker runs the typing gate. -/
def movesAt (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (coord : List Nat)
    (b : Boundary := .target) : List (String × Diag (n + 1)) := Id.run do
  let bdry : Option (Diag n) := match b with
    | .target => (c.tgt P.sig).toOption
    | .source => some (Diag.src c)
  let some t := bdry | return []
  let mut out : List (String × Diag (n + 1)) := []
  for k in List.range coord.length do
    let path := (coord.take k).map Height.ofNat
    let h := coord.getD k 0
    -- contractions of `i … i+len-1` with `2i ≤ h ≤ 2(i+len)`: the singular range contains
    -- `h`, or `h` is one of its regular ends
    if let some size := sliceSize P.sig n t path then
      for i in List.range size do
        for len in List.range (size + 1 - i) do
          if len < 2 ∨ ¬ (2 * i ≤ h ∧ h ≤ 2 * (i + len)) then continue
          -- the contraction with `bias`, then its smoothing if that differs
          let offer (out : List (String × Diag (n + 1))) (bias : Option Bias) (d : Diag (n + 1)) :=
            let out := out ++ [(contractLine path i len bias false b, d)]
            match contractStep P c path i len b bias true with
            | .ok d' => if d' == d then out else out ++ [(contractLine path i len bias true b, d')]
            | .error _ => out
          match contractStep P c path i len b with
          | .ok d => out := offer out none d
          | .error _ =>
            if len = 2 then
              for bias in [Bias.higher, .same, .lower] do
                if let .ok d := contractStep P c path i len b (some bias) then
                  out := offer out (some bias) d
    -- expansions at the next two coordinates, below a singular path
    if k + 2 ≤ coord.length ∧ path.all (· matches .singular _) then
      let pt := (Height.ofNat h, Height.ofNat (coord.getD (k + 1) 0))
      for fw in [true, false] do
        let ws := expandChecked P t path pt fw b
        -- with a path, the smoothed candidates too (`smooth` needs one)
        let wsS := if path.isEmpty then [] else expandChecked P t path pt fw b (smooth := true)
        for (smooth, list) in [(false, ws), (true, wsS)] do
          let pick (j : Nat) := if list.length > 1 then some (j + 1) else none
          for j in List.range list.length do
            let some w := list[j]? | continue
            -- a smoothed candidate that is also a plain one changes nothing
            if smooth && ws.contains w then continue
            -- `w` passed gates 1–3: the last steps of `expandStep`
            let res : MM (Diag (n + 1)) := match b with
              | .target => extendChecked P c ⟨Rew.id n, w⟩
              | .source => match expandSource P.sig t w with
                | some t' => extendCheckedSrc P c t' ⟨w, Rew.id n⟩
                | none => throw ⟨"shape/commute", "the expansion has no source"⟩
            if let .ok d := res then
              out := out ++ [(expandLine path pt fw (pick j) b smooth, d)]
  return out

/-! ## Forms of an invertible generator (decision 13)

The diagrams `attach` can insert for a generator `α`: its atomic cone, and for an invertible `α`
also its inverse `α⁻¹` (`invD`, homotopy-rs `DiagramN::inverse`) and its bubble
`id (∂⁻α) ⇛ α ; α⁻¹` (`bubble`, homotopy-rs `DiagramN::bubble`). -/

/-- An attachable form of a generator. -/
inductive GenForm where
  | gen
  | inv
  | bubble
  deriving DecidableEq, Repr, Inhabited

/-- How the form is written after `attach`. -/
def GenForm.text (f : GenForm) (name : String) : String :=
  match f with
  | .gen => name
  | .inv => name ++ "⁻¹"
  | .bubble => "bubble " ++ name

/-- The forms of a generator: only itself when it is directed. -/
def genForms (invertible : Bool) : List GenForm :=
  if invertible then [.gen, .inv, .bubble] else [.gen]

/-- The diagram of a form of the generator with atomic cone `cg`. -/
def formDiag (sig : Signature) (f : GenForm) : (Σ n, Diag n) → Except CoreError (Σ n, Diag n)
  | ⟨n + 1, cg⟩ => match f with
    | .gen => pure ⟨n + 1, cg⟩
    | .inv => do pure ⟨n + 1, ← invD sig cg⟩
    | .bubble => do pure ⟨n + 2, ← bubble sig cg⟩
  | ⟨0, c⟩ => match f with
    | .gen => pure ⟨0, c⟩
    | _ => raise 0 .decode

end Diagram.Internal.Moves
