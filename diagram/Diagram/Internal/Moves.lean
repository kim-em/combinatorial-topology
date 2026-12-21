module

public import Diagram.Internal.Contract
public import Diagram.Internal.Expand
public import Diagram.Typing.Typed

/-!
# Diagram.Internal.Moves — contraction and expansion as internal-mode steps (K4, K5)

The steps `contract at target …` and `expand at target …` of `diagram internal using P`
(`docs/Syntax.md` §1, internal only) extend the current cell by one cospan on its target `t`:

* **contract** `s_i len [in path]`: `w : t → t'` is the contraction of cospans `i … i+len-1` of
  the slice of `t` at `path` (`Contract.contractIn`).  The cell gets the cospan `⟨w, id⟩`; its
  new target is `t'`.
* **expand** `h₀ h₁ fwd? [in path] [#k]`: `w : t' → t` is an expansion at `(h₀, h₁)` of the
  slice at `path` (`Expand.expandCandidates`).  The cell gets the cospan `⟨id, w⟩`; its new
  target is `t'`.  `#k` (1-based) picks among several checked expansions; without `#k`
  several candidates are an error.

**The gate.**  The proposers are not trusted.  Each move passes, in order:

1. its checker: `checkContract` (an RV colimit of singular heights, for a contraction of a
   slice of dimension ≥ 2), `checkContract0` (a least upper bound of labels, dimension 1), or
   `Rew.check` (for a contraction below the top level); `checkExpand` for an expansion;
2. `Diag.check` of the **move cell** `Diag.mk t [cospan]`;
3. the typing gate `checkLocalF P` of the move cell (K2, `Diagram.Typing.LocalTyped`; the fast
   evaluation of N5, equal to `checkLocal` by `checkLocalF_eq`, so no new trust): the move
   is a homotopy of `P`, not just a well-formed diagram;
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

/-- The step line of a contraction. -/
def contractLine (path : List Height) (i len : Nat) : String :=
  s!"contract at target s{i} {len}{pathText path}"

/-- The step line of an expansion (`k` is 1-based; `none` omits `#k`). -/
def expandLine (path : List Height) (pt : Height × Height) (forward : Bool) (k : Option Nat) :
    String :=
  s!"expand at target {heightName pt.1} {heightName pt.2} {if forward then "forward" else "backward"}\
    {pathText path}{match k with | some k => s!" #{k}" | none => ""}"

/-- Lift a core result. -/
def liftCore {α : Type} (what : String) : Except CoreError α → MM α
  | .ok a => .ok a
  | .error e => .error ⟨"shape/commute", s!"{what}: {repr e}"⟩

/-- Extend a cell by one cospan at its target. -/
def appendCospan {n : Nat} (c : Diag (n + 1)) (x : Cospan (Rew n)) : Diag (n + 1) :=
  Diag.mk (Diag.src c) (Diag.cospans c ++ [x])

/-- Gates 2 and 3: the move cell is well formed and locally typed. -/
def homotopyOk (P : CheckedPres) {n : Nat} (move : Diag (n + 1)) : Bool :=
  isOk (Diag.check P.sig move) && checkLocalF P (n + 1) move

/-- Gates 2 and 3 mean: well formed and locally typed. -/
theorem homotopyOk_iff (P : CheckedPres) {n : Nat} (move : Diag (n + 1)) :
    homotopyOk P move = true ↔ isOk (Diag.check P.sig move) = true ∧ LocalTyped P (n + 1) move := by
  simp only [homotopyOk, Bool.and_eq_true, checkLocalF_eq, checkLocal_iff]

/-- Gates 2 and 3, with the reason. -/
def homotopyGate (P : CheckedPres) {n : Nat} (move : Diag (n + 1)) (what : String) : MM Unit := do
  match Diag.check P.sig move with
  | .ok () => pure ()
  | .error e => throw ⟨"shape/commute", s!"the {what} cell does not check: {repr e}"⟩
  unless checkLocalF P (n + 1) move do
    throw ⟨"type/untyped", s!"the {what} is not locally typed: it is not a homotopy of the presentation"⟩

/-- Gate 4 and the result. -/
def extendChecked (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (x : Cospan (Rew n)) :
    MM (Diag (n + 1)) :=
  let next := appendCospan c x
  match Diag.check P.sig next with
  | .ok () => pure next
  | .error e => throw ⟨"shape/commute", s!"the extended cell does not check: {repr e}"⟩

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
  | .invalid msg => ⟨"move/no-colimit", msg⟩
  | .core e => ⟨"shape/commute", s!"{repr e}"⟩

/-- Gate 1 of a contraction `w` of the slice at `path` of `t`. -/
def certifyContract (sig : Signature) : (n : Nat) → Diag n → List Height → Nat → Nat → Rew n → Bool
  | 0, _, _, _, _, _ => false
  | 1, t, [], i, len, w => Contract.checkContract0 sig t i len w
  | _ + 2, t, [], i, len, w => Contract.checkContract sig t i len w
  | _ + 1, t, _ :: _, _, _, w => isOk (Rew.check sig w t)

/-- The checked contraction of cospans `i … i+len-1` of the slice at `path` of `t`. -/
def contractRew (sig : Signature) : (n : Nat) → Diag n → List Height → Nat → Nat → MM (Rew n)
  | 0, _, _, _, _ => throw ⟨"type/dimension", "a point has no cospans to contract"⟩
  | m + 1, t, path, i, len =>
    match Contract.contractIn sig m t path i len with
    | .error e => throw (contractErr e)
    | .ok w =>
      if certifyContract sig (m + 1) t path i len w then pure w
      else throw ⟨"move/no-colimit", "the proposed contraction does not pass its checker"⟩

/-- **The `contract` step** on the current cell `c`. -/
def contractStep (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (path : List Height)
    (i len : Nat) : MM (Diag (n + 1)) := do
  let t ← liftCore "the current target" (c.tgt P.sig)
  let w ← contractRew P.sig n t path i len
  homotopyGate P (Diag.mk t [⟨w, Rew.id n⟩]) "contraction"
  extendChecked P c ⟨w, Rew.id n⟩

/-! ## Expansion -/

/-- The expansions of the slice at `path` of `t` that pass gate 1, in search order. -/
def expandRews (sig : Signature) : (n : Nat) → Diag n → List Height → Height × Height → Bool →
    List (Rew n)
  | 0, _, _, _, _ => []
  | _ + 1, t, path, pt, fw => (Expand.expandCandidates sig t path pt fw).map (·.1)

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

/-- The **checked** expansions: they pass all gates (1–3), in search order.  `#k` indexes this
list. -/
def expandChecked (P : CheckedPres) {n : Nat} (t : Diag n) (path : List Height)
    (pt : Height × Height) (forward : Bool) : List (Rew n) :=
  (expandRews P.sig n t path pt forward).filter fun w => homotopyOk P (Diag.mk t [⟨Rew.id n, w⟩])

/-- **The `expand` step** on the current cell `c`, with the 1-based choice `pick`. -/
def expandStep (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (path : List Height)
    (pt : Height × Height) (forward : Bool) (pick : Option Nat) : MM (Diag (n + 1)) := do
  let t ← liftCore "the current target" (c.tgt P.sig)
  let raw := expandRews P.sig n t path pt forward
  let ws := expandChecked P t path pt forward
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
  extendChecked P c ⟨Rew.id n, w⟩

/-! ## Moves at a point (the editor) -/

/-- The number of cospans of the slice at `path`. -/
def sliceSize (sig : Signature) : (n : Nat) → Diag n → List Height → Option Nat
  | 0, _, _ => none
  | _ + 1, d, [] => some (Diag.cospans d).length
  | m + 1, d, h :: rest => match Diag.slices sig d with
    | .ok sl => sl[h.toNat]?.bind fun s => sliceSize sig m s rest
    | .error _ => none

/-- The checked moves whose location contains the point `coord` (interleaved heights) of the
target of `c`: for every prefix of `coord` as the path, the contractions of intervals whose
singular heights contain the next coordinate, and the expansions at the next two coordinates
(both directions, every checked candidate).  Each is the step line and the resulting cell;
every one is the result of `contractStep` / `expandStep` on that line. -/
def movesAt (P : CheckedPres) {n : Nat} (c : Diag (n + 1)) (coord : List Nat) :
    List (String × Diag (n + 1)) := Id.run do
  let .ok t := c.tgt P.sig | return []
  let mut out : List (String × Diag (n + 1)) := []
  for k in List.range coord.length do
    let path := (coord.take k).map Height.ofNat
    let h := coord.getD k 0
    -- contractions of `i … i+len-1` with `2i < h < 2(i+len)`
    if let some size := sliceSize P.sig n t path then
      for i in List.range size do
        for len in List.range (size + 1 - i) do
          if len < 2 ∨ ¬ (2 * i < h ∧ h < 2 * (i + len)) then continue
          if let .ok d := contractStep P c path i len then
            out := out ++ [(contractLine path i len, d)]
    -- expansions at the next two coordinates, below a singular path
    if k + 2 ≤ coord.length ∧ path.all (· matches .singular _) then
      let pt := (Height.ofNat h, Height.ofNat (coord.getD (k + 1) 0))
      for fw in [true, false] do
        let ws := expandChecked P t path pt fw
        for j in List.range ws.length do
          let some w := ws[j]? | continue
          if let .ok d := extendChecked P c ⟨Rew.id n, w⟩ then
            out := out ++ [(expandLine path pt fw (if ws.length > 1 then some (j + 1) else none), d)]
  return out

end Diagram.Internal.Moves
