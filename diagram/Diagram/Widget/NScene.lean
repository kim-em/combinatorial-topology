module

public import Diagram.Internal.Explode
public import Diagram.Internal.Build
public import Diagram.Internal.Cell
public import Lean.Data.Json.FromToJson.Basic
public import Std.Data.HashMap.Basic

/-!
# The n-dimensional scene contract `diagram.nscene` v1 (M3)

The slice explorer, the movie view and the 3D view (PLAN §9.2 items 2–3) read an internal
`n`-diagram (a `Diagram.Core.Diag n` over a checked presentation) through *slices*.  This file
holds the pure part: slicing a code along a path of heights, the axis metadata of each level,
and the scene document built from the explosion (`Diagram.Internal.points`/`edges`) of the
slice that is shown.  It is separate from the 2D conventional scene `diagram.scene` v2
(`Diagram.Widget.Scene`), which it does not touch.

**Slices are actual slices.**  `sliceAt sig d path` takes the slice at interleaved height
`path[0]` of the outermost axis (`Rᵢ ↦ 2i`, `Sᵢ ↦ 2i+1`, as `Height.toNat`), then the slice
at `path[1]` of that, and so on, using `Diag.slices` — the same function the checker uses.  No
slice is ever interpolated: the client only shows what this computes, and decorative
transitions between frames are labelled as such in the client.

## Schema `diagram.nscene`, version 1

```text
NScene  := { schema: "diagram.nscene", version: 1, title, dim: Nat, gens: [NGen],
             path: [Nat], axes: [NAxis], slice?: NSlice, error?: String }
NGen    := { id, name, dim }                 -- generator `id` of the presentation
NAxis   := { depth, dim, heights, events: [Nat], eventLabels: [String], eventsChecked: [Bool],
             locked?: Nat }
NSlice  := { dim, points: [NPoint], edges: [NEdge], truncated: Bool }
NPoint  := { coord: [Nat], gen: Nat, dim: Nat, ori: "+" | "-" | "0", occ: [Nat] }
NEdge   := { src: Nat, tgt: Nat, ident: Bool, port?: String }
```

* `dim` is the dimension of the whole diagram, `path` the locked coordinates (interleaved
  heights, outermost first) and `slice` the explosion of `sliceAt sig d path`, which has
  dimension `dim - path.length`.
* `axes[k]` (`k ≤ path.length`, `k < dim`) is the outermost axis of `sliceAt sig d (path.take k)`:
  its number of heights `2·size + 1`, the singular heights whose cospan is not the identity
  (`events`, with the names of the generators met at that height in `eventLabels`), and the
  locked height `path[k]` if `k < path.length`.  The last entry is the free axis of the slice.
* A point's `coord` is its coordinate in the slice (`Height.toNat`, outermost first); its
  occurrence `occ = path ++ coord` is its coordinate in the whole diagram, the reference the
  client sends back.  `gen`/`dim`/`ori` are its `Cell0`.
* Edges are the incidences of the explosion (`src → tgt` point indices): identity components
  (`ident`) and labelled incidences, whose frame label is rendered in `port` (the boundary
  path and the class of coordinates, Conventions §8).  Edge order is the explosion's.
* `truncated` is set, and `points`/`edges` are empty, when the slice has more points than the
  budget (`maxPoints`): the client then asks for a deeper slice.
-/

@[expose] public section

namespace Diagram.Widget

open Lean Diagram.Core Diagram.Internal

/-- Name of the n-dimensional scene schema. -/
def nsceneSchema : String := "diagram.nscene"

/-- Version of the n-dimensional scene schema. -/
def nsceneVersion : Nat := 1

/-- Point budget of one slice geometry. -/
def maxPoints : Nat := 20000

/-! ## Slicing -/

/-- The slice at interleaved height `h` of the outermost axis. -/
def sliceOnce (sig : Signature) : (Σ n, Diag n) → Nat → Except String (Σ n, Diag n)
  | ⟨0, _⟩, _ => .error "a 0-diagram has no slices"
  | ⟨n + 1, d⟩, h =>
    match d.slices sig with
    | .error _ => .error "the diagram is not well formed: its slices do not exist"
    | .ok sl =>
      match sl[h]? with
      | some e => .ok ⟨n, e⟩
      | none => .error s!"height {h} is out of range: this axis has {sl.length} heights"

/-- The slice along a path of interleaved heights, outermost first. -/
def sliceAt (sig : Signature) (d : Σ n, Diag n) : List Nat → Except String (Σ n, Diag n)
  | [] => .ok d
  | h :: hs => do sliceAt sig (← sliceOnce sig d h) hs

/-- A walk has `2k + 1` slices. -/
theorem slicesAux_length {D R : Type} (o : LevelOps D R) {r : D} {cs : List (Cospan R)}
    {sl : List D} (h : slicesAux o r cs = .ok sl) : sl.length = 2 * cs.length + 1 := by
  induction cs generalizing r sl with
  | nil => simp [slicesAux] at h; subst h; rfl
  | cons c cs ih =>
    simp only [slicesAux] at h
    obtain ⟨s, -, h⟩ := bind_ok.mp h
    obtain ⟨r', -, h⟩ := bind_ok.mp h
    obtain ⟨t, ht, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [ih ht]
    omega

/-- The first slice of a walk is its start. -/
theorem slicesAux_head? {D R : Type} (o : LevelOps D R) {r : D} {cs : List (Cospan R)}
    {sl : List D} (h : slicesAux o r cs = .ok sl) : sl[0]? = some r := by
  cases cs with
  | nil => simp [slicesAux] at h; subst h; rfl
  | cons c cs =>
    simp only [slicesAux] at h
    obtain ⟨s, -, h⟩ := bind_ok.mp h
    obtain ⟨r', -, h⟩ := bind_ok.mp h
    obtain ⟨t, -, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl

/-- **The bottom slice is the source boundary.** -/
theorem sliceOnce_zero {sig : Signature} {n : Nat} {d : Diag (n + 1)} {sl : List (Diag n)}
    (h : d.slices sig = .ok sl) : sliceOnce sig ⟨n + 1, d⟩ 0 = .ok ⟨n, d.src⟩ := by
  have := slicesAux_head? _ h
  simp only [sliceOnce, h, this]
  rfl

/-- **The top slice (height `2 · size`) is the target boundary.** -/
theorem sliceOnce_top {sig : Signature} {n : Nat} {d : Diag (n + 1)} {t : Diag n}
    (h : d.tgt sig = .ok t) : sliceOnce sig ⟨n + 1, d⟩ (2 * d.size) = .ok ⟨n, t⟩ := by
  simp only [Diag.tgt] at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  have hlen := slicesAux_length _ hsl
  have hlast : sl.getLast? = some t := by
    revert h; cases sl.getLast? <;> simp [raise, pure, Except.pure]
  rw [List.getLast?_eq_getElem?, hlen] at hlast
  simp only [sliceOnce, hsl]
  simp only [Diag.size] at hlast ⊢
  simp only [Nat.add_sub_cancel] at hlast
  rw [hlast]

/-- **The bottom slice of a checked cell is its source.** -/
theorem _root_.Diagram.Internal.Cell.sliceOnce_bottom {P : CheckedPres} {n : Nat} {s t : Diag n} (c : Cell P (n + 1) s t) :
    sliceOnce P.sig ⟨n + 1, c.code⟩ 0 = .ok ⟨n, s⟩ := by
  have hb := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hs, ht⟩ := hb
  simp only [Diag.tgt] at ht
  obtain ⟨sl, hsl, -⟩ := bind_ok.mp ht
  rw [sliceOnce_zero hsl, hs]

/-- **The top slice of a checked cell is its target.** -/
theorem _root_.Diagram.Internal.Cell.sliceOnce_top {P : CheckedPres} {n : Nat} {s t : Diag n} (c : Cell P (n + 1) s t) :
    sliceOnce P.sig ⟨n + 1, c.code⟩ (2 * c.code.size) = .ok ⟨n, t⟩ := by
  have hb := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact Diagram.Widget.sliceOnce_top hb.2

/-- Number of heights of the outermost axis (`0` for a point). -/
def heightsOf : (Σ n, Diag n) → Nat
  | ⟨0, _⟩ => 0
  | ⟨_ + 1, d⟩ => 2 * d.size + 1

/-- The singular heights (interleaved) of the outermost axis whose cospan is not the identity. -/
def eventsOf : (Σ n, Diag n) → List Nat
  | ⟨0, _⟩ => []
  | ⟨n + 1, d⟩ =>
    let cs := (show DiagN (Diag n) (Rew n) from d).cospans
    (List.range cs.length).filterMap fun i =>
      match cs[i]? with
      | some c => if c.fwd = Rew.id n ∧ c.bwd = Rew.id n then none else some (2 * i + 1)
      | none => none

/-- The event at singular height `2i+1` of the outermost axis, as a diagram of height one: its
cospan over the regular slice below it. -/
def eventAt (sig : Signature) : (Σ n, Diag n) → Nat → Except String (Σ n, Diag n)
  | ⟨0, _⟩, _ => .error "a 0-diagram has no events"
  | ⟨n + 1, d⟩, i => do
    let r ← sliceOnce sig ⟨n + 1, d⟩ (2 * i)
    match asDim n r, (show DiagN (Diag n) (Rew n) from d).cospans[i]? with
    | some r, some c => pure ⟨n + 1, Diag.mk r [c]⟩
    | _, _ => .error s!"no cospan {i}"

/-- Does the event at singular height `2i+1` check, with the slices around it as its boundary
and singular slice?  (The event-adjacent frames of a movie are the event's combinatorial
boundaries, PLAN §9.2 item 3.) -/
def eventChecks (sig : Signature) (d : Σ n, Diag n) (i : Nat) : Bool :=
  match d, eventAt sig d i with
  | ⟨n + 1, _⟩, .ok e =>
    match asDim (n + 1) e, sliceOnce sig d (2 * i), sliceOnce sig d (2 * i + 1),
        sliceOnce sig d (2 * i + 2) with
    | some e, .ok ⟨_, a⟩, .ok ⟨_, _⟩, .ok ⟨_, b⟩ =>
      isOk (e.check sig) &&
        (match asDim n ⟨_, a⟩, asDim n ⟨_, b⟩, e.tgt sig with
         | some a, some b, .ok t => decide (e.src = a) && decide (t = b)
         | _, _, _ => false) &&
        (match sliceOnce sig ⟨n + 1, e⟩ 1, sliceOnce sig d (2 * i + 1) with
         | .ok ⟨_, x⟩, .ok ⟨_, y⟩ =>
           match asDim n ⟨_, x⟩, asDim n ⟨_, y⟩ with
           | some x, some y => decide (x = y)
           | _, _ => false
         | _, _ => false)
    | _, _, _, _ => false
  | _, _ => false

/-! ## Scene document -/

/-- A generator of the presentation. -/
structure NGen where
  id : Nat
  name : String
  dim : Nat
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- One axis of the navigator. -/
structure NAxis where
  /-- `0` is the outermost axis of the whole diagram. -/
  depth : Nat
  /-- The dimension of the diagram this axis is the outermost axis of. -/
  dim : Nat
  heights : Nat
  events : Array Nat
  eventLabels : Array String
  /-- For each event: it checks as a diagram of height one whose source, singular slice and
  target are the slices below, at and above it (`eventChecks`). -/
  eventsChecked : Array Bool := #[]
  locked? : Option Nat := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- A point of a slice's explosion. -/
structure NPoint where
  coord : Array Nat
  gen : Nat
  dim : Nat
  ori : String
  occ : Array Nat
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- An incidence of a slice's explosion, between point indices. -/
structure NEdge where
  src : Nat
  tgt : Nat
  ident : Bool
  port? : Option String := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The geometry of the slice that is shown. -/
structure NSlice where
  dim : Nat
  points : Array NPoint := #[]
  edges : Array NEdge := #[]
  truncated : Bool := false
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The scene document. -/
structure NScene where
  schema : String := nsceneSchema
  version : Nat := nsceneVersion
  title : String
  dim : Nat
  gens : Array NGen
  path : Array Nat
  axes : Array NAxis := #[]
  slice? : Option NSlice := none
  error? : Option String := none
  deriving ToJson, FromJson, Inhabited, Repr

/-- `+`, `-` or `0`. -/
def oriString : Orientation → String
  | .pos => "+"
  | .neg => "-"
  | .zero => "0"

/-- `s` or `t`. -/
def bdryString : Boundary → String
  | .source => "s"
  | .target => "t"

/-- A frame label, as text: `s⁰[R0 S1, …]` (boundary, depth, coordinate class). -/
def portString (l : FrameLabel) : String :=
  let h : Height → String
    | .regular i => s!"R{i}"
    | .singular i => s!"S{i}"
  let cls := ", ".intercalate (l.coords.map fun c => " ".intercalate (c.map h))
  s!"{bdryString l.path.boundary}{l.path.depth}[{cls}]"

/-- Names of the generators met at the points of a diagram (deduplicated, in order). -/
def genNamesOf (names : Nat → String) (pts : List Pt) : List String :=
  (pts.map fun p => names p.cell.gen.id).foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []

/-- The names of the top-dimensional generators met in each event slice of the outer axis. -/
def eventLabelsOf (sig : Signature) (names : Nat → String) (dims : Nat → Nat)
    (d : Σ n, Diag n) (evs : List Nat) : List String :=
  evs.map fun h =>
    match sliceOnce sig d h with
    | .error e => e
    | .ok ⟨m, e⟩ =>
      match points sig m e with
      | .error _ => "?"
      | .ok pts =>
        let top := pts.foldl (fun k p => max k (dims p.cell.gen.id)) 0
        ", ".intercalate (genNamesOf names (pts.filter fun p => dims p.cell.gen.id == top))

/-- A short description of a code by its events: `a ; b` for a composite of two events,
`id (t)` for an identity on `t`. -/
def describeN (sig : Signature) (names : Nat → String) (dims : Nat → Nat) :
    (n : Nat) → Diag n → String
  | 0, c => names (show Cell0 from c).gen.id
  | n + 1, d =>
    let evs := eventsOf ⟨n + 1, d⟩
    if evs.isEmpty then
      let s := describeN sig names dims n d.src
      if n = 0 then s!"id {s}" else s!"id ({s})"
    else " ; ".intercalate (eventLabelsOf sig names dims ⟨n + 1, d⟩ evs)

/-- The navigator axes along a path: one per locked height, then the free axis. -/
def axesAlong (sig : Signature) (names : Nat → String) (dims : Nat → Nat) :
    Nat → (Σ n, Diag n) → List Nat → Except String (List NAxis)
  | k, d, path => do
    let evs := eventsOf d
    let ax : NAxis := { depth := k, dim := d.1, heights := heightsOf d, events := evs.toArray,
                        eventLabels := (eventLabelsOf sig names dims d evs).toArray,
                        eventsChecked := (evs.map fun h => eventChecks sig d (h / 2)).toArray,
                        locked? := path.head? }
    match path with
    | [] => pure (if d.1 = 0 then [] else [ax])
    | h :: hs => do
      let e ← sliceOnce sig d h
      pure (ax :: (← axesAlong sig names dims (k + 1) e hs))

/-- The explosion of a slice as indexed buffers: points, then edges between point indices. -/
def sliceGeom (sig : Signature) (dims : Nat → Nat) (path : List Nat) (d : Σ n, Diag n) :
    Except String NSlice := do
  let pts ← (points sig d.1 d.2).mapError fun _ => "the slice has no explosion"
  if pts.length > maxPoints then return { dim := d.1, truncated := true }
  let es ← (edges sig d.1 d.2).mapError fun _ => "the slice has no explosion"
  let coordOf (c : List Height) : Array Nat := (c.map Height.toNat).toArray
  let idx : Std.HashMap (Array Nat) Nat := Id.run do
    let mut m : Std.HashMap (Array Nat) Nat := {}
    let mut i := 0
    for p in pts do
      m := m.insert (coordOf p.coord) i
      i := i + 1
    return m
  let npts : Array NPoint := pts.toArray.map fun p =>
    { coord := coordOf p.coord, gen := p.cell.gen.id, dim := dims p.cell.gen.id,
      ori := oriString p.cell.ori, occ := path.toArray ++ coordOf p.coord }
  let mut nes : Array NEdge := #[]
  for e in es do
    let some s := idx[coordOf e.src]? | throw "an edge leaves the explosion"
    let some t := idx[coordOf e.tgt]? | throw "an edge leaves the explosion"
    nes := nes.push <| match e.rew with
      | .id => { src := s, tgt := t, ident := true }
      | .step _ _ l => { src := s, tgt := t, ident := false, port? := l.map portString }
  return { dim := d.1, points := npts, edges := nes }

/-- The scene of the slice of `d` at `path`.  `maxDim` bounds the dimension of a slice whose
geometry is sent (deeper slices are asked for by locking more coordinates). -/
def nsceneAt (sig : Signature) (title : String) (gens : Array NGen) (d : Σ n, Diag n)
    (path : List Nat) (maxDim : Nat := 3) : NScene :=
  let names (i : Nat) : String := (gens[i]?.map (·.name)).getD s!"#{i}"
  let dims (i : Nat) : Nat := (gens[i]?.map (·.dim)).getD 0
  let base : NScene := { title, dim := d.1, gens, path := path.toArray }
  if path.length > d.1 then { base with error? := some s!"the path is longer than the dimension {d.1}" }
  else
    match axesAlong sig names dims 0 d path, sliceAt sig d path with
    | .ok axes, .ok s =>
      if s.1 > maxDim then { base with axes := axes.toArray }
      else
        match sliceGeom sig dims path s with
        | .ok g => { base with axes := axes.toArray, slice? := some g }
        | .error e => { base with axes := axes.toArray, error? := some e }
    | .error e, _ | _, .error e => { base with error? := some e }

end Diagram.Widget
