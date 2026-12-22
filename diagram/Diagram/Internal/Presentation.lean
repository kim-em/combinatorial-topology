module

public import Diagram.Internal.Explode

/-!
# Diagram.Internal.Presentation — finite presentations stratified by dimension (PLAN §7.1 K1)

A `Presentation` is a dependency-ordered list of generator declarations.  Generator `i`
has the stable numeric name `i` (its `Gen.id`), a display name, and either no boundary
(dimension 0) or two `n`-diagrams `src`, `tgt` (dimension `n + 1`) written over the
generators *before* it.  `Presentation.compile` checks, generator by generator:

1. (display names are checked fresh by the elaborator, `Spec.elaborate`; the kernel-checked
   `compile` never compares strings, which do not reduce well in the kernel);
2. every point of both boundaries is a previously declared *cell* of dimension `≤ n`
   (relations are not usable in diagrams);
3. both boundaries are well formed (`Diag.check`) in the **lower** signature, the one built
   from the earlier generators only;
4. globularity for `n ≥ 1`: `∂⁻ src = ∂⁻ tgt` and `∂⁺ src = ∂⁺ tgt` (structural equality);
5. for a cell (not a relation): the ports and the label-composition rows of the new generator
   are **computed from its boundaries** (no hand-written table), the *atomic double cone*
   `genDiag` is built, it checks in the extended signature, its source and target are
   `src`/`tgt`, and its distinguished point — coordinate `[S0, …, S0]` — is the generator
   with positive orientation, its only occurrence.

The result is a K0 `Signature` and one code per cell.

## The canonical label class

A frame label on an incidence `a → g` names the stratum of `g`'s closed boundary that `a`
sits in.  K1 fixes the canonical form as follows (this is the convention every computed port
and table row uses, and K0's exact label comparison relies on it):

* **Boundary normalisation.** A coordinate `c` of `∂_b g` is first moved to the deepest
  iterated boundary containing it: if some entry of `c` is the first regular height `R0`
  (resp. the last, `Rₖ`) of the zigzag at that position, the point lies in the iterated
  source (resp. target) boundary `∂^(d+1)` of depth `d` = position, and we continue with the
  rest of the coordinate inside that boundary diagram.  On a length-0 zigzag `R0 = Rₖ` and
  the **source** wins.  The result is a *node*: a boundary path and a coordinate free of
  boundary heights.  Nodes of `∂⁻ g` and `∂⁺ g` that lie in their common boundary coincide.
* **Strata.** Two nodes are in the same stratum if they are joined by identity components
  of the explosions of `∂⁻ g` or `∂⁺ g` (a wire running through time, a region, …).
* **Label.** The label of a point is its stratum, presented by the **shallowest** boundary
  path occurring in it (order: depth, then source before target) and the strictly sorted
  (`Height.lexLt`) list of all its coordinates in that boundary.

No further collapse identification is made (that is K3).  If the computed composition
table is not a function — two incidences with the same key composing to different strata —
the generator is rejected with `labelConflict` (an unsupported boundary, never a silent
choice).
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

/-! ## Declarations -/

/-- The boundary of a positive-dimensional generator: two `n`-diagrams. -/
structure BdryPair where
  n : Nat
  src : Diag n
  tgt : Diag n

/-- A generating cell or a relation (an equation of a truncated presentation, PLAN §7.1:
"distinguish equations in a truncated presentation from nontrivial higher cells").
A relation is checked like a cell but adds no generator to the signature. -/
inductive GenKind where
  | cell
  | relation
  deriving DecidableEq, Repr, Inhabited

/-- One generator declaration.  `invertible` (decision 13) marks a positive-dimensional cell
whose inverse and cancellation bubbles may be used; `compileDecl` copies it into the
`GenEntry`.  It is ignored for 0-cells and relations (the elaborator rejects it there). -/
structure GenDecl where
  name : String
  kind : GenKind := .cell
  bdry : Option BdryPair := none
  invertible : Bool := false

/-- Dimension of a declaration. -/
def GenDecl.dim (g : GenDecl) : Nat :=
  match g.bdry with
  | none => 0
  | some b => b.n + 1

/-- A finite presentation: generator `i` of `gens` has `Gen.id = i`. -/
structure Presentation where
  gens : List GenDecl

/-! ## Errors -/

/-- Why a declaration was rejected. -/
inductive PresErrorKind where
  | duplicateName
  /-- A boundary uses something that is not an earlier cell of dimension `≤ n`. -/
  | boundaryGenerator (g : Gen)
  /-- A boundary is ill formed in the lower signature. -/
  | boundary (which : Boundary) (e : CoreError)
  /-- Source and target boundaries are not parallel: their `which`-boundaries differ. -/
  | nonGlobular (which : Boundary)
  /-- The computed label table is not a function. -/
  | labelConflict (r₁ r₂ : LabelRule)
  /-- One port class carries two different generators. -/
  | portConflict (l : FrameLabel) (g₁ g₂ : Gen)
  /-- The atomic double cone fails to check (should not happen for a supported boundary). -/
  | cone (e : CoreError)
  /-- The atomic double cone has the wrong boundary. -/
  | coneBoundary (which : Boundary)
  /-- The distinguished point is not the generator, or the generator occurs twice. -/
  | center
  /-- An internal computation (explosion, normalisation) failed. -/
  | internal (e : CoreError)
  deriving DecidableEq, Repr

/-- A rejected declaration: its numeric id, its name and the reason. -/
structure PresError where
  id : Nat
  name : String
  kind : PresErrorKind
  deriving DecidableEq, Repr

/-- The error code of `docs/Conventions.md` §9. -/
def PresErrorKind.code : PresErrorKind → String
  | .duplicateName => "decode/duplicate-name"
  | .boundaryGenerator _ => "type/dimension"
  | .boundary _ _ => "shape/commute"
  | .nonGlobular _ => "type/parallel"
  | .labelConflict _ _ => "type/frame"
  | .portConflict _ _ _ => "type/frame"
  | .cone _ => "shape/commute"
  | .coneBoundary _ => "type/parallel"
  | .center => "type/port"
  | .internal _ => "shape/commute"

/-! ## Boundary normalisation and strata -/

/-- A node of the closed boundary of a generator: an iterated boundary and a coordinate in
it containing no boundary regular height. -/
abbrev Node := BoundaryPath × List Height

section

variable (sig : Signature)

/-- Normalise a coordinate of `d`, listing **all** normal forms.  `d` is the boundary
`∂^(depth+1)_b` itself (`extra = 0`) or a slice nested `extra` levels inside it.  On a
length-0 zigzag the single regular height is both the source and the target, so both
branches are listed; the first element is the source-preferring normal form.  See the
module docstring. -/
def bnorm : (n : Nat) → Diag n → Boundary → Nat → Nat → List Height → Except CoreError (List Node)
  | 0, _, b, depth, _, c => pure [(⟨b, depth⟩, c)]
  | _ + 1, _, _, _, _, [] => raise 0 .decode
  | n + 1, d, b, depth, extra, h :: c => do
    let d' : DiagN (Diag n) (Rew n) := d
    let k := d'.cospans.length
    let toSrc := fun (_ : Unit) => bnorm n d'.source .source (depth + extra + 1) 0 c
    let toTgt := fun (_ : Unit) => do bnorm n (← Diag.tgt sig d) .target (depth + extra + 1) 0 c
    if h = .regular 0 then
      if k = 0 then pure ((← toSrc ()) ++ (← toTgt ())) else toSrc ()
    else if h = .regular k then toTgt ()
    else do
      if !h.valid k then raise (n + 1) (.address h.toNat (2 * k + 1))
      let x ← nthE (n + 1) (← Diag.slices sig d) h.toNat
      let ns ← bnorm n x b depth (extra + 1) c
      pure (ns.map fun (p, c') => if p = ⟨b, depth⟩ then (p, h :: c') else (p, c'))

/-- Merge the classes of two nodes. -/
def mergeClasses (cls : List (List Node)) (u v : Node) : List (List Node) :=
  let cu := (cls.find? (·.contains u)).getD [u]
  if cu.contains v then cls
  else
    let cv := (cls.find? (·.contains v)).getD [v]
    (cu ++ cv) :: cls.filter (fun c => !c.contains u && !c.contains v)

/-- Order key of a boundary path: depth first, source before target. -/
def pathKey (p : BoundaryPath) : Nat :=
  2 * p.depth + match p.boundary with | .source => 0 | .target => 1

/-- Insert into a strictly `lexLt`-sorted list, dropping duplicates. -/
def insertSorted (c : List Height) : List (List Height) → List (List Height)
  | [] => [c]
  | a :: as =>
    if Height.lexLt c a then c :: a :: as
    else if c = a then a :: as
    else a :: insertSorted c as

/-- The shallowest path of a non-empty class. -/
def minPath : List Node → BoundaryPath → BoundaryPath
  | [], p => p
  | (q, _) :: ns, p => minPath ns (if pathKey q < pathKey p then q else p)

/-- The canonical label of a class. -/
def classLabel (cl : List Node) : FrameLabel :=
  let p := match cl with
    | [] => ⟨.source, 0⟩
    | (q, _) :: ns => minPath ns q
  ⟨p, (cl.filter (·.1 == p)).foldr (fun n acc => insertSorted n.2 acc) []⟩

end

/-! ## The atomic double cone -/

section Cone

variable (g : Gen) (lab : List Height → Except CoreError FrameLabel)

/-- Cones over the regular (`reg = true`) or singular slices, from interleaved position `p`;
`co` builds the cone over one lower diagram at a prefix. -/
def coneSlices {D R : Type} (co : D → List Height → Except CoreError R) :
    List D → List Height → Nat → Bool → Except CoreError (List R)
  | [], _, _, _ => pure []
  | x :: xs, pre, p, reg => do
    let rest ← coneSlices co xs pre (p + 1) reg
    if (p % 2 == 0) == reg then
      let r ← co x (pre ++ [Height.ofNat p])
      pure (r :: rest)
    else pure rest

/-- The cone of rewrites contracting an `n`-diagram onto the point `g`.  `pre` is the
coordinate prefix of `x` inside the boundary of `g`; `lab` gives the canonical label of a
full coordinate.  At a successor: one cone at index `0` consuming all cospans, whose target
cospan is the cone over the source and target of `x`, and whose witnesses are the cones over
all slices (homotopy-rs `Rewrite::cone_over_generator`, with K1's canonical labels). -/
def coneOver (sig : Signature) : (n : Nat) → Diag n → List Height → Except CoreError (Rew n)
  | 0, x, pre => do
    let l ← lab pre
    pure (Rew0.step x ⟨g, .pos⟩ (some l))
  | n + 1, x, pre => do
    let x' : DiagN (Diag n) (Rew n) := x
    let k := x'.cospans.length
    let sl ← slicesAux (ops sig n) x'.source x'.cospans
    let last ← match sl.getLast? with
      | some t => pure t
      | none => raise (n + 1) .decode
    let tf ← coneOver sig n x'.source (pre ++ [.regular 0])
    let tb ← coneOver sig n last (pre ++ [.regular k])
    let regs ← coneSlices (coneOver sig n) sl pre 0 true
    let sings ← coneSlices (coneOver sig n) sl pre 0 false
    let body : ConeBody (Rew n) := { source := x'.cospans, target := ⟨tf, tb⟩, reg := regs, sing := sings }
    pure (Rew.mk [⟨0, body⟩])

end Cone

/-! ## Compilation -/

/-- The result of compiling a presentation. -/
structure Compiled where
  /-- The K0 signature: entries and computed label rows of all cells. -/
  sig : Signature
  /-- The atomic double cone of each declaration (`none` for relations), by id. -/
  diags : List (Option (Σ n, Diag n))

/-- Rows from step edges: `u → v` labelled `l` with `v ↦ λv`, `u ↦ λu` gives
`(l, gen v, λv, g) ↦ λu`. -/
def rowsOf (g : Gen) (lab : List Height → Except CoreError FrameLabel) :
    List Edge → Except CoreError (List LabelRule)
  | [] => pure []
  | e :: es => do
    let rest ← rowsOf g lab es
    match e.rew with
    | .id => pure rest
    | .step _ b l => do
      let lu ← lab e.src
      let lv ← lab e.tgt
      pure (⟨l, b.gen, some lv, g, some lu⟩ :: rest)

/-- Add rows to a table, rejecting a conflicting row. -/
def addRows : List LabelRule → List LabelRule → Except PresErrorKind (List LabelRule)
  | acc, [] => pure acc
  | acc, r :: rs =>
    match acc.find? (fun r' => r'.first == r.first && r'.mid == r.mid && r'.second == r.second &&
        r'.tgt == r.tgt) with
    | some r' => if r'.result == r.result then addRows acc rs else .error (.labelConflict r' r)
    | none => addRows (acc ++ [r]) rs

/-- Is every point an existing cell of dimension `≤ n`? Returns the first offender. -/
def badPoint? (sig : Signature) (n : Nat) : List Pt → Option Gen
  | [] => none
  | p :: ps =>
    if p.cell.gen.dim ≤ n && (sig.find? p.cell.gen).isSome then badPoint? sig n ps
    else some p.cell.gen

/-- Lift a core error into a presentation error. -/
def liftE {α : Type} (k : CoreError → PresErrorKind) : Except CoreError α → Except PresErrorKind α
  | .ok a => .ok a
  | .error e => .error (k e)

/-- The coordinate vector `[S0, …, S0]` of length `n`. -/
def center (n : Nat) : List Height := List.replicate n (.singular 0)

/-- Label table of a boundary pair: `(boundary, coordinate) ↦ label`. -/
abbrev LabTable := List ((Boundary × List Height) × FrameLabel)

/-- Look up a label. -/
def LabTable.get (t : LabTable) (b : Boundary) (c : List Height) : Except CoreError FrameLabel :=
  match t.find? (·.1 == (b, c)) with
  | some e => pure e.2
  | none => raise 0 (.address 0 0)

/-- Compute the label table of the boundary `(s, t)` of a generator. -/
def labTable (sig : Signature) (n : Nat) (s t : Diag n) : Except CoreError LabTable := do
  let ps ← points sig n s
  let pt ← points sig n t
  let es ← edges sig n s
  let et ← edges sig n t
  let node := fun (b : Boundary) (c : List Height) =>
    bnorm sig n (match b with | .source => s | .target => t) b 0 0 c
  let nodesS ← ps.mapM fun p => do pure ((Boundary.source, p.coord), ← node .source p.coord)
  let nodesT ← pt.mapM fun p => do pure ((Boundary.target, p.coord), ← node .target p.coord)
  let allN := nodesS ++ nodesT
  let all := allN.map fun (k, ns) => (k, ns.headD (⟨.source, 0⟩, []))
  -- the alternative normal forms of a point on a length-0 zigzag are the same stratum
  let altPairs := allN.flatMap fun (_, ns) => match ns with
    | [] => []
    | u :: vs => vs.map (u, ·)
  let look := fun (b : Boundary) (c : List Height) =>
    match all.find? (·.1 == (b, c)) with
    | some e => pure e.2
    | none => raise 0 (.address 0 0)
  let idPairs ← ((es.filter (·.rew == .id)).map (fun e => (Boundary.source, e)) ++
      (et.filter (·.rew == .id)).map (fun e => (Boundary.target, e))).mapM fun (b, e) => do
    pure (← look b e.src, ← look b e.tgt)
  let cls0 : List (List Node) := []
  let cls := (altPairs ++ idPairs).foldl (fun cls (u, v) => mergeClasses cls u v) cls0
  pure (all.map fun (k, nd) => (k, classLabel ((cls.find? (·.contains nd)).getD [nd])))

/-- Typed ports from `(label, generator at the point)` pairs: deduplicated, rejecting a label
that carries two generators. -/
def typedPorts : List (FrameLabel × Gen) → Except PresErrorKind (List (FrameLabel × Gen))
  | [] => pure []
  | (l, g) :: ls => do
    let r ← typedPorts ls
    match r.find? (·.1 == l) with
    | some (_, g') => if g' = g then pure r else .error (.portConflict l g g')
    | none => pure ((l, g) :: r)

/-- The generator at a coordinate of the boundary pair `(s, t)`. -/
def cellAt (ps pt : List Pt) (b : Boundary) (c : List Height) : Except PresErrorKind Gen :=
  match (match b with | .source => ps | .target => pt).find? (fun (p : Pt) => p.coord == c) with
  | some p => pure p.cell.gen
  | none => .error (.internal { kind := .address 0 0, dim := 0 })

/-- The label rows of cancellation steps (decision 13), for a new cell `g` with typed `ports`.
A cancellation step `x → ⟨x.gen, zero⟩` of an invertible generator is unlabelled and keeps the
label of the incidence it is composed with: for each port `l` of `g`, `x → g` labelled `l`
followed by `g → g⁰` is labelled `l` (if `g` is invertible), and `h → h⁰` followed by `h⁰ → g`
labelled `l` is labelled `l` (if the generator `h` at port `l` is invertible), and two
cancellation steps of `g` compose to one (if `g` is invertible).  No rows for a directed
signature. -/
def cancelRows (sig : Signature) (g : Gen) (ports : List (FrameLabel × Gen)) (inv : Bool) :
    List LabelRule :=
  (if inv then ports.map (fun (l, _) => ⟨some l, g, none, g, some l⟩) ++ [⟨none, g, none, g, none⟩]
    else []) ++
    (ports.filter fun (_, h) => isInvertible sig h).map fun (l, h) => ⟨none, h, some l, g, some l⟩

/-- Compile one positive-dimensional cell: entry, rows and atomic double cone.  `inv` is
the declaration's invertibility flag, copied into the entry. -/
def compileCell (sig : Signature) (g : Gen) (n : Nat) (s t : Diag n) (inv : Bool) :
    Except PresErrorKind (GenEntry × List LabelRule × Diag (n + 1)) := do
  let tbl ← liftE .internal (labTable sig n s t)
  let ps ← liftE .internal (points sig n s)
  let pt ← liftE .internal (points sig n t)
  let ports ← typedPorts (← tbl.mapM fun ((b, c), l) => do pure (l, ← cellAt ps pt b c))
  let es ← liftE .internal (edges sig n s)
  let et ← liftE .internal (edges sig n t)
  let rs ← liftE .internal (rowsOf g (tbl.get .source) es)
  let rt ← liftE .internal (rowsOf g (tbl.get .target) et)
  let rows ← addRows [] (rs ++ rt ++ cancelRows sig g ports inv)
  let entry : GenEntry := { gen := g, ports, invertible := inv }
  let sig' : Signature := { gens := sig.gens ++ [entry], rules := sig.rules ++ rows }
  let fwd ← liftE .internal (coneOver g (tbl.get .source) sig n s [])
  let bwd ← liftE .internal (coneOver g (tbl.get .target) sig n t [])
  let d : Diag (n + 1) := Diag.mk s [⟨fwd, bwd⟩]
  liftE .cone (d.check sig')
  if d.src ≠ s then .error (.coneBoundary .source)
  match d.tgt sig' with
  | .ok t' => if t' ≠ t then .error (.coneBoundary .target)
  | .error e => .error (.cone e)
  let pts ← liftE .internal (points sig' (n + 1) d)
  match pts.filter (·.cell.gen == g) with
  | [p] => if p.coord = center (n + 1) ∧ p.cell.ori = .pos then pure () else .error .center
  | _ => .error .center
  pure (entry, rows, d)

/-- Globularity of a boundary pair (vacuous for points). -/
def globular (sig : Signature) : (n : Nat) → Diag n → Diag n → Except PresErrorKind Unit
  | 0, _, _ => pure ()
  | _ + 1, s, t => do
    if s.src ≠ t.src then .error (.nonGlobular .source)
    match s.tgt sig, t.tgt sig with
    | .ok a, .ok b => if a ≠ b then .error (.nonGlobular .target)
    | .error e, _ => .error (.boundary .source e)
    | _, .error e => .error (.boundary .target e)

/-- Compile one declaration against the signature of the earlier ones. -/
def compileDecl (sig : Signature) (i : Nat) (decl : GenDecl) :
    Except PresErrorKind (Signature × Option (Σ n, Diag n)) := do
  match decl.bdry with
  | none =>
    let g : Gen := ⟨i, 0⟩
    let sig' := match decl.kind with
      | .cell => { sig with gens := sig.gens ++ [{ gen := g }] }
      | .relation => sig
    pure (sig', match decl.kind with
      | .cell => some ⟨0, Diag.point ⟨g, .pos⟩⟩
      | .relation => none)
  | some ⟨n, s, t⟩ =>
    let g : Gen := ⟨i, n + 1⟩
    let ps ← liftE .internal (points sig n s)
    let pt ← liftE .internal (points sig n t)
    match badPoint? sig n (ps ++ pt) with
    | some b => .error (.boundaryGenerator b)
    | none => pure ()
    liftE (.boundary .source) (s.check sig)
    liftE (.boundary .target) (t.check sig)
    globular sig n s t
    match decl.kind with
    | .relation => pure (sig, none)
    | .cell =>
      let (entry, rows, d) ← compileCell sig g n s t decl.invertible
      pure ({ gens := sig.gens ++ [entry], rules := sig.rules ++ rows }, some ⟨n + 1, d⟩)

/-- Compile all declarations, in order. -/
def compileAux (sig : Signature) (diags : List (Option (Σ n, Diag n))) :
    Nat → List GenDecl → Except PresError Compiled
  | _, [] => pure { sig, diags }
  | i, d :: ds =>
    match compileDecl sig i d with
    | .ok (sig', dg) => compileAux sig' (diags ++ [dg]) (i + 1) ds
    | .error k => .error { id := i, name := d.name, kind := k }

/-- Check a presentation and compute its signature and atomic cones. -/
def Presentation.compile (P : Presentation) : Except PresError Compiled :=
  compileAux { gens := [] } [] 0 P.gens

/-- The generator reference of declaration `i`. -/
def Presentation.gen? (P : Presentation) (i : Nat) : Option Gen :=
  (P.gens[i]?).map fun d => ⟨i, d.dim⟩

/-- Look up a declaration by name. -/
def Presentation.find? (P : Presentation) (name : String) : Option (Nat × GenDecl) :=
  (P.gens.zipIdx.find? (·.1.name == name)).map fun (d, i) => (i, d)

/-! ## Locally finite fragments -/

/-- Generators occurring in a declaration's boundary (ids, possibly with repeats). -/
def GenDecl.deps (sig : Signature) (d : GenDecl) : List Nat :=
  match d.bdry with
  | none => []
  | some ⟨n, s, t⟩ =>
    match points sig n s, points sig n t with
    | .ok ps, .ok pt => (ps ++ pt).map (·.cell.gen.id)
    | _, _ => []

/-- The dependency closure of a set of ids (by `fuel` rounds; `P.gens.length` suffices). -/
def Presentation.closure (P : Presentation) (sig : Signature) : Nat → List Nat → List Nat
  | 0, ids => ids
  | fuel + 1, ids =>
    let next := ids.flatMap fun i => match P.gens[i]? with
      | some d => d.deps sig
      | none => []
    let new := next.filter (fun j => !ids.contains j)
    if new.isEmpty then ids else P.closure sig fuel (ids ++ new.eraseDups)

/-- The signature of a locally finite fragment: only the generators of the dependency
closure of `ids` (ids are preserved, so codes over the fragment are codes over the whole). -/
def Compiled.fragment (C : Compiled) (P : Presentation) (ids : List Nat) : Signature :=
  let cl := P.closure C.sig P.gens.length ids
  { gens := C.sig.gens.filter (fun e => cl.contains e.gen.id)
    rules := C.sig.rules.filter (fun r => cl.contains r.tgt.id) }

end Diagram.Internal
