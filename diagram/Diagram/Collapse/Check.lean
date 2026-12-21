module

public import Diagram.Collapse.Chains
public import Diagram.Typing.Typed

/-!
# Diagram.Collapse.Check — H's local typecheck by collapsed chains

The typechecker of homotopy-rs (`typecheck_worker`, `typecheck.rs:67–153`), on dense diagrams
over the label level:

* a 0-diagram must be a positively oriented 0-dimensional generator;
* an `(m+1)`-diagram: check its source and every regular slice recursively; then, for every
  cospan `j`, the **target points** of the pair of legs (`targetPoints`, `target_points`,
  `typecheck.rs:168–219`): the points of `Sⱼ`, all coordinates singular, that are the target
  of a non-identity cone at every depth;
* at each target point `p` labelled `c` (generator `g`): `c` is positively oriented (every
  generator of a K0 signature is directed), and the labelled collapsed chains of the minimal
  neighbourhood of `p` (K2's `nbhd`, which is H's `restrict_diagram` along
  `Embedding::from_point`) equal, **as a set**, those of the atomic cone `⟦g⟧`.  H compares with
  `⟦g⟧` itself, not with an iterated identity on it.
* H's `check_dimension` (`typecheck.rs:404`): no point has a generator of dimension larger
  than its number of singular coordinates.

`hcCheck P m d` runs it on a code; `hcCheck` is the **proposal filter** of K3.  It does *not*
entail K2's `LocalTyped` (Tests/Collapse/Counterexample.lean), so an acceptance must carry a
reference witness: `filteredCheck` is `hcCheck && checkLocal`, and only `checkLocal` carries
the guarantee (`filteredCheck_sound`).
-/

@[expose] public section

namespace Diagram.Collapse

open Diagram.Core Diagram.Theory.Shape Diagram.Typing Diagram.Internal

variable (sig : Signature)

/-- Whether a morphism of `Zⁿ` of the label level is an identity. -/
def isIdM (n : Nat) (f : (LL sig n).Mor) : Bool :=
  (eqOps sig n).eqM f ((LL sig n).id ((LL sig n).src f))

/-- The singular heights of the codomain at which a map has a non-identity cone (H's
`RewriteN::targets`): every height except those hit by exactly one singular height with an
identity component. -/
def targetsOf (n : Nat) (f : (LL sig (n + 1)).Mor) : List Nat :=
  (List.finRange f.cod.len).filterMap fun t =>
    let fib := (List.finRange f.dom.len).filter fun j => f.sing j == t
    match fib with
    | [j] => if isIdM sig n (f.singC j) then none else some t.val
    | _ => some t.val

/-- The slices H collects over a target height `t` of one map: the components of the fibre,
then the two legs of the codomain's cospan at `t`. -/
def bucket (n : Nat) (f : (LL sig (n + 1)).Mor) (t : Nat) : List (LL sig n).Mor :=
  if h : t < f.cod.len then
    ((List.finRange f.dom.len).filter fun j => f.sing j == ⟨t, h⟩).map f.singC ++
      [f.cod.fwd ⟨t, h⟩, f.cod.bwd ⟨t, h⟩]
  else []

/-- **Target points** of a family of maps into one diagram (H's `target_points`): at level
zero the target of the first non-identity map; one level up, for each target height `t` of
any of the maps, the target points of everything collected over `t`, prefixed by `t`. -/
def targetPoints : (n : Nat) → List (LL sig n).Mor → List (List Height × Cell0)
  | 0, fs => match fs.find? fun f => !isIdM sig 0 f with
    | some f => [([], (f : LMor).2.2)]
    | none => []
  | n + 1, fs =>
    let ts := (fs.flatMap (targetsOf sig n)).dedup
    ts.flatMap fun t =>
      (targetPoints n (fs.flatMap fun f => if t ∈ targetsOf sig n f then bucket sig n f t else [])).map
        fun (p, c) => (.singular t :: p, c)

/-- H's dimension check: every point's generator has dimension at most its number of singular
coordinates. -/
def dimOK (m : Nat) (d : Diag m) : Bool :=
  (Typing.points sig m d).all fun p => match labelAt sig m d p with
    | some c => decide (c.gen.dim ≤ stratum p)
    | none => false

/-- The atomic cone of a generator in a cone table indexed by generator id (`coneOf`, for any
table). -/
def coneIn (cones : List (Option (Σ n, Diag n))) (g : Gen) : Option (Σ n, Diag n) :=
  match cones[g.id]? with
  | some (some c) => if c.1 = g.dim then some c else none
  | _ => none

/-- H's comparison at one point `p` of a dense `m`-diagram `X`, against the atomic cone of the
generator of `c`, for a signature and a cone table. -/
def hcPointOK (cones : List (Option (Σ n, Diag n))) (m : Nat) (X : (LL sig m).Obj)
    (p : List Height) (c : Cell0) : Bool :=
  c.ori == .pos &&
  match coneIn cones c.gen with
  | none => false
  | some ⟨k, cg⟩ =>
    match decD sig k cg, (NbOps.iter (labLevel sig) m).nbhd X p with
    | some Gd, some e =>
      match (NbOps.iter (labLevel sig) m).restrict X e with
      | some N => sameChains (chainSet labOps (graphOf sig m N) m)
          (chainSet labOps (graphOf sig k Gd) k)
      | none => false
    | _, _ => false

/-- The points H checks at the top level of a dense `(m+1)`-diagram: the target points of each
cospan, prefixed by its singular height. -/
def hcTopPoints (m : Nat) (X : (LL sig (m + 1)).Obj) : List (List Height × Cell0) :=
  (List.finRange X.len).flatMap fun j =>
    (targetPoints sig m [X.fwd j, X.bwd j]).map fun (p, c) => (.singular j.val :: p, c)

/-- **H's typechecker** on dense diagrams (recursive mode). -/
def hcCheckD (cones : List (Option (Σ n, Diag n))) : (m : Nat) → (LL sig m).Obj → Bool
  | 0, c => (c : Cell0).gen.dim == 0 && (c : Cell0).ori == .pos
  | m + 1, X =>
    hcCheckD cones m (X.reg 0) &&
    (List.finRange X.len).all (fun j => hcCheckD cones m (X.reg j.succ)) &&
    (hcTopPoints sig m X).all fun (p, c) => hcPointOK sig cones (m + 1) X p c

/-- **H's typechecker** on a code, for a signature and a cone table. -/
def hcCheckW (cones : List (Option (Σ n, Diag n))) (m : Nat) (d : Diag m) : Bool :=
  dimOK sig m d &&
  match decD sig m d with
  | some X => hcCheckD sig cones m X
  | none => false

/-- **H's typechecker** on a code of a checked presentation. -/
def hcCheck (P : CheckedPres) (m : Nat) (d : Diag m) : Bool := hcCheckW P.sig P.cones m d

/-- All points H's typechecker compares, at every depth of the recursion, as points of the
whole diagram (for the coverage test). -/
def hcCovered : (m : Nat) → (LL sig m).Obj → List (List Height)
  | 0, _ => [[]]
  | m + 1, X =>
    ((List.finRange (X.len + 1)).flatMap fun i =>
      (hcCovered m (X.reg i)).map fun p => .regular i.val :: p) ++
    (hcTopPoints sig m X).map (·.1)

/-- **The filtered check**: H's comparison as a proposal filter, with the reference witness
`checkLocal` required for every acceptance. -/
def filteredCheck (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  hcCheck P m d && checkLocal P m d

theorem filteredCheck_sound (P : CheckedPres) (m : Nat) (d : Diag m)
    (h : filteredCheck P m d = true) : LocalTyped P m d :=
  (checkLocal_iff P m d).mp (Bool.and_eq_true _ _ ▸ h).2

end Diagram.Collapse
