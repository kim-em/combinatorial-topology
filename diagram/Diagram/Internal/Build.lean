module

public import Diagram.Internal.Presentation

/-!
# Diagram.Internal.Build — formation operations on codes (PLAN §7.1 K1)

Every operation is a total function on codes; validity of its result is a separate check
(`Diag.check`), performed by the checked wrappers in `Diagram.Internal.Cell`.

* `Rew.shift` — whisker a rewrite into a wider context: offsets, outermost first, are added
  to cone indices level by level (sparse cones leave everything else as identities).
* `Diag.comp` — composite of two `(n+1)`-diagrams along the top `n`-boundary.
* `Diag.whiskerLeft0`/`whiskerRight0` — whiskering by a 1-diagram along the 0-boundary,
  in every dimension `≥ 1`; `Diag.tensor2` — horizontal composite of 2-diagrams.
* `Diag.lift` — iterated identity.
* `embeddings` — all embeddings of a pattern `n`-diagram into an `n`-diagram (offset vectors).
* `attach` — attach a one-cospan diagram (an atomic double cone) to the source or target of
  an `(n+1)`-diagram along an embedding.
* `ITerm` — the term language of `diagram_signature` boundaries and its evaluation.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

/-! ## Shifting (whiskering into a context) -/

/-- Shift an `n`-rewrite by offsets (outermost first; missing offsets are `0`). -/
def Rew.shift : (n : Nat) → List Nat → Rew n → Rew n
  | 0, _, r => r
  | _ + 1, [], r => r
  | n + 1, e :: es, r =>
    let r' : List (Cone (Rew n)) := r
    let sh := Rew.shift n es
    let shc : Cospan (Rew n) → Cospan (Rew n) := fun c => ⟨sh c.fwd, sh c.bwd⟩
    Rew.mk (r'.map fun c =>
      ⟨c.index + e, { source := c.body.source.map shc, target := shc c.body.target,
                      reg := c.body.reg.map sh, sing := c.body.sing.map sh }⟩)

/-- Shift a cospan. -/
def Cospan.shift (n : Nat) (es : List Nat) (c : Cospan (Rew n)) : Cospan (Rew n) :=
  ⟨Rew.shift n es c.fwd, Rew.shift n es c.bwd⟩

/-! ## Composition, identities, whiskering -/

/-- Cospans of an `(n+1)`-diagram. -/
def Diag.cospans {n : Nat} (d : Diag (n + 1)) : List (Cospan (Rew n)) :=
  (show DiagN (Diag n) (Rew n) from d).cospans

/-- Composite along the top boundary: `tgt d = src e` is the caller's (checked) business. -/
def Diag.comp {n : Nat} (d e : Diag (n + 1)) : Diag (n + 1) :=
  Diag.mk d.src (d.cospans ++ e.cospans)

/-- Iterated identity: lift an `n`-diagram to dimension `n + k`. -/
def Diag.lift {n : Nat} : (k : Nat) → Diag n → Diag (n + k)
  | 0, d => d
  | k + 1, d => Diag.identity (Diag.lift k d)

/-- Right whiskering by a 1-diagram `w` along the 0-boundary: append `w`'s cospans to the
innermost source.  Rewrites are sparse, so nothing else changes. -/
def Diag.whiskerRight0 (w : Diag 1) : (n : Nat) → Diag (n + 1) → Diag (n + 1)
  | 0, d => Diag.mk d.src (d.cospans ++ w.cospans)
  | n + 1, d => Diag.mk (Diag.whiskerRight0 w n d.src) d.cospans

/-- Offsets `[0, …, 0, k]` of length `n + 1` (the last applies to 1-rewrites). -/
def innerOffset (k : Nat) : Nat → List Nat
  | 0 => [k]
  | n + 1 => 0 :: innerOffset k n

/-- Left whiskering by a 1-diagram `w`: prepend `w` to the innermost source and shift every
1-rewrite by `w`'s length. -/
def Diag.whiskerLeft0 (w : Diag 1) : (n : Nat) → Diag (n + 1) → Diag (n + 1)
  | 0, d => Diag.mk w.src (w.cospans ++ d.cospans)
  | n + 1, d =>
    Diag.mk (Diag.whiskerLeft0 w n d.src)
      (d.cospans.map (Cospan.shift (n + 1) (innerOffset w.cospans.length n)))

/-- Horizontal composite of 2-diagrams: `(d ▷ src e) ; (tgt d ◁ e)`. -/
def Diag.tensor2 (sig : Signature) (d e : Diag 2) : Except CoreError (Diag 2) := do
  let td ← d.tgt sig
  pure (Diag.comp (Diag.whiskerRight0 e.src 1 d) (Diag.whiskerLeft0 td 1 e))

/-! ## Embeddings and attachment -/

section

variable (sig : Signature)

/-- All embeddings of `pat` into `tgt` as offset vectors (outermost first): position `i` of
the top zigzag and an embedding of `pat`'s source into the regular slice `Rᵢ`, such that the
cospans of `tgt` at `[i, i + |pat|)` are those of `pat` shifted. -/
def embeddings : (n : Nat) → Diag n → Diag n → Except CoreError (List (List Nat))
  | 0, p, t => pure (if p = t then [[]] else [])
  | n + 1, p, t => do
    let p' : DiagN (Diag n) (Rew n) := p
    let t' : DiagN (Diag n) (Rew n) := t
    let sl ← slicesAux (ops sig n) t'.source t'.cospans
    let k := t'.cospans.length
    let m := p'.cospans.length
    if k < m then pure [] else
    (List.range (k - m + 1)).flatMapM fun i => do
      let r ← nthE (n + 1) sl (2 * i)
      let inner ← embeddings n p'.source r
      pure (inner.filterMap fun es =>
        if (t'.cospans.drop i).take m = p'.cospans.map (Cospan.shift n es) then some (i :: es)
        else none)

/-- Attach the one-cospan diagram `g` at the target of `d` along `emb` (an embedding of
`g`'s source in `d`'s target). -/
def attachTarget {n : Nat} (d g : Diag (n + 1)) (emb : List Nat) : Except CoreError (Diag (n + 1)) :=
  match g.cospans with
  | [c] =>
    let c' : Cospan (Rew n) := ⟨Rew.shift n emb c.fwd, Rew.shift n emb c.bwd⟩
    pure (Diag.mk d.src (d.cospans ++ [c']))
  | _ => raise (n + 1) .decode

/-- Attach `g` at the source of `d` along `emb` (an embedding of `g`'s target in `d`'s
source): the new source is recovered by applying the shifted legs. -/
def attachSource {n : Nat} (d g : Diag (n + 1)) (emb : List Nat) : Except CoreError (Diag (n + 1)) :=
  match g.cospans with
  | [c] => do
    let c' : Cospan (Rew n) := ⟨Rew.shift n emb c.fwd, Rew.shift n emb c.bwd⟩
    let o := ops sig n
    let sing ← o.fwd c'.bwd d.src
    let src' ← o.bwd c'.fwd sing
    pure (Diag.mk src' (c' :: d.cospans))
  | _ => raise (n + 1) .decode

/-- Attach at a boundary. -/
def attach {n : Nat} (d g : Diag (n + 1)) (b : Boundary) (emb : List Nat) :
    Except CoreError (Diag (n + 1)) :=
  match b with
  | .target => attachTarget d g emb
  | .source => attachSource sig d g emb

/-- Embeddings of the relevant boundary of `g` into the `b`-boundary of `d`. -/
def attachEmbeddings {n : Nat} (d g : Diag (n + 1)) (b : Boundary) :
    Except CoreError (List (List Nat)) := do
  match b with
  | .target => embeddings sig n g.src (← d.tgt sig)
  | .source => embeddings sig n (← g.tgt sig) d.src

end

/-! ## The boundary term language -/

/-- Terms denoting diagrams over a presentation. -/
inductive ITerm where
  /-- A declared generator, by name: its atomic double cone. -/
  | gen (name : String)
  /-- Identity on a term (one dimension up). -/
  | id (t : ITerm)
  /-- Composite along the top boundary (`;`); lower-dimensional operands are lifted. -/
  | comp (t u : ITerm)
  /-- Composite along the 0-boundary (juxtaposition, `⊗`): composite of 1-diagrams, or
  horizontal composite of 2-diagrams. -/
  | tensor (t u : ITerm)
  deriving DecidableEq, Repr, Inhabited

/-- Errors of term evaluation. -/
inductive TermError where
  | unknown (name : String)
  /-- A relation used as a diagram. -/
  | relation (name : String)
  | core (e : CoreError)
  /-- Boundaries do not match for a composite (dimension, expected, actual as text). -/
  | mismatch (what : String)
  /-- Unsupported dimension for `⊗`. -/
  | unsupported (what : String)
  deriving DecidableEq, Repr

/-- Lift a sigma-diagram to dimension `m ≥ n`. -/
def liftTo (m : Nat) (d : Σ n, Diag n) : Σ n, Diag n :=
  if h : d.1 ≤ m then ⟨m, (Nat.add_sub_cancel' h) ▸ Diag.lift (m - d.1) d.2⟩ else d

/-- Cast a sigma-diagram to a given dimension. -/
def asDim (k : Nat) (d : Σ n, Diag n) : Option (Diag k) :=
  if h : d.1 = k then some (h ▸ d.2) else none

/-- Composite along the top boundary of two equal-dimensional diagrams. -/
def compAt (sig : Signature) : (m : Nat) → Option (Diag m) → Option (Diag m) →
    Except TermError (Σ n, Diag n)
  | 0, _, _ => .error (.mismatch "cannot compose points")
  | k + 1, some a, some b =>
    match a.tgt sig with
    | .ok ta => if ta = b.src then pure ⟨k + 1, Diag.comp a b⟩
                else .error (.mismatch "target of the left operand is not the source of the right")
    | .error e => .error (.core e)
  | _, _, _ => .error (.mismatch "dimension")

/-- Composite along the 0-boundary of two equal-dimensional diagrams (dimensions 1, 2). -/
def tensorAt (sig : Signature) : (m : Nat) → Option (Diag m) → Option (Diag m) →
    Except TermError (Σ n, Diag n)
  | 1, some a, some b => compAt sig 1 (some a) (some b)
  | 2, some a, some b =>
    match a.src.tgt sig with
    | .ok x =>
      if x = b.src.src then
        match Diag.tensor2 sig a b with
        | .ok r => pure ⟨2, r⟩
        | .error e => .error (.core e)
      else .error (.mismatch "0-target of the left operand is not the 0-source of the right")
    | .error e => .error (.core e)
  | _, _, _ => .error (.unsupported "⊗ is supported for 1- and 2-diagrams")

section

variable (sig : Signature) (env : String → Except TermError (Σ n, Diag n))

/-- Evaluate a term. -/
def ITerm.eval : ITerm → Except TermError (Σ n, Diag n)
  | .gen s => env s
  | .id t => do let d ← t.eval; pure ⟨d.1 + 1, Diag.identity d.2⟩
  | .comp t u => do
    let a ← t.eval
    let b ← u.eval
    let m := max a.1 b.1
    compAt sig m (asDim m (liftTo m a)) (asDim m (liftTo m b))
  | .tensor t u => do
    let a ← t.eval
    let b ← u.eval
    let m := max a.1 b.1
    tensorAt sig m (asDim m (liftTo m a)) (asDim m (liftTo m b))

end

end Diagram.Internal
