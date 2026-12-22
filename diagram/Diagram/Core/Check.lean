module

public import Diagram.Core.Error

/-!
# Diagram.Core.Check — slices, application, total checks, composition

All operations of one level are packaged in `LevelOps D R`; `succOps` builds the
next level from the previous one, and `ops sig n` iterates from the level-zero
operations of a signature.  Every function is structurally recursive.

Semantics of the checks (the reference meaning is the dense model in
`Diagram.Theory.Shape`):

* `checkD d` — `d` is a well-formed diagram: every forward leg applies to its
  regular slice, every backward leg is a well-formed rewrite from the recomputed
  next regular slice to the same singular slice, recursively.
* `checkR r dom` — assuming `dom` is well formed, `r` is a well-formed canonical
  sparse rewrite out of `dom`; returns its codomain.  For a cone: ordered and
  in range, its source equals the diagram's cospans, it is not an identity cone,
  it has `m` singular and `m+1` regular witnesses, the target cospan's legs and
  all witnesses land in the same singular slice, and the cone commutes:
  `reg₀ = target.fwd`, `regₘ = target.bwd`, `srcⱼ.fwd ≫ singⱼ = regⱼ`,
  `srcⱼ.bwd ≫ singⱼ = regⱼ₊₁` (homotopy-rs `check.rs:228–260`, but comparing
  labels exactly instead of only boundaries).
* `comp dom f g` — `f ≫ g` for `f` out of `dom`, computed on segments; labels are
  composed by the signature's table and never erased.
-/

@[expose] public section

namespace Diagram.Core

/-- The operations of one level. -/
structure LevelOps (D R : Type) where
  dim : Nat
  decD : DecidableEq D
  decR : DecidableEq R
  idR : R
  /-- Apply a rewrite forward to its domain (unchecked beyond matching). -/
  fwd : R → D → Except CoreError D
  /-- Recover the domain of a rewrite from its codomain. -/
  bwd : R → D → Except CoreError D
  /-- Well-formedness of a diagram. -/
  checkD : D → Except CoreError Unit
  /-- Well-formedness of a rewrite out of a (well-formed) domain; returns the codomain. -/
  checkR : R → D → Except CoreError D
  /-- Composite `f ≫ g`, given the domain of `f`. -/
  comp : D → R → R → Except CoreError R
  /-- Check an interior address (one raw height per dimension, outermost first). -/
  checkAddr : D → List Height → Except CoreError Unit

/-! ## Level zero -/

section Level0

variable (sig : Signature)

/-- Look up a generator, as an `Except`. -/
def findGen (g : Gen) : Except CoreError GenEntry :=
  match sig.find? g with
  | some e => .ok e
  | none => raise 0 (.unknownGenerator g)

/-- Strictly increasing coordinate class. -/
def strictlySorted : List (List Height) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Height.lexLt a b && strictlySorted (b :: rest)

/-- First coordinate vector of the wrong length, if any. -/
def badArity? (n : Nat) : List (List Height) → Option Nat
  | [] => none
  | c :: cs => if c.length = n then badArity? n cs else some c.length

/-- Validate a frame label on an incidence `src → tgt`: a well-formed port of `tgt` that
carries the generator `src`. -/
def checkLabel (src tgt : Gen) (l : Option FrameLabel) : Except CoreError Unit := do
  let e ← findGen sig tgt
  let bad := fun (le : LabelError) => (raise 0 (.label le tgt l) : Except CoreError Unit)
  if !e.framed then
    match l with
    | none => .ok ()
    | some _ => bad .unexpected
  else
    match l with
    | none => bad .missing
    | some fl =>
      if fl.path.depth + 1 > tgt.dim then bad (.depth fl.path.depth tgt.dim)
      else if fl.coords.isEmpty then bad .emptyClass
      else match badArity? (tgt.dim - 1 - fl.path.depth) fl.coords with
        | some a => bad (.arity (tgt.dim - 1 - fl.path.depth) a)
        | none =>
          if !strictlySorted fl.coords then bad .notCanonical
          else match e.ports.find? (·.1 == fl) with
            | some (_, g) => if g = src then .ok () else bad (.portGenerator g src)
            | none => bad .notAPort

/-- Is the generator invertible in the signature (decision 13)?  Unknown generators are not. -/
def isInvertible (g : Gen) : Bool := (sig.find? g).any (·.invertible)

/-- May a point with this label occur?  A directed generator only with positive orientation;
an invertible one with any orientation. -/
def oriOK (c : Cell0) : Bool := c.ori == .pos || isInvertible sig c.gen

/-- A *cancellation step* `a → ⟨a.gen, o⟩` of an invertible generator, `o ≠ a.ori`,
unlabelled.  Into the zero orientation it is the level-zero directed identity of homotopy-rs
(`Diagram::directed_identity`), the incidence of a point onto its zero-oriented copy in a
bubble; between any two orientations it is the leg `Rewrite0::new(d, apex, None)` of
homotopy-rs's `colimit_base` onto the apex of a contraction.  It is the only admitted
incidence between equal generators, and only for a generator of positive dimension. -/
def isCancel (a b : Cell0) (l : Option FrameLabel) : Bool :=
  b.gen == a.gen && b.ori != a.ori && l.isNone && isInvertible sig a.gen && 0 < a.gen.dim

/-- No generator of the signature is invertible: every point is positive and every incidence
strictly raises dimension, as before decision 13. -/
def directed : Bool := sig.gens.all (!·.invertible)

/-- Level-zero operations of a signature. -/
def ops0 : LevelOps Cell0 Rew0 where
  dim := 0
  decD := inferInstance
  decR := inferInstance
  idR := .id
  fwd r c := match r with
    | .id => .ok c
    | .step a b _ => if a = c then .ok b else raise 0 .rewriteDomain
  bwd r c := match r with
    | .id => .ok c
    | .step a b _ => if b = c then .ok a else raise 0 .rewriteCodomain
  checkD c := do
    let _ ← findGen sig c.gen
    if oriOK sig c then pure () else raise 0 (.orientation c.gen c.ori)
  checkR r c := match r with
    | .id => .ok c
    | .step a b l => do
      if a ≠ c then raise 0 .rewriteDomain
      let _ ← findGen sig a.gen
      let _ ← findGen sig b.gen
      if oriOK sig a then pure () else raise 0 (.orientation a.gen a.ori)
      if oriOK sig b then pure () else raise 0 (.orientation b.gen b.ori)
      if isCancel sig a b l then pure b else do
      if a.gen.dim < b.gen.dim then pure () else raise 0 (.dimensionOrder a.gen b.gen)
      checkLabel sig a.gen b.gen l
      pure b
  comp _ f g := match f, g with
    | .id, g => .ok g
    | f, .id => .ok f
    | .step a b l₁, .step b' c l₂ =>
      if b ≠ b' then raise 0 .composeMismatch
      -- two cancellation steps back to the start compose to the identity
      -- (homotopy-rs `Rewrite0::compose`, through `Rewrite0::new`)
      else if a = c then .ok .id
      else match sig.compose? l₁ b.gen l₂ c.gen with
        | some l => .ok (.step a c l)
        | none => raise 0 (.labelComposition l₁ b.gen l₂ c.gen)
  checkAddr _ path := match path with
    | [] => .ok ()
    | _ => raise 0 (.addressLength 0 path.length)

set_option linter.unusedSimpArgs false in
/-- A checked incidence starts at the given point and returns its target. -/
theorem checkR0_step_ok {a b c x : Cell0} {l : Option FrameLabel}
    (h : (ops0 sig).checkR (.step a b l) c = .ok x) : a = c ∧ x = b := by
  simp only [ops0] at h
  by_cases h0 : a = c
  · subst h0
    refine ⟨rfl, ?_⟩
    rcases h1 : findGen sig a.gen with e | ea <;>
      rcases h2 : findGen sig b.gen with e' | eb <;>
      rcases h5 : oriOK sig a with _ | _ <;>
      rcases h6 : oriOK sig b with _ | _ <;>
      rcases h7 : isCancel sig a b l with _ | _ <;>
      by_cases h3 : a.gen.dim < b.gen.dim <;>
      rcases h4 : checkLabel sig a.gen b.gen l with e'' | _ <;>
      simp [h1, h2, h3, h4, h5, h6, h7, bind, Except.bind, raise, pure, Except.pure] at h <;>
      exact h.symm
  · simp [h0, raise, bind, Except.bind] at h

set_option linter.unusedSimpArgs false in
/-- The target of a checked incidence is a valid point. -/
theorem checkR0_step_cod {a b c x : Cell0} {l : Option FrameLabel}
    (h : (ops0 sig).checkR (.step a b l) c = .ok x) : (ops0 sig).checkD b = .ok () := by
  simp only [ops0] at h ⊢
  by_cases h0 : a = c
  · subst h0
    rcases h1 : findGen sig a.gen with e | ea <;>
      rcases h2 : findGen sig b.gen with e' | eb <;>
      rcases h5 : oriOK sig a with _ | _ <;>
      rcases h6 : oriOK sig b with _ | _ <;>
      rcases h7 : isCancel sig a b l with _ | _ <;>
      by_cases h3 : a.gen.dim < b.gen.dim <;>
      rcases h4 : checkLabel sig a.gen b.gen l with e'' | _ <;>
      simp [h1, h2, h3, h4, h5, h6, h7, bind, Except.bind, raise, pure, Except.pure] at h ⊢
  · simp [h0, raise, bind, Except.bind] at h

end Level0

/-! ## Successor levels -/

section Succ

variable {D R : Type} (o : LevelOps D R)

/-- All slices `R0 S0 R1 … Rk` of a diagram, in interleaved order. -/
def slicesAux : D → List (Cospan R) → Except CoreError (List D)
  | r, [] => .ok [r]
  | r, c :: cs => do
    let s ← o.fwd c.fwd r
    let r' ← o.bwd c.bwd s
    let tail ← slicesAux r' cs
    pure (r :: s :: tail)

/-- Splice cones forward: replace each cone's source block by its target. -/
def spliceFwd : Nat → List (Cone R) → List (Cospan R) → Except CoreError (List (Cospan R))
  | _, [], cs => .ok cs
  | pos, c :: cones, cs =>
    letI := o.decR
    let len := c.body.source.length
    if c.index < pos then raise (o.dim + 1) (.coneOrder c.index pos)
    else
      let gap := c.index - pos
      if cs.length < gap + len then raise (o.dim + 1) (.coneRange c.index len (pos + cs.length))
      else
        let rest := cs.drop gap
        if rest.take len ≠ c.body.source then raise (o.dim + 1) (.coneSource c.index)
        else do
          let tail ← spliceFwd (c.index + len) cones (rest.drop len)
          pure (cs.take gap ++ c.body.target :: tail)

/-- Splice cones backward: replace each cone's target by its source block. -/
def spliceBwd : Nat → List (Cone R) → List (Cospan R) → Except CoreError (List (Cospan R))
  | _, [], cs => .ok cs
  | pos, c :: cones, cs =>
    letI := o.decR
    let len := c.body.source.length
    if c.index < pos then raise (o.dim + 1) (.coneOrder c.index pos)
    else
      let gap := c.index - pos
      match cs.drop gap with
      | t :: rest =>
        if cs.length < gap + 1 ∨ t ≠ c.body.target then raise (o.dim + 1) (.coneTarget c.index)
        else do
          let tail ← spliceBwd (c.index + len) cones rest
          pure (cs.take gap ++ c.body.source ++ tail)
      | [] => raise (o.dim + 1) (.coneTarget c.index)

/-- Is this cone body an identity (one source cospan equal to the target, identity slice)? -/
def isIdentityBody (b : ConeBody R) : Bool :=
  letI := o.decR
  isIdBody o.idR b

/-- Check one regular witness lands in `ts`. -/
def checkWitness (sl : List D) (ci pos : Nat) (w : R) (ts : D) : Except CoreError Unit :=
  letI := o.decD
  do
  let dom ← nthE (o.dim + 1) sl pos
  let cod ← o.checkR w dom
  if cod ≠ ts then raise (o.dim + 1) (.coneSlice ci pos) else pure ()

/-- Commutativity and typing of the witnesses of a cone at source index `base`.
`j` is the local position; `reg` starts at regular witness `j`. -/
def coneSteps (sl : List D) (ci base : Nat) (ts : D) :
    Nat → List (Cospan R) → List R → List R → Except CoreError Unit
  | j, c :: cs, s :: ss, r :: r' :: rs =>
    letI := o.decR
    do
    checkWitness o sl ci (2 * (base + j)) r ts
    checkWitness o sl ci (2 * (base + j) + 1) s ts
    let rj ← nthE (o.dim + 1) sl (2 * (base + j))
    let rj₁ ← nthE (o.dim + 1) sl (2 * (base + j + 1))
    let e₁ ← o.comp rj c.fwd s
    if e₁ ≠ r then raise (o.dim + 1) (.coneEquation ci j)
    let e₂ ← o.comp rj₁ c.bwd s
    if e₂ ≠ r' then raise (o.dim + 1) (.coneEquation ci (j + 1))
    coneSteps sl ci base ts (j + 1) cs ss (r' :: rs)
  | j, [], [], [r] => checkWitness o sl ci (2 * (base + j)) r ts
  | _, _, _, _ => raise (o.dim + 1) (.coneArity ci 0 0 0 0)

/-- Check one cone against the slices of its domain. -/
def checkCone (sl : List D) (c : Cone R) : Except CoreError Unit :=
  letI := o.decR
  letI := o.decD
  do
  let b := c.body
  let len := b.source.length
  if b.sing.length ≠ len ∨ b.reg.length ≠ len + 1 then
    raise (o.dim + 1) (.coneArity c.index len b.sing.length (len + 1) b.reg.length)
  if isIdentityBody o b then raise (o.dim + 1) (.identityCone c.index)
  let r₀ ← nthE (o.dim + 1) sl (2 * c.index)
  let rₘ ← nthE (o.dim + 1) sl (2 * (c.index + len))
  let ts ← o.checkR b.target.fwd r₀
  let ts' ← o.checkR b.target.bwd rₘ
  if ts ≠ ts' then raise (o.dim + 1) (.cospanMismatch c.index)
  if b.reg.head? ≠ some b.target.fwd then raise (o.dim + 1) (.coneEquation c.index 0)
  if b.reg.getLast? ≠ some b.target.bwd then raise (o.dim + 1) (.coneEquation c.index len)
  coneSteps o sl c.index c.index ts 0 b.source b.sing b.reg

/-- Check all cones, tracing the cone number. -/
def checkCones (sl : List D) : Nat → List (Cone R) → Except CoreError Unit
  | _, [] => .ok ()
  | i, c :: cs => do withCtx i (checkCone o sl c); checkCones sl (i + 1) cs

/-- Walk the cospans of a diagram, checking each leg. -/
def walkCheck : Nat → D → List (Cospan R) → Except CoreError Unit
  | _, _, [] => .ok ()
  | i, r, c :: cs =>
    letI := o.decD
    do
    let s ← withCtx i (o.checkR c.fwd r)
    let r' ← withCtx i (o.bwd c.bwd s)
    withCtx i (o.checkD r')
    let s' ← withCtx i (o.checkR c.bwd r')
    if s' ≠ s then raise (o.dim + 1) (.cospanMismatch i)
    walkCheck (i + 1) r' cs

/-! ### Composition on segments -/

/-- Recompute the regular witnesses of a cone body from its source and singular
witnesses: `regⱼ = srcⱼ.fwd ≫ singⱼ`, last `= src.bwd ≫ sing`. -/
def regsOf (sl : List D) (p : Nat) : Nat → List (Cospan R) → List R → Except CoreError (List R)
  | j, [c], [s] => do
    let a ← o.comp (← nthE (o.dim + 1) sl (2 * (p + j))) c.fwd s
    let b ← o.comp (← nthE (o.dim + 1) sl (2 * (p + j + 1))) c.bwd s
    pure [a, b]
  | j, c :: cs, s :: ss => do
    let a ← o.comp (← nthE (o.dim + 1) sl (2 * (p + j))) c.fwd s
    let rest ← regsOf sl p (j + 1) cs ss
    pure (a :: rest)
  | _, _, _ => raise (o.dim + 1) (.coneArity p 0 0 0 0)

/-- Compose the singular witnesses of one `f`-segment at source position `q`
with the `g`-witness `gs`. -/
def segSing (sl : List D) (q : Nat) (gs : R) : Seg R → Except CoreError (List R)
  | .keep => .ok [gs]
  | .cone b =>
    let rec go : Nat → List R → Except CoreError (List R)
      | _, [] => .ok []
      | u, s :: ss => do
        let x ← o.comp (← nthE (o.dim + 1) sl (2 * (q + u) + 1)) s gs
        let rest ← go (u + 1) ss
        pure (x :: rest)
    go 0 b.sing

/-- Singular witnesses of a merged cone: walk the `f`-block with the `g`-witnesses. -/
def blockSing (sl : List D) : Nat → List (Seg R) → List R → Except CoreError (List R)
  | _, [], [] => .ok []
  | q, f :: fs, gs :: gss => do
    let a ← segSing o sl q gs f
    let rest ← blockSing sl (q + f.width) fs gss
    pure (a ++ rest)
  | q, _, _ => raise (o.dim + 1) (.coneArity q 0 0 0 0)

/-- Merge the `f`-segments under the `g`-segments. -/
def mergeSegs (sl : List D) (cospans : List (Cospan R)) :
    Nat → List (Seg R) → List (Seg R) → Except CoreError (List (Seg R))
  | _, [], [] => .ok []
  | p, f :: fs, .keep :: gs => do
    let rest ← mergeSegs sl cospans (p + f.width) fs gs
    pure (f :: rest)
  | p, fs, .cone b :: gs => do
    let l := b.source.length
    let block := fs.take l
    if block.length < l then raise (o.dim + 1) .composeMismatch
    let w := segsWidth block
    let sing ← blockSing o sl p block b.sing
    let src := (cospans.drop p).take w
    let reg ← if w = 0 then pure [b.target.fwd] else regsOf o sl p 0 src sing
    let body : ConeBody R := { source := src, target := b.target, reg, sing }
    let seg := if isIdentityBody o body then Seg.keep else Seg.cone body
    let rest ← mergeSegs sl cospans (p + w) (fs.drop l) gs
    pure (seg :: rest)
  | _, _, _ => raise (o.dim + 1) .composeMismatch

/-- Composite `f ≫ g` of sparse rewrites, `f` out of `dom`. -/
def compS (dom : DiagN D R) (f g : List (Cone R)) : Except CoreError (List (Cone R)) := do
  let sl ← slicesAux o dom.source dom.cospans
  let k := dom.cospans.length
  let fs ← match segsOf 0 k f with
    | some s => pure s
    | none => raise (o.dim + 1) .composeMismatch
  let gs ← match segsOf 0 fs.length g with
    | some s => pure s
    | none => raise (o.dim + 1) .composeMismatch
  let m ← mergeSegs o sl dom.cospans 0 fs gs
  pure (conesOf 0 m)

/-- Check an address in a diagram. -/
def checkAddrS (d : DiagN D R) : List Height → Except CoreError Unit
  | [] => raise (o.dim + 1) (.addressLength (o.dim + 1) 0)
  | h :: rest => do
    let k := d.cospans.length
    if !h.valid k then raise (o.dim + 1) (.address h.toNat (2 * k + 1))
    let sl ← slicesAux o d.source d.cospans
    let s ← nthE (o.dim + 1) sl h.toNat
    withCtx h.toNat (o.checkAddr s rest)

/-- The next level. -/
def succOps : LevelOps (DiagN D R) (List (Cone R)) where
  dim := o.dim + 1
  decD := by
    letI := o.decD; letI := o.decR; exact inferInstance
  decR := by
    letI := o.decR; exact inferInstance
  idR := []
  fwd cones d := do
    let cs ← spliceFwd o 0 cones d.cospans
    pure { d with cospans := cs }
  bwd cones d := do
    let cs ← spliceBwd o 0 cones d.cospans
    pure { d with cospans := cs }
  checkD d := do
    o.checkD d.source
    walkCheck o 0 d.source d.cospans
  checkR cones d := do
    let sl ← slicesAux o d.source d.cospans
    let cs ← spliceFwd o 0 cones d.cospans
    checkCones o sl 0 cones
    pure { d with cospans := cs }
  comp := compS o
  checkAddr := checkAddrS o

end Succ

/-- The operations at every dimension, from a signature. -/
def ops (sig : Signature) : (n : Nat) → LevelOps (Diag n) (Rew n)
  | 0 => ops0 sig
  | n + 1 => succOps (ops sig n)

/-! ## Public entry points -/

/-- Well-formedness of an `n`-diagram. -/
def Diag.check (sig : Signature) {n : Nat} (d : Diag n) : Except CoreError Unit :=
  (ops sig n).checkD d

/-- Well-formedness of an `n`-rewrite out of `dom`; returns the codomain. -/
def Rew.check (sig : Signature) {n : Nat} (r : Rew n) (dom : Diag n) : Except CoreError (Diag n) :=
  (ops sig n).checkR r dom

/-- Composite of `n`-rewrites. -/
def Rew.comp (sig : Signature) {n : Nat} (dom : Diag n) (f g : Rew n) : Except CoreError (Rew n) :=
  (ops sig n).comp dom f g

/-- All slices of an `(n+1)`-diagram, interleaved. -/
def Diag.slices (sig : Signature) {n : Nat} (d : Diag (n + 1)) : Except CoreError (List (Diag n)) :=
  let d' : DiagN (Diag n) (Rew n) := d
  slicesAux (ops sig n) d'.source d'.cospans

/-- Source boundary of an `(n+1)`-diagram. -/
def Diag.src {n : Nat} (d : Diag (n + 1)) : Diag n := (show DiagN (Diag n) (Rew n) from d).source

/-- Target boundary of an `(n+1)`-diagram (the last regular slice). -/
def Diag.tgt (sig : Signature) {n : Nat} (d : Diag (n + 1)) : Except CoreError (Diag n) := do
  let sl ← d.slices sig
  match sl.getLast? with
  | some t => pure t
  | none => raise (n + 1) .decode

end Diagram.Core
