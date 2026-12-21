module

public import Diagram.Internal.Cell

/-!
# Diagram.Internal.Expand — expansion of codes (K5)

Expansion (homotopy-rs `expansion.rs`, `factorization.rs`) is the inverse homotopy move of
contraction: it pulls a singular height apart.  As for contraction (K4,
`Diagram.Internal.Contract`) this file is a **proposer** with a **checker**, and only the
checker is trusted.

## Base moves

* `expandBaseSingular d h₀ h₁ fwd?`: **split independent singular components**.  Height `h₁`
  of the singular slice `S_{h₀}` is the target of a cone of one or both legs of cospan `h₀`.
  That component is moved into its own cospan, before (`fwd? = true`) or after the rest.  This
  is homotopy-rs `expand_cospan`, index for index.  A lone component (`singleComponent`) and
  a height no cone targets (`noComponent`) are rejected.
* `expandBaseRegular d h₀ h₁ fwd?`: **remove a matching pair**.  At a regular height, cospan
  `h₀` (or `h₀ - 1`) has a forward and a backward cone over the same target height with
  *equal* bodies.  The pair is removed (homotopy-rs `expand_base_regular`).  Here the pair is
  authorised by equality of the two cones.  homotopy-rs also asks for `is_homotopy`; the
  typing gate (K2, `Diagram.Typing.checkLocal`) replaces that test.

## Propagation by factorisation

`expandPropagate d i e` lifts an expansion `e : S' → Sᵢ` of a singular slice to the whole
diagram.  It solves `h ≫ e = fᵢ` and `h' ≫ e = bᵢ` for the two legs (`factorize`).
`factorize A f g` searches for `h` out of `A` with `h ≫ g = f`, one target height at a time:

* it enumerates monotone maps from the `f`-cone's source heights to the `g`-cone's
  (`monos`, lexicographic, at most `maxMonos`);
* it recursively solves each slice equation `wᵢ ≫ g_j = f-witnessᵢ`;
* at level zero it chooses the frame label `l` of `h` with `l ∘ g.label = f.label` from the
  signature's composition table.

Every candidate `h` must pass `Rew.comp A h g = f` and `Rew.check h A`.

**Search, branch and replay.** The search runs in `ND`, a list monad with a branch log.  Every
choice point (a monotone map, a label) goes through a `Strategy`:

* `searchS` tries every candidate in order and records the index it took;
* `replayS` takes the next recorded index and nothing else.

So a candidate's *branch* (`List Nat`) is a complete record of the user-visible choice.
`expandReplay` rebuilds the witness from its branch without searching: no alternative is
ever explored.  In search mode, failed slice constraints are memoised per cone pair as a
feasibility table, and infeasible monotone maps are pruned before any recursion.  A
candidate is pruned *after* it is chosen, so the recorded indices are the same in both modes.

Anticontraction (homotopy-rs `antipushout`) and bubble insertion are not implemented:
propagation fails when either leg does not factor.

## Checker

* `checkExpand sig t w`: `w` is a valid rewrite into `t` from its recovered source
  (`checkExpand_sound`).  This checks the whole new cospan, including both factorisations:
  the cone equations of `checkCone` *are* `h ≫ e = f`.
* `checkFactor sig A f g h`: `h ≫ g = f` and `h` is valid out of `A` (`checkFactor_sound`).
-/

@[expose] public section

namespace Diagram.Internal.Expand

open Diagram.Core Diagram.Internal

instance (n : Nat) : Inhabited (Rew n) := ⟨Rew.id n⟩

/-- A default code in every dimension. -/
def defaultDiag : (n : Nat) → Diag n
  | 0 => (default : Cell0)
  | n + 1 => Diag.identity (defaultDiag n)

instance (n : Nat) : Inhabited (Diag n) := ⟨defaultDiag n⟩

/-! ## Nondeterminism with a branch log -/

/-- Nondeterministic computations threading a branch (the recorded choices). -/
def ND (α : Type) : Type := List Nat → List (α × List Nat)

instance : Monad ND where
  pure a := fun br => [(a, br)]
  bind m f := fun br => (m br).flatMap fun (a, br') => f a br'

/-- No result. -/
def ND.fail {α : Type} : ND α := fun _ => []

/-- Lift a checked computation (an error is no result). -/
def ND.lift {ε α : Type} : Except ε α → ND α
  | .ok a => pure a
  | .error _ => ND.fail

/-- Map over a list in `ND`. -/
def ND.mapM {α β : Type} (f : α → ND β) : List α → ND (List β)
  | [] => pure []
  | a :: as => do let b ← f a; let bs ← ND.mapM f as; pure (b :: bs)

/-- How choices are made. -/
structure Strategy where
  choose : {α : Type} → List α → ND α
  /-- Prune with the feasibility memo (search only; it never changes recorded indices). -/
  memo : Bool

/-- Search: try every candidate in order, recording the index taken. -/
def searchS : Strategy where
  choose cs := fun br => cs.zipIdx.map fun (a, i) => (a, br ++ [i])
  memo := true

/-- Replay: take the recorded index, and only that candidate. -/
def replayS : Strategy where
  choose cs := fun br => match br with
    | i :: rest => (cs[i]?).toList.map (·, rest)
    | [] => []
  memo := false

/-! ## Factorisation: solve `h ≫ g = f` -/

/-- Non-decreasing lists of length `len` with values `< k`, in lexicographic order. -/
def monos : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | len + 1, k => (List.range k).flatMap fun a =>
      (monos len k).filterMap fun v => if v.all (a ≤ ·) then some (a :: v) else none

/-- Bound on the number of monotone maps tried for one cone pair. -/
def maxMonos : Nat := 4096

variable (sig : Signature)

/-- Level zero: `h : a → b` with `h ≫ g = f`, `g : b → c`, `f : a → c`.  The label of `h` is
chosen among the rows of the composition table that give `f`'s label. -/
def factorize0 (S : Strategy) (f g : Rew0) : ND Rew0 :=
  match g with
  | .id => pure f
  | .step b c lg => match f with
    | .id => ND.fail
    | .step a c' lf =>
      if c' ≠ c then ND.fail
      else if a = b then (if lf = lg then pure .id else ND.fail)
      else
        let cands := (sig.rules.filter fun r =>
          r.mid == b.gen && r.second == lg && r.tgt == c.gen && r.result == lf).map (·.first)
        let cands := (cands.eraseDups).filter fun l => isOk ((ops0 sig).checkR (.step a b l) a)
        do let l ← S.choose cands; pure (.step a b l)

/-- The dense cone bodies of a rewrite out of `x`. -/
def bodiesOf {n : Nat} (x : Diag (n + 1)) (r : Rew (n + 1)) : Option (List (ConeBody (Rew n))) :=
  (segsOf 0 (Diag.cospans x).length (show List (Cone (Rew n)) from r)).map
    (expandSegs (Rew.id n) (Diag.cospans x))

/-- Successor level of the factorisation, given the level below. -/
def factorizeSucc (n : Nat) (S : Strategy) (rec : Diag n → Rew n → Rew n → ND (Rew n))
    (A : Diag (n + 1)) (f g : Rew (n + 1)) : ND (Rew (n + 1)) := do
  let o := ops sig (n + 1)
  let C ← ND.lift (o.fwd f A)
  let B ← ND.lift (o.bwd g C)
  let some fb := bodiesOf A f | ND.fail
  let some gb := bodiesOf B g | ND.fail
  if fb.length ≠ gb.length then ND.fail
  let slA ← ND.lift (Diag.slices sig A)
  let sl (h : Nat) : Diag n := slA.getD h default
  -- one target height at a time; `p` is the first source height of `A` in the block
  let rec go : Nat → List (ConeBody (Rew n) × ConeBody (Rew n)) → ND (List (ConeBody (Rew n)))
    | _, [] => pure []
    | p, (fbd, gbd) :: rest => do
      let F := fbd.source.length
      let G := gbd.source.length
      let here ← (if isIdBody (Rew.id n) gbd then pure [fbd]
        else if fbd == gbd then pure (gbd.source.map (idBody (Rew.id n)))
        else do
          -- slice equations: local interleaved height `q` of the `f`-block against `g_j`
          let wit (q : Nat) : Rew n :=
            if q % 2 = 0 then fbd.reg.getD (q / 2) default else fbd.sing.getD (q / 2) default
          let solve (q j : Nat) : ND (Rew n) :=
            rec (sl (2 * p + q)) (wit q) (gbd.sing.getD j default)
          -- memo of failed constraints (search only)
          let feas : List (List Bool) := if S.memo then
              (List.range (2 * F + 1)).map fun q => (List.range G).map fun j => !(solve q j [] |>.isEmpty)
            else []
          let ok (q j : Nat) : Bool := !S.memo || ((feas.getD q []).getD j false)
          let v ← S.choose ((monos F G).take maxMonos)
          let rng (j : Nat) : Nat × Nat := ((v.filter (· < j)).length, (v.filter (· ≤ j)).length)
          if S.memo && !((List.range G).all fun j =>
              let (s, e) := rng j
              (List.range (2 * (e - s) + 1)).all fun q => ok (2 * s + q) j) then ND.fail
          ND.mapM (fun j => do
            let (s, e) := rng j
            let reg ← ND.mapM (fun q => solve (2 * (s + q)) j) (List.range (e - s + 1))
            let sing ← ND.mapM (fun u => solve (2 * (s + u) + 1) j) (List.range (e - s))
            pure ({ source := (fbd.source.drop s).take (e - s), target := gbd.source.getD j default,
                    reg, sing } : ConeBody (Rew n))) (List.range G))
      let tail ← go (p + F) rest
      pure (here ++ tail)
  let bodies ← go 0 (fb.zip gb)
  let h : Rew (n + 1) := show List (Cone (Rew n)) from denseToSparse (Rew.id n) bodies
  -- the solution must satisfy the equation and be a valid rewrite out of `A`
  let _ : DecidableEq (Rew (n + 1)) := instDecEqRew (n + 1)
  if decide (o.comp A h g = .ok f) && isOk (o.checkR h A) then pure h else ND.fail

/-- **Factorisation**: rewrites `h` out of `A` with `h ≫ g = f`. -/
def factorize (S : Strategy) : (n : Nat) → Diag n → Rew n → Rew n → ND (Rew n)
  | 0, _, f, g => factorize0 sig S f g
  | n + 1, A, f, g => factorizeSucc sig n S (factorize S n) A f g

/-! ## Base moves -/

/-- Target singular heights of a sparse cone list. -/
def targets {R : Type} (cs : List (Cone R)) : List Nat :=
  (cs.foldl (fun (acc : List Nat × Int) c =>
    (acc.1 ++ [(c.index + acc.2).toNat], acc.2 + 1 - c.body.source.length)) ([], 0)).1

/-- Shift a cone's index. -/
def Cone.shift {R : Type} (c : Cone R) (d : Int) : Cone R := { c with index := (c.index + d).toNat }

/-- The expanded cospan (homotopy-rs `expand_cospan`): four legs, the middle regular slice and
the two singular slices of the expansion rewrite. -/
structure Expanded (R : Type) where
  rewrites : List (Cone R) × List (Cone R) × List (Cone R) × List (Cone R)
  regular : List (Cone R)
  singular : List (Cone R) × List (Cone R)

/-- Why an expansion was not produced. -/
inductive EErr where
  | outOfBounds
  | noComponent
  | singleComponent
  | unsmoothable
  | wrongLocation
  deriving DecidableEq, Repr

/-- Split the component at singular height `h` of a cospan's apex. -/
def expandCospan {R : Type} (h : Nat) (fwd bwd : List (Cone R)) : Except EErr (Expanded R) := do
  let ft := targets fwd
  let bt := targets bwd
  let fi := ft.idxOf? h
  let bi := bt.idxOf? h
  if fi.isNone && bi.isNone then throw .noComponent
  if ft.length + bt.length = 1 ∨ (ft.length = 1 ∧ bt.length = 1 ∧ fi.isSome ∧ bi.isSome) then
    throw .singleComponent
  let len (c : Cone R) : Int := c.body.source.length
  let delta (cs : List (Cone R)) (ts : List Nat) : Int :=
    ((cs.zip ts).takeWhile (fun (_, t) => t < h)).foldl (fun s (c, _) => s + (len c - 1)) 0
  let fdelta := delta fwd ft
  let bdelta := delta bwd bt
  let foff : Int := (fi.bind (fwd[·]?)).map (len · - 1) |>.getD 0
  let boff : Int := (bi.bind (bwd[·]?)).map (len · - 1) |>.getD 0
  let nf0 := match fi with
    | none => fwd
    | some i => fwd.eraseIdx i
  let nb0 := (bwd.zip bt).filterMap fun (c, t) =>
    if t > h then some (Cone.shift c (foff - boff)) else if t < h then some c else none
  let nf1 := match fi.bind (fwd[·]?) with
    | none => []
    | some c => [Cone.shift c (bdelta - fdelta)]
  let nb1 := match bi.bind (bwd[·]?) with
    | none => []
    | some c => [c]
  let ss0 := match fi.bind (fwd[·]?) with
    | none => []
    | some c => [Cone.shift c (-fdelta)]
  let ss1 := match bi with
    | none => bwd
    | some b => bwd.zipIdx.filterMap fun (c, i) =>
      if i > b then some (Cone.shift c (-boff)) else if i = b then none else some c
  let reg := match nf1 with
    | [c] =>
      let idx := bi.getD (((bt.reverse.findIdx? (· > h))).getD bt.length)
      nb0.insertIdx idx c
    | _ => nb0
  pure { rewrites := (nf0, nb0, nf1, nb1), regular := reg, singular := (ss0, ss1) }

/-- **Split independent singular components** at singular height `h₁` of the slice `S_{h₀}`. -/
def expandBaseSingular {m : Nat} (d : Diag (m + 2)) (h₀ h₁ : Nat) (forward : Bool) :
    Except EErr (Rew (m + 2)) := do
  let some c := (Diag.cospans d)[h₀]? | throw .outOfBounds
  let f : List (Cone (Rew m)) := c.fwd
  let b : List (Cone (Rew m)) := c.bwd
  let mk (r : List (Cone (Rew m))) : Rew (m + 1) := r
  if forward then
    let e ← expandCospan h₁ f b
    let (r0, r1, r2, r3) := e.rewrites
    pure (show Rew (m + 2) from
      [⟨h₀, { source := [⟨mk r0, mk r1⟩, ⟨mk r2, mk r3⟩], target := c,
              reg := [c.fwd, mk e.regular, c.bwd], sing := [mk e.singular.1, mk e.singular.2] }⟩])
  else
    let e ← expandCospan h₁ b f
    let (r0, r1, r2, r3) := e.rewrites
    pure (show Rew (m + 2) from
      [⟨h₀, { source := [⟨mk r3, mk r2⟩, ⟨mk r1, mk r0⟩], target := c,
              reg := [c.fwd, mk e.regular, c.bwd], sing := [mk e.singular.2, mk e.singular.1] }⟩])

/-- homotopy-rs `regular_preimage`: the source regular heights over target regular height `k`. -/
def regularPreimage {R : Type} (cs : List (Cone R)) (k : Nat) : Nat × Nat :=
  let rec go : List (Cone R) → Int → Nat × Nat
    | [], off => let s := (k + off).toNat; (s, s + 1)
    | c :: rest, off =>
      let s := (k + off).toNat
      let L := c.body.source.length
      if c.index > k ∨ (L > 0 ∧ c.index = k) then (s, s + 1)
      else if c.index = k ∧ L = 0 then
        let l := (c :: rest).takeWhile (fun c' => c'.index = k ∧ c'.body.source.length = 0) |>.length
        (s, s + l + 1)
      else if c.index < k ∧ k < c.index + L then
        let s' := (c.index + off).toNat; (s', s')
      else go rest (off + 1 - L)
  go cs 0

/-- The index of the cone over target height `t`. -/
def coneOverTarget {R : Type} (cs : List (Cone R)) (t : Nat) : Option Nat :=
  (targets cs).idxOf? t

/-- **Remove a matching pair** at regular height `h₀` (cospan `h₀`, or `h₀ - 1` backward):
a forward and a backward cone with equal bodies over target height `j`. -/
def expandBaseRegular {m : Nat} (d : Diag (m + 2)) (h₀ h₁ : Nat) (forward : Bool) :
    Except EErr (Rew (m + 2)) := do
  let k := (Diag.cospans d).length
  if h₀ > k ∨ (h₀ = 0 ∧ !forward) ∨ (h₀ = k ∧ forward) then throw .outOfBounds
  let i := if forward then h₀ else h₀ - 1
  let some c := (Diag.cospans d)[i]? | throw .outOfBounds
  let f : List (Cone (Rew m)) := c.fwd
  let b : List (Cone (Rew m)) := c.bwd
  let (s, e) := regularPreimage (if forward then f else b) h₁
  if e - s ≠ 0 ∧ e - s ≠ 2 then throw .unsmoothable
  let j := s
  let some fi := coneOverTarget f j | throw .unsmoothable
  let some bi := coneOverTarget b j | throw .unsmoothable
  let some fc := f[fi]? | throw .unsmoothable
  let some bc := b[bi]? | throw .unsmoothable
  let _ : DecidableEq (Rew m) := instDecEqRew m
  if fc.body ≠ bc.body then throw .unsmoothable
  let smooth : Rew (m + 1) := show List (Cone (Rew m)) from [⟨j, fc.body⟩]
  let f' : Rew (m + 1) := show List (Cone (Rew m)) from f.eraseIdx fi
  let b' : Rew (m + 1) := show List (Cone (Rew m)) from b.eraseIdx bi
  if (show List (Cone (Rew m)) from f').isEmpty && (show List (Cone (Rew m)) from b').isEmpty then
    pure (show Rew (m + 2) from [⟨i, { source := [], target := c, reg := [smooth], sing := [] }⟩])
  else
    pure (show Rew (m + 2) from
      [⟨i, { source := [⟨f', b'⟩], target := c, reg := [c.fwd, c.bwd], sing := [smooth] }⟩])

/-! ## Propagation -/

/-- Lift an expansion `e : S' → Sᵢ` of the singular slice `Sᵢ` of `d` to `d`, by factorising
both legs of cospan `i` through `e`. -/
def expandPropagate (S : Strategy) {n : Nat} (d : Diag (n + 1)) (i : Nat) (e : Rew n) :
    ND (Rew (n + 1)) := do
  let some c := (Diag.cospans d)[i]? | ND.fail
  let sl ← ND.lift (Diag.slices sig d)
  let hf ← factorize sig S n (sl.getD (2 * i) default) c.fwd e
  let hb ← factorize sig S n (sl.getD (2 * i + 2) default) c.bwd e
  let body : ConeBody (Rew n) := { source := [⟨hf, hb⟩], target := c, reg := [c.fwd, c.bwd], sing := [e] }
  let _ : DecidableEq (Rew n) := instDecEqRew n
  if isIdBody (Rew.id n) body then pure (Rew.id (n + 1))
  else pure (show Rew (n + 1) from [⟨i, body⟩])

/-- A base move: split at `(Sᵢ, Sⱼ)` or remove a matching pair at `(Rᵢ, Rⱼ)`. -/
def expandBase {m : Nat} (d : Diag (m + 2)) (pt : Height × Height) (forward : Bool) :
    Except EErr (Rew (m + 2)) :=
  match pt with
  | (.singular h₀, .singular h₁) => expandBaseSingular d h₀ h₁ forward
  | (.regular h₀, .regular h₁) => expandBaseRegular d h₀ h₁ forward
  | _ => throw .wrongLocation

/-- Expand at `pt` inside the slice at `path` (outermost first; every step must be singular),
propagating outwards. -/
def expandIn (S : Strategy) : (n : Nat) → Diag (n + 1) → List Height → Height × Height → Bool →
    ND (Rew (n + 1))
  | 0, _, [], _, _ => ND.fail
  | _ + 1, d, [], pt, fw => ND.lift (expandBase d pt fw)
  | 0, _, _ :: _, _, _ => ND.fail
  | n + 1, d, h :: rest, pt, fw => match h with
    | .singular i => do
      let sl ← ND.lift (Diag.slices sig d)
      let some s := sl[2 * i + 1]? | ND.fail
      let e ← expandIn S n s rest pt fw
      expandPropagate sig S d i e
    | .regular _ => ND.fail

/-! ## Checker, candidates and replay -/

/-- **The expansion checker**: `w` is a valid rewrite into `t` from its recovered source. -/
def checkExpand {n : Nat} (t : Diag n) (w : Rew n) : Bool :=
  letI := instDecEqDiag n
  match (ops sig n).bwd w t with
  | .ok t' => decide (Rew.check sig w t' = .ok t)
  | .error _ => false

theorem checkExpand_sound {n : Nat} {t : Diag n} {w : Rew n} (h : checkExpand sig t w = true) :
    ∃ t', (ops sig n).bwd w t = .ok t' ∧ Rew.check sig w t' = .ok t := by
  unfold checkExpand at h
  split at h
  · rename_i t' ht
    exact ⟨t', ht, of_decide_eq_true h⟩
  · cases h

/-- **The factorisation checker**: `h ≫ g = f` and `h` is valid out of `A`. -/
def checkFactor {n : Nat} (A : Diag n) (f g h : Rew n) : Bool :=
  letI := instDecEqRew n
  decide (Rew.comp sig A h g = .ok f) && isOk (Rew.check sig h A)

theorem checkFactor_sound {n : Nat} {A : Diag n} {f g h : Rew n}
    (hc : checkFactor sig A f g h = true) :
    Rew.comp sig A h g = .ok f ∧ ∃ B, Rew.check sig h A = .ok B := by
  unfold checkFactor at hc
  rw [Bool.and_eq_true] at hc
  refine ⟨of_decide_eq_true hc.1, ?_⟩
  revert hc; cases Rew.check sig h A <;> simp [isOk]

/-- The expansion candidates at `pt` in the slice at `path` of `t`, each with its branch, in
deterministic order, at most `bound` of them; every one passes `checkExpand`. -/
def expandCandidates {n : Nat} (t : Diag (n + 1)) (path : List Height) (pt : Height × Height)
    (forward : Bool) (bound : Nat := 16) : List (Rew (n + 1) × List Nat) :=
  ((expandIn sig searchS n t path pt forward []).filter fun (w, _) => checkExpand sig t w).take bound

/-- **Replay**: rebuild the expansion from its branch, taking exactly the recorded choices. -/
def expandReplay {n : Nat} (t : Diag (n + 1)) (path : List Height) (pt : Height × Height)
    (forward : Bool) (branch : List Nat) : Option (Rew (n + 1)) :=
  match (expandIn sig replayS n t path pt forward branch).find? (·.2.isEmpty) with
  | some (w, _) => if checkExpand sig t w then some w else none
  | none => none

end Diagram.Internal.Expand
