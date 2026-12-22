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

**Anticontraction.**  When the two legs have no pair of factorisations but one leg factors,
the expansion propagates by anticontraction (homotopy-rs `antipushout`, `factorize2`): the
other leg is split through a join `J` (`factorizeSink`), and an antipushout `S' ← X → J` of
the expansion and the join gives two source cospans over the expanded one.

**Bubble insertion.**  When neither arm applies and both legs of the cospan are homotopies
(no generator above the dimension of the slices, homotopy-rs `Rewrite::is_homotopy`), the
cospan `R → S ← R'` is replaced by the bubble `R → S ← S' → S ← R'` (singular slices
identities, homotopy-rs `expand_propagate`, the last arm).  The arm makes one recorded choice
(index 0), so a branch of another arm does not replay as a bubble.  homotopy-rs makes the move
the identity when a bubble cospan is redundant; here that is no expansion.

**Smoothing** (`smooth`, opt in; homotopy-rs `normalize`).  When both legs factor and the new
source cospan `⟨hf, hb⟩` is redundant (`hf = hb`, every point it reaches zero-oriented, as an
identity), it is removed: the cone is a unit cone over the target cospan.  Without `smooth`
the cospan is kept.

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

/-! ## Anticontraction (homotopy-rs `antipushout.rs`, `factorize2`)

When only one leg of the cospan over the expanded slice factors through the expansion,
homotopy-rs propagates by **anticontraction**: the other leg `b` is split as `b = b' ≫ incl`
(`factorizeSink`, homotopy-rs `factorize2`), and a span `S' ← X → J` is found whose pushout
is the square `S' → S ← J` of the expansion and `incl` (`antipushout`).  The new source
then has two cospans over the expanded one.  Everything here is proposal: every rewrite is
rechecked by `checkExpand` (the whole new cospan), and the square is not assumed to be a
pushout.

Labels: homotopy-rs builds these rewrites without frame labels.  Here a level-zero arrow is
labelled by `factorize0` (the composition table), so every proposed rewrite is a labelled
code that the checker can accept or reject. -/

/-- Target singular heights of a sparse cone list. -/
def targets {R : Type} (cs : List (Cone R)) : List Nat :=
  (cs.foldl (fun (acc : List Nat × Int) c =>
    (acc.1 ++ [(c.index + acc.2).toNat], acc.2 + 1 - c.body.source.length)) ([], 0)).1

/-- The first solution of a factorisation (homotopy-rs `factorize(..).next()`). -/
def factorizeFirst {n : Nat} (A : Diag n) (f g : Rew n) : Option (Rew n) :=
  ((factorize sig searchS n A f g) []).head?.map (·.1)

/-- The dense singular map of a rewrite out of `A` and its singular slices, one per source
singular height. -/
def singData {n : Nat} (A : Diag (n + 1)) (r : Rew (n + 1)) : Option (List Nat × List (Rew n)) :=
  (bodiesOf A r).map fun bs => (bodiesMap 0 bs, bs.flatMap (·.sing))

/-- A cone body whose regular slices are computed (homotopy-rs `Cone::new_unlabelled`):
`regⱼ = sourceⱼ.fwd ≫ singⱼ` out of the regular slice `sl[2 (p + j)]`, the last is
`target.bwd`. -/
def computedBody {n : Nat} (sl : List (Diag n)) (p : Nat) (source : List (Cospan (Rew n)))
    (target : Cospan (Rew n)) (sing : List (Rew n)) : Option (ConeBody (Rew n)) := do
  let regs ← (List.range source.length).mapM fun j => do
    let c ← source[j]?
    let s ← sing[j]?
    (Rew.comp sig (sl.getD (2 * (p + j)) default) c.fwd s).toOption
  pure { source, target, reg := regs ++ [target.bwd], sing }

/-- Strip identity cones. -/
def sparseCones {n : Nat} (cs : List (Cone (Rew n))) : Rew (n + 1) :=
  let _ : DecidableEq (Rew n) := instDecEqRew n
  show List (Cone (Rew n)) from cs.filter fun c => !isIdBody (Rew.id n) c.body

/-- The source singular height of target height `i` for a rewrite with cones `cs` that has no
cone over `i`. -/
def srcIndexAt {R : Type} (cs : List (Cone R)) (i : Nat) : Nat :=
  ((cs.zip (targets cs)).foldl (fun (acc : Int) (c, t) =>
    if t < i then acc + c.body.source.length - 1 else acc) (i : Int)).toNat

/-- Level zero of `factorizeSink`: rewrites `rᵢ : Aᵢ → T` factor as `pᵢ ≫ q` through the
join, the unique source of maximal dimension (counted with repetition), else `T`. -/
def factorizeSink0 (As : List Cell0) (T : Cell0) (rs : List Rew0) :
    Option (List Rew0 × Rew0 × Cell0) :=
  let top := (As.map (·.gen.dim)).foldl max 0
  match (List.range As.length).filter (fun i => (As.getD i default).gen.dim = top) with
  | [i] =>
    let J := As.getD i default
    if J = T then some (rs, .id, T)
    else do
      let q ← rs[i]?
      let ps ← (List.range rs.length).mapM fun k => do
        let r ← rs[k]?
        if As.getD k default = J then some .id
        else ((factorize0 sig searchS r q) []).head?.map (·.1)
      pure (ps, q, J)
  | _ => some (rs, .id, T)

/-- Successor level of `factorizeSink` (homotopy-rs `factorize_sink`), given the level below:
over each target height hit by a cone, the singular slices factor through a join, and the
target cospan factors through a middle cospan over it. -/
def factorizeSinkSucc (n : Nat)
    (rec : List (Diag n) → Diag n → List (Rew n) → Option (List (Rew n) × Rew n × Diag n))
    (As : List (Diag (n + 1))) (T : Diag (n + 1)) (rs : List (Rew (n + 1))) :
    Option (List (Rew (n + 1)) × Rew (n + 1) × Diag (n + 1)) := do
  let css : List (List (Cone (Rew n))) := rs.map fun r => show List (Cone (Rew n)) from r
  let slA ← As.mapM fun A => (Diag.slices sig A).toOption
  let slT ← (Diag.slices sig T).toOption
  let hit := ((css.flatMap targets).mergeSort (· ≤ ·)).eraseDups
  let mut pCones : List (List (Cone (Rew n))) := css.map fun _ => []
  let mut qCones : List (Cone (Rew n)) := []
  let mut mids : List (Nat × Cospan (Rew n)) := []
  for i in hit do
    let tc ← (Diag.cospans T)[i]?
    -- each rewrite's cone over `i`, or its identity at the source height `srcIndexAt`
    let entries : List (Option (Cone (Rew n)) × Nat) := css.map fun cs =>
      match (cs.zip (targets cs)).find? (·.2 = i) with
      | some (c, _) => (some c, c.index)
      | none => (none, srcIndexAt cs i)
    for (c?, _) in entries do
      if let some c := c? then
        let _ : DecidableEq (Rew n) := instDecEqRew n
        if c.body.target ≠ tc then none
    let parts : List (List (Diag n) × List (Rew n)) := (entries.zip slA).map fun ((c?, idx), sl) =>
      match c? with
      | some c => ((List.range c.body.source.length).map fun j => sl.getD (2 * (idx + j) + 1) default,
                   c.body.sing)
      | none => ([sl.getD (2 * idx + 1) default], [Rew.id n])
    let (ps, q, _) ← rec (parts.flatMap (·.1)) (slT.getD (2 * i + 1) default) (parts.flatMap (·.2))
    let mfwd ← factorizeFirst sig (slT.getD (2 * i) default) tc.fwd q
    let mbwd ← factorizeFirst sig (slT.getD (2 * i + 2) default) tc.bwd q
    let M : Cospan (Rew n) := ⟨mfwd, mbwd⟩
    mids := mids ++ [(i, M)]
    let mut rest := ps
    let mut newP : List (List (Cone (Rew n))) := []
    for (((c?, idx), sl), pc) in (entries.zip slA).zip pCones do
      let src := match c? with
        | some c => c.body.source
        | none => [tc]
      let body ← computedBody sig sl idx src M (rest.take src.length)
      rest := rest.drop src.length
      newP := newP ++ [pc ++ [⟨idx, body⟩]]
    pCones := newP
    let qb ← computedBody sig slT i [M] tc [q]
    qCones := qCones ++ [⟨i, qb⟩]
  let J := Diag.mk (Diag.src T) ((Diag.cospans T).zipIdx.map fun (c, i) =>
    match mids.find? (·.1 = i) with
    | some (_, M) => M
    | none => c)
  pure (pCones.map (sparseCones (n := n)), sparseCones qCones, J)

/-- **Sink factorisation**: rewrites `rᵢ : Aᵢ → T` factor as `pᵢ ≫ q` with `q : J → T`
(homotopy-rs `factorize_sink`); the result is `(ps, q, J)`.  For one rewrite this is
homotopy-rs `factorize2`. -/
def factorizeSink : (n : Nat) → List (Diag n) → Diag n → List (Rew n) →
    Option (List (Rew n) × Rew n × Diag n)
  | 0, As, T, rs => factorizeSink0 sig As T rs
  | n + 1, As, T, rs => factorizeSinkSucc sig n (factorizeSink n) As T rs

/-- Antipushout spans in `Δ` of a cospan of sizes `a → 1 ← b` (homotopy-rs
`antipushout_base`): pairs of monotone maps out of the span's apex. -/
def apBase : Nat → Nat → List (List Nat × List Nat)
  | 0, 1 => [([], [])]
  | 1, 0 => [([], [])]
  | 0, _ => []
  | _, 0 => []
  | 1, b => [(List.replicate b 0, List.range b)]
  | a, 1 => [(List.range a, List.replicate a 0)]
  | a + 1, b + 1 =>
    (apBase a (b + 1)).map (fun (h, k) => (h ++ [a], k ++ [b])) ++
    (apBase (a + 1) b).map (fun (h, k) => (h ++ [a], k ++ [b]))
termination_by a b => a + b

/-- Antipushout spans of a cospan `f : a → t ← b : g` of singular maps (homotopy-rs
`monotone::antipushout`), one target height at a time, in lexicographic order. -/
def apMono (fm gm : List Nat) (t : Nat) : List (List Nat × List Nat) :=
  let pre (m : List Nat) (j : Nat) : Nat × Nat := ((m.filter (· < j)).length, (m.filter (· = j)).length)
  (List.range t).foldl (fun acc j =>
    let (fs, fn) := pre fm j
    let (gs, gn) := pre gm j
    acc.flatMap fun (h, k) =>
      (apBase fn gn).map fun (hj, kj) => (h ++ hj.map (· + fs), k ++ kj.map (· + gs))) [([], [])]

/-- All choices, one from each list (in lexicographic order). -/
def product {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (product xss).map (x :: ·)

/-- Level zero of `antipushout`: the apex is the lower of the two points. -/
def antipushout0 (a b : Cell0) (f g : Rew0) : List (Cell0 × Rew0 × Rew0) :=
  if a = b then [(a, .id, .id)]
  else if a.gen.dim = b.gen.dim then []
  else if a.gen.dim < b.gen.dim then ((factorize0 sig searchS f g) []).map fun (k, _) => (a, .id, k)
  else ((factorize0 sig searchS g f) []).map fun (h, _) => (b, h, .id)

/-- A rewrite out of `s` into `tgt` with singular map `mono` and singular slices `sing`
(homotopy-rs `from_monotone_unlabelled`). -/
def fromMono {n : Nat} (s tgt : Diag (n + 1)) (mono : List Nat) (sing : List (Rew n)) :
    Option (Rew (n + 1)) := do
  let sl ← (Diag.slices sig s).toOption
  let bodies ← (Diag.cospans tgt).zipIdx.mapM fun (c, i) =>
    let start := (mono.filter (· < i)).length
    let len := (mono.filter (· = i)).length
    computedBody sig sl start (((Diag.cospans s).drop start).take len) c ((sing.drop start).take len)
  let _ : DecidableEq (Rew n) := instDecEqRew n
  pure (show List (Cone (Rew n)) from denseToSparse (Rew.id n) bodies)

/-- The apex of a span over `a` with singular map `mono` and slices `sᵢ → a` (homotopy-rs
`construct_source`): over each cospan of `a` hit by `mono`, the legs factor through the first
and last slice, and adjacent slices are joined by the first antipushout of the level below. -/
def constructSource {n : Nat} (rec : Diag n → Diag n → Diag n → Rew n → Rew n → List (Diag n × Rew n × Rew n))
    (a : Diag (n + 1)) (mono : List Nat) (hs : List (Rew n)) (ss : List (Diag n)) :
    Option (Diag (n + 1)) := do
  let sl ← (Diag.slices sig a).toOption
  let blocks ← (Diag.cospans a).zipIdx.mapM fun (c, ti) => do
    let start := (mono.filter (· < ti)).length
    let len := (mono.filter (· = ti)).length
    if len = 0 then pure [] else
    let first ← factorizeFirst sig (sl.getD (2 * ti) default) c.fwd (hs.getD start default)
    let mids ← (List.range (len - 1)).mapM fun u => do
      let si := start + u
      let (_, h, k) ← (rec (ss.getD si default) (ss.getD (si + 1) default) (sl.getD (2 * ti + 1) default)
        (hs.getD si default) (hs.getD (si + 1) default)).head?
      pure [h, k]
    let last ← factorizeFirst sig (sl.getD (2 * ti + 2) default) c.bwd (hs.getD (start + len - 1) default)
    let legs := first :: mids.flatten ++ [last]
    pure ((List.range len).map fun u => (⟨legs.getD (2 * u) default, legs.getD (2 * u + 1) default⟩ : Cospan (Rew n)))
  pure (Diag.mk (Diag.src a) blocks.flatten)

/-- Successor level of `antipushout`, given the level below. -/
def antipushoutSucc (n : Nat) (rec : Diag n → Diag n → Diag n → Rew n → Rew n → List (Diag n × Rew n × Rew n))
    (a b t : Diag (n + 1)) (f g : Rew (n + 1)) : List (Diag (n + 1) × Rew (n + 1) × Rew (n + 1)) :=
  match singData a f, singData b g, (Diag.slices sig a).toOption, (Diag.slices sig b).toOption,
      (Diag.slices sig t).toOption with
  | some (fm, fs), some (gm, gs), some slA, some slB, some slT =>
    (apMono fm gm (Diag.cospans t).length).flatMap fun (hm, km) =>
      if hm.isEmpty then
        -- the apex is the identity on the source of `t`; both legs insert every cospan
        let s := Diag.identity (Diag.src t)
        let ins (d : Diag (n + 1)) : Rew (n + 1) := show List (Cone (Rew n)) from
          (Diag.cospans d).map fun c => ⟨0, { source := [], target := c, reg := [c.bwd], sing := [] }⟩
        [(s, ins a, ins b)]
      else
        let spans := (hm.zip km).map fun (ai, bi) =>
          rec (slA.getD (2 * ai + 1) default) (slB.getD (2 * bi + 1) default)
            (slT.getD (2 * fm.getD ai 0 + 1) default) (fs.getD ai default) (gs.getD bi default)
        (product spans).filterMap fun sp => do
          let s ← constructSource sig rec a hm (sp.map (·.2.1)) (sp.map (·.1))
          let h ← fromMono sig s a hm (sp.map (·.2.1))
          let k ← fromMono sig s b km (sp.map (·.2.2))
          pure (s, h, k)
  | _, _, _, _, _ => []

/-- **Antipushout**: for `f : a → t ← b : g`, spans `a ← s → b` proposed as the pushout
squares over the cospan (homotopy-rs `antipushout`), in deterministic order. -/
def antipushout : (n : Nat) → Diag n → Diag n → Diag n → Rew n → Rew n → List (Diag n × Rew n × Rew n)
  | 0, a, b, _, f, g => antipushout0 sig a b f g
  | n + 1, a, b, t, f, g => antipushoutSucc sig n (antipushout n) a b t f g

/-! ## Base moves -/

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

/-- The anticontraction cone over cospan `c` (slices `R ← S → R'`), when one leg factors:
`hf ≫ e = c.fwd` (`fwdFactors`) or `hb ≫ e = c.bwd`.  The other leg is split as
`b' ≫ incl` (`factorizeSink`), and the first antipushout `X` of `e` and `incl` gives the two
source cospans `R → S' ← X → J ← R'` (or `R → J ← X → S' ← R'`) with singular slices
`[e, incl]` (or `[incl, e]`).  homotopy-rs `expand_propagate`, the `anticontraction` arms. -/
def anticontractCone {n : Nat} (c : Cospan (Rew n)) (R S R' : Diag n) (e : Rew n)
    (fwdFactors : Bool) (h : Rew n) : Option (ConeBody (Rew n)) := do
  let S' ← ((ops sig n).bwd e S).toOption
  if fwdFactors then
    let ([b'], incl, J) ← factorizeSink sig n [R'] S [c.bwd] | none
    let (X, ib, if_) ← (antipushout sig n S' J S e incl).head?
    computedBody sig [R, S', X, J, R'] 0 [⟨h, ib⟩, ⟨if_, b'⟩] c [e, incl]
  else
    let ([f'], incl, J) ← factorizeSink sig n [R] S [c.fwd] | none
    let (X, ib, if_) ← (antipushout sig n J S' S incl e).head?
    computedBody sig [R, J, X, S', R'] 0 [⟨f', ib⟩, ⟨if_, h⟩] c [incl, e]

/-- The largest dimensions of the generators in the sources and in the targets of a rewrite
(homotopy-rs `max_generator(Source)`, `max_generator(Target)`); `none` for an identity. -/
def maxDims : (n : Nat) → Rew n → Option Nat × Option Nat
  | 0, r => match (show Rew0 from r) with
    | .id => (none, none)
    | .step a b _ => (some a.gen.dim, some b.gen.dim)
  | n + 1, r =>
    let omax (l : List (Option Nat)) : Option Nat := l.foldl (fun m x => match m, x with
      | some a, some b => some (max a b)
      | none, x => x
      | m, none => m) none
    let cm (x : Cospan (Rew n)) : Option Nat :=
      omax [(maxDims n x.fwd).1, (maxDims n x.fwd).2, (maxDims n x.bwd).2, (maxDims n x.bwd).1]
    let cs : List (Cone (Rew n)) := r
    (omax ((cs.flatMap (·.body.source)).map cm), omax (cs.map (cm ·.body.target)))

/-- A homotopy (homotopy-rs `Rewrite::is_homotopy`): no generator in its targets has dimension
above `n`. -/
def isHomotopy (n : Nat) (r : Rew n) : Bool :=
  match (maxDims n r).2 with
  | some d => d ≤ n
  | none => true

/-- A redundant rewrite: every target point it reaches is zero-oriented (homotopy-rs
`Rewrite::is_redundant`; the same test as `Contract.redundant`). -/
def redundantR : (n : Nat) → Rew n → Bool
  | 0, r => match (show Rew0 from r) with
    | .id => true
    | .step _ b _ => b.ori == .zero
  | n + 1, r => (show List (Cone (Rew n)) from r).all fun c =>
      (c.body.sing ++ c.body.reg).all (redundantR n)

/-- Lift an expansion `e : S' → Sᵢ` of the singular slice `Sᵢ` of `d` to `d`, by factorising
both legs of cospan `i` through `e`.  When no pair of factorisations exists, but one leg
factors, the expansion propagates by anticontraction (`anticontractCone`); when neither arm
applies and both legs are homotopies, by inserting a bubble.  The choice of arm does not
depend on the strategy: a replayed branch factors both legs exactly when the search found such
a pair, and a bubble is replayed only from its own recorded choice.  With
`anticontract := false` the anticontraction arm is skipped (homotopy-rs `expand_propagate`
with `anticontraction = false`, as `contract_in_path` calls it). -/
def expandPropagate (S : Strategy) (smooth : Bool) {n : Nat} (d : Diag (n + 1)) (i : Nat)
    (e : Rew n) (anticontract : Bool := true) : ND (Rew (n + 1)) := do
  let some c := (Diag.cospans d)[i]? | ND.fail
  let sl ← ND.lift (Diag.slices sig d)
  let R := sl.getD (2 * i) default
  let S₀ := sl.getD (2 * i + 1) default
  let R' := sl.getD (2 * i + 2) default
  let _ : DecidableEq (Rew n) := instDecEqRew n
  let cone (body : ConeBody (Rew n)) : Rew (n + 1) :=
    if isIdBody (Rew.id n) body then Rew.id (n + 1) else show Rew (n + 1) from [⟨i, body⟩]
  let both : ND (Rew (n + 1)) := do
    let hf ← factorize sig S n R c.fwd e
    let hb ← factorize sig S n R' c.bwd e
    -- smoothing (homotopy-rs `normalize`): a redundant new cospan is removed (a unit cone)
    if smooth && decide (hf = hb) && redundantR n hf then
      pure (cone { source := [], target := c, reg := [c.fwd], sing := [] })
    else
      pure (cone { source := [⟨hf, hb⟩], target := c, reg := [c.fwd, c.bwd], sing := [e] })
  let anti (fwdFactors : Bool) : ND (Rew (n + 1)) := do
    let h ← factorize sig S n (if fwdFactors then R else R') (if fwdFactors then c.fwd else c.bwd) e
    match anticontractCone sig c R S₀ R' e fwdFactors h with
    | some body => pure (cone body)
    | none => ND.fail
  let bubble : ND (Rew (n + 1)) := do
    let src : List (Cospan (Rew n)) := [⟨c.fwd, e⟩, ⟨e, c.bwd⟩]
    if src.any (fun x => decide (x.fwd = x.bwd) && redundantR n x.fwd) then ND.fail
    else if isHomotopy n c.fwd && isHomotopy n c.bwd then
      let _ ← S.choose [()]
      pure (cone { source := src, target := c, reg := [c.fwd, e, c.bwd], sing := [Rew.id n, Rew.id n] })
    else ND.fail
  fun br => match both br with
    | [] => match (if anticontract then anti true br ++ anti false br else []) with
      | [] => bubble br
      | rs => rs
    | rs => rs

/-- A base move: split at `(Sᵢ, Sⱼ)` or remove a matching pair at `(Rᵢ, Rⱼ)`. -/
def expandBase {m : Nat} (d : Diag (m + 2)) (pt : Height × Height) (forward : Bool) :
    Except EErr (Rew (m + 2)) :=
  match pt with
  | (.singular h₀, .singular h₁) => expandBaseSingular d h₀ h₁ forward
  | (.regular h₀, .regular h₁) => expandBaseRegular d h₀ h₁ forward
  | _ => throw .wrongLocation

/-- Expand at `pt` inside the slice at `path` (outermost first; every step must be singular),
propagating outwards. -/
def expandIn (S : Strategy) (smooth : Bool) : (n : Nat) → Diag (n + 1) → List Height → Height × Height → Bool →
    ND (Rew (n + 1))
  | 0, _, [], _, _ => ND.fail
  | _ + 1, d, [], pt, fw => ND.lift (expandBase d pt fw)
  | 0, _, _ :: _, _, _ => ND.fail
  | n + 1, d, h :: rest, pt, fw => match h with
    | .singular i => do
      let sl ← ND.lift (Diag.slices sig d)
      let some s := sl[2 * i + 1]? | ND.fail
      let e ← expandIn S smooth n s rest pt fw
      expandPropagate sig S smooth d i e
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
    (forward : Bool) (bound : Nat := 16) (smooth : Bool := false) : List (Rew (n + 1) × List Nat) :=
  ((expandIn sig searchS smooth n t path pt forward []).filter fun (w, _) => checkExpand sig t w).take bound

/-- **Replay**: rebuild the expansion from its branch, taking exactly the recorded choices. -/
def expandReplay {n : Nat} (t : Diag (n + 1)) (path : List Height) (pt : Height × Height)
    (forward : Bool) (branch : List Nat) (smooth : Bool := false) : Option (Rew (n + 1)) :=
  match (expandIn sig replayS smooth n t path pt forward branch).find? (·.2.isEmpty) with
  | some (w, _) => if checkExpand sig t w then some w else none
  | none => none

end Diagram.Internal.Expand
