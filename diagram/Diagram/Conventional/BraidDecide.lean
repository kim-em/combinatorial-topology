module

public meta import Diagram.Conventional.PlanarDecide
public import Diagram.Conventional.PlanarDecide
public meta import Diagram.Theory.Decide.BraidGroup
public import Diagram.Theory.Decide.BraidGroup
public meta import Diagram.Theory.Decide.BraidCat
public import Diagram.Theory.Decide.BraidCat

/-!
# Deciding equality of braids with crossings of both signs (PLAN §7.2 N5)

`decideBraidWords lhs rhs` applies when, after expanding crossings of compound strands
(`expandAll`), both sides are composites of crossings of single strands, of either sign: words in
the braid group `B_n`.

* **Refutation.** Artin's action on the free group is computed for both words
  (`Diagram.Decide.BraidGroup.refutes`).  If it differs, the sides are different braids
  (`BraidGroup.not_equiv_of_refutes`): they are not equal in the free braided monoidal category.
* **Proof.** Otherwise the sides are made positive by Garside's method, as moves on the words.
  First inverse pairs `σ^± ⋯ σ^∓` separated only by far crossings cancel
  (`freeReduce`).  Below each side `w`, `Δᴷ ≫ Δ⁻ᴷ` is inserted (pairs `σ ≫ σ⁻¹`, `insertAt`),
  where `Δ` is the half twist and `K` the larger number of inverse crossings of the two sides.
  Then each inverse crossing, last first, absorbs one `Δ`: the `Δ` moves up past the positive
  crossings below it (`σₓ ≫ Δ = Δ ≫ σₙ₋₂₋ₓ`, one Matsumoto rewrite of a reduced word of `Δ` per
  crossing), is rewritten to begin with `σᵢ`, and `σᵢ⁻¹ ≫ σᵢ` cancels.  The positive parts above
  the common `Δ⁻ᴷ` are put in left normal form (`leftNormal`), by far commutation and
  Yang–Baxter moves only (`exchangeLayers`, `ybRule`); equal normal forms are the same word, and
  the two sides are joined by coherence.

  The moves are recorded (`BraidCat.Move`), not replayed: each side is equal by coherence to its
  word as a morphism on its strands (`BraidCat.wordHom`, unfolded by `wordHomE`), and the kernel
  checks in one evaluation that the moves take both words to the same word
  (`BraidCat.wordHom_heq_of_check`).  The strands may carry different objects.  With
  `set_option diagram.braidReflect false`, every move is instead a proved rewrite of the
  expression (`GState`).

The normal forms agree whenever the braids are equal: equal actions give equal braids (Artin's
theorem), positive words equal in `B_n` are equal in `B⁺` (Garside's theorem), and the left normal
form is unique in `B⁺`.  None of these theorems is formalised; they are not needed for soundness,
since a positive answer is a kernel-checked proof and a negative one is checked by the proved
`refutes`.  If the normal forms differ although the actions agree, the answer is inconclusive.
The cost is polynomial in the length of the words and in `K` times the length of `Δ`.

`braidNormalize?` (`side normalize braided`) rewrites one braid to Garside's normal form
`Δᵖ ≫ A₁ ≫ ⋯ ≫ Aᵣ`, in canonical words, by the same moves, and displays it in layers.
-/

public meta section

namespace Diagram.Conventional

open Lean Meta
open Diagram.Decide
open Diagram.Tactic.MathlibCompat (objWires)

/-- The signed word of a layered diagram, if every layer is a crossing of single strands. -/
def braidWord? (D : LDiagram) : MetaM (Option (List BraidGroup.Letter)) := do
  let mut w := #[]
  for ℓ in D.layers do
    let some c ← crossing? ℓ.atom | return none
    unless (← objWires c.A).length == 1 && (← objWires c.B).length == 1 do return none
    w := w.push (ℓ.left.length, c.inv)
  return some w.toList

/-- A reduced word for the permutation `a` (in the convention of `wordPerm`). -/
partial def reducedWord (a : Array Nat) : List Nat :=
  match (List.range (a.size - 1)).find? fun k => a[k]! > a[k + 1]! with
  | none => []
  | some k => reducedWord ((a.set! k a[k + 1]!).set! (k + 1) a[k]!) ++ [k]

/-- The half twist on `n` strands: `σ₀ (σ₁σ₀) (σ₂σ₁σ₀) ⋯`. -/
def halfTwist (n : Nat) : List Nat :=
  (List.range n).flatMap fun k => (List.range k).reverse

/-- The state of a Garside reduction: the expression, the proof from the start, its word, and
the moves made.  With `replay := false` only the word and the moves are kept (`BraidCat.Move`,
for the reflective proof); the expression is not rewritten. -/
structure GState where
  e : Expr
  pf : Expr
  w : Array BraidGroup.Letter
  ms : Array BraidCat.Move := #[]
  replay : Bool := true

/-- Record a move with the new word, without rewriting the expression. -/
def GState.record (s : GState) (m : BraidCat.Move) (w : Array BraidGroup.Letter) : GState :=
  { s with w, ms := s.ms.push m }

/-- Record a proved step `e = e'` with the new word. -/
def GState.step (s : GState) (r : Expr × Expr) (w : Array BraidGroup.Letter) : MetaM GState :=
  return { s with e := r.1, pf := ← mkEqTrans s.pf r.2, w }

/-- Check that the recorded word is the word of the expression. -/
def GState.check (s : GState) : MetaM Unit := do
  unless s.replay do return
  unless (← braidWord? (← reify s.e)) == some s.w.toList do
    throwError "diagram: internal error: the braid word {s.w} is not the word of{indentExpr s.e}"

/-- Insert `σₚ ≫ σₚ⁻¹` (or `σₚ⁻¹ ≫ σₚ` with `inv`) below the first `k` layers. -/
def GState.insertPair (s : GState) (k p : Nat) (inv : Bool := false) : MetaM GState := do
  unless s.replay do
    return s.record (.insert k p inv)
      ((s.w.extract 0 k ++ #[(p, inv), (p, !inv)]) ++ s.w.extract k s.w.size)
  let W ← (← reify s.e).boundaryWires k
  let (A, B) := if inv then (W[p + 1]!, W[p]!) else (W[p]!, W[p + 1]!)
  let β ← mkAppM ``CategoryTheory.BraidedCategory.braiding #[A, B]
  let rule ← mkEqSymm (← mkAppM (if inv then ``CategoryTheory.Iso.inv_hom_id
    else ``CategoryTheory.Iso.hom_inv_id) #[β])
  let w := (s.w.extract 0 k ++ #[(p, inv), (p, !inv)]) ++ s.w.extract k s.w.size
  s.step (← insertAt s.e k rule (some p)) w

/-- Cancel the letters `i, i + 1` (0-based), `σ⁻¹ ≫ σ` or `σ ≫ σ⁻¹`. -/
def GState.cancel (s : GState) (i : Nat) : MetaM GState := do
  unless s.replay do return s.record (.cancel i) (s.w.extract 0 i ++ s.w.extract (i + 2) s.w.size)
  let D ← reify s.e
  let some c ← crossing? D.layers[i]!.atom | throwError "diagram: internal error: not a crossing"
  let β ← mkAppM ``CategoryTheory.BraidedCategory.braiding #[c.A, c.B]
  let rule ← mkAppM (if c.inv then ``CategoryTheory.Iso.inv_hom_id
    else ``CategoryTheory.Iso.hom_inv_id) #[β]
  let w := s.w.extract 0 i ++ s.w.extract (i + 2) s.w.size
  s.step (← rewriteBlock s.e (i + 1) (i + 2) rule) w

/-- Apply a braid move (`PermBraid.BraidMove`, at an absolute 0-based position). -/
def GState.move (s : GState) (m : BraidMove) : MetaM GState := do
  let w := s.w
  unless s.replay do
    return match m with
      | .comm i => s.record (.comm i) ((w.set! i w[i + 1]!).set! (i + 1) w[i]!)
      | .yb i => s.record (.yb i)
          (((w.set! i w[i + 1]!).set! (i + 1) w[i]!).set! (i + 2) w[i + 1]!)
  match m with
  | .comm i => s.step (← exchangeLayers s.e (i + 1)) ((w.set! i w[i + 1]!).set! (i + 1) w[i]!)
  | .yb i =>
    let r ← rewriteBlock s.e (i + 1) (i + 3) (← ybRule (← reify s.e) (i + 1) (w[i]!.1 < w[i + 1]!.1))
    s.step r (((w.set! i w[i + 1]!).set! (i + 1) w[i]!).set! (i + 2) w[i + 1]!)

/-- Rewrite the positive reduced word at letters `o ..< o + target.length` to `target`, a reduced
word of the same permutation (Matsumoto). -/
def GState.rewriteReduced (s : GState) (n o : Nat) (target : List Nat) : MetaM GState := do
  let u := ((s.w.extract o (o + target.length)).toList.map (·.1))
  if u == target then return s
  unless wordPerm n u == wordPerm n target do
    throwError "diagram: internal error: {u} and {target} are not words of one permutation"
  let some ms := braidMoves u target o
    | throwError "diagram: internal error: no braid moves from {u} to {target}"
  let mut s := s
  for m in ms do s ← s.move m
  return s

/-- Bring the letter `x`, a possible first letter of the positive reduced word at letters
`o ..< o + len`, to its front (`moveFront`, the constructive step of Matsumoto's theorem). -/
def GState.toFront (s : GState) (o len x : Nat) : MetaM GState := do
  let u := (s.w.extract o (o + len)).toList.map (·.1)
  let some (ms, _) := moveFront x u o
    | throwError "diagram: internal error: {x} does not begin a reduced word of {u}"
  let mut s := s
  for m in ms do s ← s.move m
  return s

/-- Bring the letter `x`, a possible last letter of the positive reduced word at letters
`o ..< o + len`, to its end (`moveFront` on the reversed word). -/
def GState.toBack (s : GState) (o len x : Nat) : MetaM GState := do
  let u := (s.w.extract o (o + len)).toList.map (·.1)
  let some (ms, _) := moveFront x u.reverse 0
    | throwError "diagram: internal error: {x} does not end a reduced word of {u}"
  let mut s := s
  for m in ms do
    s ← s.move <| match m with
      | .comm i => .comm (o + len - 2 - i)
      | .yb i => .yb (o + len - 3 - i)
  return s

/-- Cancel inverse pairs `σₚ^± ⋯ σₚ^∓` whose letters in between are far from `p`, after moving
them together by far commutation, until there are none. -/
def GState.freeReduce (s : GState) : MetaM GState := do
  let mut s := s
  for _ in [0:s.w.size] do
    let pair? := (List.range s.w.size).findSome? fun i =>
      let (p, b) := s.w[i]!
      let far := fun (q : Nat) => p + 2 ≤ q || q + 2 ≤ p
      ((List.range s.w.size).drop (i + 1)).find? (fun j => !far s.w[j]!.1) |>.bind fun j =>
        if s.w[j]! == (p, !b) then some (i, j) else none
    let some (i, j) := pair? | return s
    -- Move letter `j` up to `i + 1`, then cancel.
    let mut k := j
    while k > i + 1 do
      k := k - 1
      s ← s.move (.comm k)
    s ← s.cancel i
  return s

/-- Make the word positive: insert `Δᴷ ≫ Δ⁻ᴷ` at the bottom and let each inverse crossing absorb
one `Δ`.  Returns the state and the length of the positive part, which is followed by the `K`
inverse half twists. -/
def garside (s : GState) (n K : Nat) : MetaM (GState × Nat) := do
  let δ := halfTwist n
  let N := δ.length
  let w := s.w.toList
  let mut s := s
  let L := w.length
  for c in [0:K] do
    for t in [0:N] do
      s ← s.insertPair (L + c * N + t) δ[t]!
  let mut m := L
  for _ in [0:K] do
    let some j := (List.range m).reverse.find? fun j => s.w[j]!.2 | break
    -- Move the first half twist (at `m`) up past the positive letters `j + 1 ..< m`.
    let mut t := m
    while t > j + 1 do
      t := t - 1
      let x := s.w[t]!.1
      let k := n - 2 - x
      -- `σₓ ≫ Δ = σₓ ≫ R ≫ σₖ`, and `σₓ ≫ R` is again a reduced word of `Δ`.
      s ← s.toBack (t + 1) N k
    -- Rewrite it to begin with `σᵢ` and cancel `σᵢ⁻¹ ≫ σᵢ`.
    let i := s.w[j]!.1
    s ← s.toFront (j + 1) N i
    s ← s.cancel j
    m := m + N - 2
  return (s, m + (K - (w.filter (·.2)).length) * N)

/-- Does the permutation braid `b` have a reduced word beginning with `σₛ`?  (In `b`, the value
`s + 1` comes before `s`.) -/
def startsWith (b : Array Nat) (s : Nat) : Bool :=
  (b.findIdx? (· == s + 1)).getD 0 < (b.findIdx? (· == s)).getD 0

/-- Does the permutation braid `a` have a reduced word ending with `σₛ`? -/
def endsWith (a : Array Nat) (s : Nat) : Bool := a[s]! > a[s + 1]!

/-- Rewrite the positive word at letters `0 ..< m` to its left (greedy) normal form, in which the
word is a product of permutation braids `A₁ ⋯ Aᵣ`, each pair left-weighted: every letter that
can begin `Aᵢ₊₁` can end `Aᵢ`.  Each factor is finally written as its canonical reduced word
(`reducedWord`).  Every step is a Matsumoto rewrite of one factor (`rewriteReduced`), so the
proof uses far commutation and Yang–Baxter only.  Returns the state and the factors'
permutations; by the uniqueness of the left normal form (Garside, Thurston), equal elements of
`B⁺` give the same factors and therefore the same word. -/
def leftNormal (s : GState) (n m : Nat) : MetaM (GState × List (Array Nat)) := do
  let mut s := s
  let mut fl : Array Nat := Array.replicate m 1
  let perm (s : GState) (o ℓ : Nat) : Array Nat :=
    wordPerm n ((s.w.extract o (o + ℓ)).toList.map (·.1))
  let mut changed := true
  let mut rounds := 0
  while changed do
    changed := false
    rounds := rounds + 1
    if rounds > 10 * m * n + 10 then throwError "diagram: internal error: left normal form"
    let mut i := 0
    while i + 1 < fl.size do
      let o := (fl.extract 0 (i + 1)).foldl (· + ·) 0
      let a := perm s (o - fl[i]!) fl[i]!
      let b := perm s o fl[i + 1]!
      match (List.range (n - 1)).find? fun x => startsWith b x && !endsWith a x with
      | some x =>
        s ← s.toFront o fl[i + 1]! x
        fl := (fl.set! i (fl[i]! + 1)).set! (i + 1) (fl[i + 1]! - 1)
        if fl[i + 1]! == 0 then fl := fl.eraseIdx! (i + 1)
        changed := true
      | none => i := i + 1
  let mut o := 0
  let mut out := #[]
  for ℓ in fl do
    let p := perm s o ℓ
    s ← s.rewriteReduced n o (reducedWord p)
    out := out.push p
    o := o + ℓ
  return (s, out.toList)

/-- The Garside reduction and left normal form of both sides: the states, the lengths of the
positive parts and their factors. -/
def garsideBoth (l r : Expr) (n : Nat) (wl wr : List BraidGroup.Letter) (replay : Bool) :
    MetaM (GState × GState × Nat × Nat × List (Array Nat) × List (Array Nat)) := do
  let sl ← GState.freeReduce { e := l, pf := ← mkEqRefl l, w := wl.toArray, replay }
  let sr ← GState.freeReduce { e := r, pf := ← mkEqRefl r, w := wr.toArray, replay }
  let K := max (sl.w.filter (·.2)).size (sr.w.filter (·.2)).size
  let (sl, ml) ← garside sl n K
  let (sr, mr) ← garside sr n K
  let (sl, fl) ← leftNormal sl n ml
  let (sr, fr) ← leftNormal sr n mr
  return (sl, sr, ml, mr, fl, fr)

register_option diagram.braidReflect : Bool := {
  defValue := true
  descr := "diagram tactics: prove braid identities by the reflective certificate \
    (BraidCat.check) instead of replaying every braid move"
}

/-! ### The reflective proof

`BraidCat.wordHom w c` is the word `w` on the strands `c`.  A side whose word is `w` is equal,
by coherence, to `𝟙 X ⊗≫ E ⊗≫ 𝟙 Y`, where `E` is `wordHom w c` unfolded (`wordHomE`); two such
words are related by the recorded moves, which the kernel checks in one evaluation
(`BraidCat.wordHom_heq_of_check`). -/

open CategoryTheory MonoidalCategory in
/-- `BraidCat.tens c`, unfolded. -/
def tensE (unit : Expr) : List Expr → MetaM Expr
  | [] => pure unit
  | a :: l => do mkAppM ``MonoidalCategoryStruct.tensorObj #[a, ← tensE unit l]

/-- `BraidCat.swapAt` on strands. -/
def swapAtL : Nat → List Expr → List Expr
  | 0, a :: b :: l => b :: a :: l
  | p + 1, a :: l => a :: swapAtL p l
  | _, l => l

open CategoryTheory MonoidalCategory in
/-- `BraidCat.crossAt p s c`, unfolded (in range only). -/
def crossAtE (unit : Expr) : Nat → Bool → List Expr → MetaM Expr
  | 0, s, a :: b :: l => do
    let T ← tensE unit l
    let α₁ ← mkAppM ``Iso.inv #[← mkAppM ``MonoidalCategoryStruct.associator #[a, b, T]]
    let σ ← if s then mkAppM ``Iso.inv #[← mkAppM ``BraidedCategory.braiding #[b, a]]
      else mkAppM ``Iso.hom #[← mkAppM ``BraidedCategory.braiding #[a, b]]
    let σT ← mkAppM ``MonoidalCategoryStruct.whiskerRight #[σ, T]
    let α₂ ← mkAppM ``Iso.hom #[← mkAppM ``MonoidalCategoryStruct.associator #[b, a, T]]
    mkAppM ``CategoryStruct.comp #[α₁, ← mkAppM ``CategoryStruct.comp #[σT, α₂]]
  | p + 1, s, a :: l => do
    mkAppM ``MonoidalCategoryStruct.whiskerLeft #[a, ← crossAtE unit p s l]
  | _, _, _ => throwError "diagram: internal error: a crossing out of range"

open CategoryTheory in
/-- `BraidCat.wordHom w c`, unfolded. -/
def wordHomE (unit : Expr) : List BraidGroup.Letter → List Expr → MetaM Expr
  | [], c => do mkAppM ``CategoryStruct.id #[← tensE unit c]
  | (p, s) :: w, c => do
    mkAppM ``CategoryStruct.comp #[← crossAtE unit p s c, ← wordHomE unit w (swapAtL p c)]

/-- A move as an expression. -/
def moveE : BraidCat.Move → Expr
  | .comm i => mkApp (mkConst ``BraidCat.Move.comm) (toExpr i)
  | .yb i => mkApp (mkConst ``BraidCat.Move.yb) (toExpr i)
  | .cancel i => mkApp (mkConst ``BraidCat.Move.cancel) (toExpr i)
  | .insert i p s => mkApp3 (mkConst ``BraidCat.Move.insert) (toExpr i) (toExpr p) (toExpr s)

/-- A list of moves as an expression. -/
def movesE (ms : Array BraidCat.Move) : Expr :=
  ms.foldr (fun m acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``BraidCat.Move) (moveE m) acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``BraidCat.Move))

open CategoryTheory MonoidalCategory in
/-- For braids from `X` to `Y` on the strands `c`, with words `wl`, `wr` that the moves `msl`,
`msr` take to the same word: `L = 𝟙 X ⊗≫ El ⊗≫ 𝟙 Y`, `R` likewise, and a proof of `L = R` by one
kernel evaluation of `BraidCat.check`. -/
def reflectWords (X Y : Expr) (c : List Expr) (wl wr : List BraidGroup.Letter)
    (msl msr : Array BraidCat.Move) : MetaM (Expr × Expr × Expr) := do
  let some a := c.head? | throwError "diagram: internal error: no strands"
  let C ← inferType a
  let unit ← mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[C, none, none]
  let El ← wordHomE unit wl c
  let Er ← wordHomE unit wr c
  let n := c.length
  let wE (w : List BraidGroup.Letter) : Expr := toExpr w
  let chk := mkAppN (mkConst ``BraidCat.check) #[toExpr n, movesE msl, movesE msr, wE wl, wE wr]
  let hchk ← mkAuxTheorem (← mkEq chk (toExpr true))
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true))
  let cE ← mkListLit C c
  let heq ← mkAppOptM ``BraidCat.wordHom_heq_of_check
    #[C, none, none, none, toExpr n, movesE msl, movesE msr, wE wl, wE wr, hchk, cE,
      ← mkEqRefl (toExpr n)]
  let eqE ← mkExpectedTypeHint (← mkAppM ``eq_of_heq #[heq]) (← mkEq El Er)
  let conj (E : Expr) : MetaM Expr := do
    mkAppM ``monoidalComp #[← mkAppM ``monoidalComp #[← mkAppM ``CategoryStruct.id #[X], E],
      ← mkAppM ``CategoryStruct.id #[Y]]
  let ty ← inferType El
  let pLR ← withLocalDeclD `E ty fun E => do mkCongrArg (← mkLambdaFVars #[E] (← conj E)) eqE
  return (← conj El, ← conj Er, pLR)

/-- A proof of `l = r` for braids on the strands `c` (`reflectWords`), joined to the sides by
coherence. -/
def reflectBraid (l r : Expr) (c : List Expr) (wl wr : List BraidGroup.Letter)
    (msl msr : Array BraidCat.Move) : MetaM Expr := do
  let (X, Y) ← homEnds l
  let (L, R, pLR) ← reflectWords X Y c wl wr msl msr
  mkEqTrans (← mkEqTrans (← proveCoherent l L) pLR) (← proveCoherent R r)

/-- Decide `lhs = rhs` when both sides are braids of single strands (`none` otherwise). -/
def decideBraidWords (lhs rhs : Expr) : MetaM (Option Decision) := do
  let (l, pl) ← expandAll lhs
  let (r, pr) ← expandAll rhs
  let Dl ← reify l
  let Dr ← reify r
  let some wl ← braidWord? Dl | return none
  let some wr ← braidWord? Dr | return none
  let n := (← wiresOf Dl.src).length
  if BraidGroup.refutes wl wr then
    return some <| .refuted m!"the two sides are different braids: Artin's action on the free \
      group differs (checked by `Diagram.Decide.BraidGroup.not_equiv_of_refutes`), so they are \
      not equal in the free braided monoidal category"
  let (sl, sr, ml, mr, fl, fr) ← garsideBoth l r n wl wr (replay := false)
  unless fl == fr && sl.w.extract 0 ml == sr.w.extract 0 mr do
    return some <| .inconclusive m!"the braids act equally on the free group, but their \
      positive forms have different left normal forms"
  if n ≥ 2 && diagram.braidReflect.get (← getOptions) then
    let c ← wiresOf Dl.src
    let pf ← reflectBraid l r c wl wr sl.ms sr.ms
    return some (.equal (← mkEqTrans (← mkEqTrans pl pf) (← mkEqSymm pr)))
  let (sl, sr, _, _, _, _) ← garsideBoth l r n wl wr (replay := true)
  sl.check; sr.check
  let pc ← proveCoherent sl.e sr.e
  let pf ← mkEqTrans (← mkEqTrans pl sl.pf) pc
  return some (.equal (← mkEqTrans (← mkEqTrans pf (← mkEqSymm sr.pf)) (← mkEqSymm pr)))

/-- The canonical form of a braid of single strands: `Δᵖ ≫ A₁ ≫ ⋯ ≫ Aᵣ` with `p ∈ ℤ` (a power
of the canonical reduced word of `Δ`, or of its inverse) and `A₁ ⋯ Aᵣ` the left normal form of a
positive braid without a factor `Δ`, each factor its canonical reduced word.  This is Garside's
normal form of the braid group, unique for each braid (not formalised).  Starting from the
Garside reduction `P ≫ Δ⁻ᴷ` (`garside`) and the left normal form `Δᵃ ≫ A` of `P`, each `Δ⁻¹`
moves up past `A` (`σₓ ≫ Δ⁻¹ = Δ⁻¹ ≫ σₙ₋₂₋ₓ`, a cancellation and an insertion per crossing),
and `min a K` pairs `Δ ≫ Δ⁻¹` cancel.  Returns `none` if `e` is not a braid of single strands. -/
def braidNormalize? (e : Expr) (replay : Bool := false) : MetaM (Option (Expr × Expr)) := do
  let (e₁, p₁) ← expandAll e
  let D ← reify e₁
  let some w ← braidWord? D | return none
  let n := (← wiresOf D.src).length
  if n < 2 then return none
  let s ← GState.freeReduce { e := e₁, pf := ← mkEqRefl e₁, w := w.toArray, replay }
  let K := (s.w.filter (·.2)).size
  let (s, m) ← garside s n K
  let (s, fs) ← leftNormal s n m
  let permΔ := wordPerm n (halfTwist n)
  let δ := reducedWord permΔ
  let N := δ.length
  let a := (fs.takeWhile (· == permΔ)).length
  let lenA := m - a * N
  -- Move each `Δ⁻¹`, the first one at `m`, up past the `lenA` letters of `A` above it.
  let mut s := s
  for c in [0:K] do
    let mut t := a * N + c * N + lenA
    while t > a * N + c * N do
      t := t - 1
      let x := s.w[t]!.1
      let k := n - 2 - x
      -- `σₓ ≫ Δ⁻¹ = σₓ ≫ σₓ⁻¹ ≫ R⁻ = R⁻ = (R⁻ ≫ σₖ⁻¹) ≫ σₖ`.
      s ← s.toFront (t + 1) N x
      s ← s.cancel t
      s ← s.insertPair (t + N - 1) k (inv := true)
  -- Now `Δᵃ ≫ Δ⁻ᴷ ≫ A'`: cancel `min a K` pairs at the junction.
  let c := min a K
  for r in [0:c] do
    let j := (a - r) * N
    s ← s.rewriteReduced n j δ.reverse
    for i in [0:N] do
      s ← s.cancel (j - 1 - i)
  let a' := a - c
  let K' := K - c
  -- Canonical words: `δ` for each `Δ`, `δ.reverse` for each `Δ⁻¹`, `reducedWord` for each factor.
  for i in [0:K'] do
    s ← s.rewriteReduced n (a' * N + i * N) δ.reverse
  let mut o := a' * N + K' * N
  for p in fs.drop a do
    let ℓ := (reducedWord p).length
    s ← s.rewriteReduced n o (reducedWord (wordPerm n
      ((s.w.extract o (o + ℓ)).toList.map (·.1))))
    o := o + ℓ
  s.check
  unless replay do
    -- The canonical word `s.w`, displayed in layers; the proof by reflection.
    let c ← wiresOf D.src
    let (X, Y) ← homEnds e₁
    let (L, R, pLR) ← reflectWords X Y c w s.w.toList s.ms #[]
    let DR ← reify R
    let disp ← glue DR.src DR.tgt (← DR.layers.toList.mapM (·.toExpr))
    let pf ← mkEqTrans (← mkEqTrans (← proveCoherent e₁ L) pLR) (← proveCoherent R disp)
    return some (disp, ← mkEqTrans p₁ pf)
  return some (s.e, ← mkEqTrans p₁ s.pf)

/-- Decide `lhs = rhs` in `braided`: braids of single strands by `decideBraidWords`, otherwise
`decideLayered` with the crossings of the sign of the first one. -/
def decideBraided (lhs rhs : Expr) : MetaM Decision := do
  if let some d ← decideBraidWords lhs rhs then return d
  decideLayered lhs rhs (some (← crossingSign lhs))

/-- `side normalize braided`: the canonical form of a braid of single strands
(`braidNormalize?`), otherwise the least diagram of its class (`planarNormalize`). -/
def braidedNormalize (e : Expr) : MetaM (Expr × Expr) := do
  if let some r ← braidNormalize? e (replay := !diagram.braidReflect.get (← getOptions)) then
    return r
  planarNormalize e (braid := true)

end Diagram.Conventional
