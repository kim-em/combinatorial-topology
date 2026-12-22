module

public import Diagram.Typing.Decode

/-!
# Diagram.Typing.Nbhd — minimal neighbourhoods of points in dense diagrams

Dorn's minimal neighbourhood `A//p` (`anc.tex:5867`, note 06 §2.6) for dense diagrams over
any level `L`, built levelwise.  An *embedding* of a dense `n`-diagram is a tree `Emb`:

* `pt` at level zero (the whole point);
* `win lo hi ss` at a successor level: the regular endpoints `lo ≤ hi` of a window in the
  top zigzag and one embedding per height `2lo, 2lo+1, …, 2hi` of the window.

`restrict X E` is the sub-diagram cut out by `E`.  `pullback f E` pulls an embedding of the
codomain of a dense map back to its domain, with the restricted map.  A window `[a, b]` of
regular endpoints pulls back to `[reg a, reg b]`; a singular height `j` of the domain takes
the pullback along its component `singC j`, a regular height hit by the regular map takes
the pullback along the regular component, and a regular height inside a fibre over `t`
takes the pullback along `fwd ≫ singC` (pulled back in two steps).

`nbhd X p` is the neighbourhood embedding of the point `p` (outermost height first): at a
regular height the window is that single slice; at a singular height `j` it is the cospan
`[j, j+1]`, with the singular slice's neighbourhood and its pullbacks along both legs.
This uses the point `p` itself in every restriction (the reading of `anc.tex:7660`, not the
`//ip_g` typo flagged in note 06).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core

/-- An embedding tree. -/
inductive Emb where
  | pt
  | win (lo hi : Nat) (ss : List Emb)
  deriving Repr, Inhabited

/-- Operations of one level: restriction, pullback along maps, neighbourhoods. -/
structure NbOps (L : Level) where
  restrict : L.Obj → Emb → Option L.Obj
  pullback : L.Mor → Emb → Option (Emb × L.Mor)
  nbhd : L.Obj → List Height → Option Emb

/-- Level zero: points are their own neighbourhoods. -/
def NbOps.base (L : Level) : NbOps L where
  restrict a e := match e with | .pt => some a | _ => none
  pullback f e := match e with | .pt => some (.pt, f) | _ => none
  nbhd _ p := match p with | [] => some .pt | _ => none

variable {L : Level}

/-- `List.get?` with a `Fin`-free index. -/
def nthO {α : Type} (l : List α) (i : Nat) : Option α := l[i]?

/-- Restriction of a zigzag to an embedding. -/
def restrictZ (O : NbOps L) (X : Zigzag L) : Emb → Option (Zigzag L)
  | .pt => none
  | .win lo hi ss => do
    if hi < lo ∨ X.len < hi ∨ ss.length ≠ 2 * (hi - lo) + 1 then none else
    let n := hi - lo
    let regs ← (List.range (n + 1)).mapM fun i => do
      let x ← if h : lo + i < X.len + 1 then some (X.reg ⟨lo + i, h⟩) else none
      O.restrict x (← nthO ss (2 * i))
    let sings ← (List.range n).mapM fun j => do
      let x ← if h : lo + j < X.len then some (X.sing ⟨lo + j, h⟩) else none
      O.restrict x (← nthO ss (2 * j + 1))
    let fwds ← (List.range n).mapM fun j => do
      let f ← if h : lo + j < X.len then some (X.fwd ⟨lo + j, h⟩) else none
      pure (← O.pullback f (← nthO ss (2 * j + 1))).2
    let bwds ← (List.range n).mapM fun j => do
      let f ← if h : lo + j < X.len then some (X.bwd ⟨lo + j, h⟩) else none
      pure (← O.pullback f (← nthO ss (2 * j + 1))).2
    if h : regs.length = n + 1 ∧ sings.length = n ∧ fwds.length = n ∧ bwds.length = n then
      some { len := n
             reg := fun i => regs.get (Fin.cast h.1.symm i)
             sing := fun j => sings.get (Fin.cast h.2.1.symm j)
             fwd := fun j => fwds.get (Fin.cast h.2.2.1.symm j)
             bwd := fun j => bwds.get (Fin.cast h.2.2.2.symm j) }
    else none

/-- The embedding of the domain of `f` pulled back from an embedding of its codomain,
with the restricted map. -/
def pullbackZ (O : NbOps L) (f : ZMap L) : Emb → Option (Emb × ZMap L)
  | .pt => none
  | .win lo hi ss => do
    if hi < lo ∨ f.cod.len < hi ∨ ss.length ≠ 2 * (hi - lo) + 1 then none else
    let rg : Nat → Option Nat := fun k => if h : k < f.cod.len + 1 then some (f.reg ⟨k, h⟩).val else none
    let lo' ← rg lo
    let hi' ← rg hi
    if hi' < lo' then none else
    let n' := hi' - lo'
    -- embeddings and restricted components of the domain's singular heights
    let singPB ← (List.range n').mapM fun j => do
      if h : lo' + j < f.dom.len then
        let t := (f.sing ⟨lo' + j, h⟩).val
        if t < lo ∨ hi ≤ t then none else
        let (e, g) ← O.pullback (f.singC ⟨lo' + j, h⟩) (← nthO ss (2 * (t - lo) + 1))
        pure (t - lo, e, g)
      else none
    -- embeddings of the domain's regular heights
    let regE ← (List.range (n' + 1)).mapM fun i => do
      let ks := (List.range (hi - lo + 1)).filter fun k => rg (lo + k) == some (lo' + i)
      match ks with
      | k :: _ =>
        if h : lo + k < f.cod.len + 1 then
          pure (← O.pullback (f.regC ⟨lo + k, h⟩) (← nthO ss (2 * k))).1
        else none
      | [] =>
        -- inside the fibre of the singular height above: pull back along fwd ≫ singC
        if h : lo' + i < f.dom.len then do
          let e₁ := (← nthO singPB i).2.1
          pure (← O.pullback (f.dom.fwd ⟨lo' + i, h⟩) e₁).1
        else none
    let regC ← (List.range (hi - lo + 1)).mapM fun k => do
      if h : lo + k < f.cod.len + 1 then
        pure (← O.pullback (f.regC ⟨lo + k, h⟩) (← nthO ss (2 * k))).2
      else none
    let ssDom : List Emb := (List.range (2 * n' + 1)).filterMap fun x =>
      if x % 2 = 0 then nthO regE (x / 2) else (nthO singPB (x / 2)).map (·.2.1)
    let E' : Emb := .win lo' hi' ssDom
    let X' ← restrictZ O f.dom E'
    let Y' ← restrictZ O f.cod (.win lo hi ss)
    if h : X'.len = n' ∧ Y'.len = hi - lo ∧ singPB.length = n' ∧ regC.length = hi - lo + 1 ∧
        ∀ x ∈ singPB, x.1 < Y'.len then
      let sm : Fin X'.len → Fin Y'.len := fun j =>
        let x := singPB.get (Fin.cast (by rw [h.2.2.1, ← h.1]) j)
        ⟨x.1, h.2.2.2.2 x (List.get_mem _ _)⟩
      some (E', { dom := X', cod := Y', sing := sm, reg := regDual sm
                  singC := fun j => (singPB.get (Fin.cast (by rw [h.2.2.1, ← h.1]) j)).2.2
                  regC := fun i => regC.get (Fin.cast (by rw [h.2.2.2.1, h.2.1]) i) })
    else none

/-- The neighbourhood embedding of a point of a zigzag. -/
def nbhdZ (O : NbOps L) (X : Zigzag L) : List Height → Option Emb
  | [] => none
  | .regular i :: rest => do
    if h : i < X.len + 1 then
      let e ← O.nbhd (X.reg ⟨i, h⟩) rest
      some (.win i i [e])
    else none
  | .singular j :: rest => do
    if h : j < X.len then
      let e ← O.nbhd (X.sing ⟨j, h⟩) rest
      let (eA, _) ← O.pullback (X.fwd ⟨j, h⟩) e
      let (eB, _) ← O.pullback (X.bwd ⟨j, h⟩) e
      some (.win j (j + 1) [eA, e, eB])
    else none

/-- The operations one level up. -/
def NbOps.zz (O : NbOps L) : NbOps L.zz where
  restrict := restrictZ O
  pullback := pullbackZ O
  nbhd := nbhdZ O

/-- The operations in every dimension. -/
def NbOps.iter (L : Level) : (n : Nat) → NbOps (L.iter n)
  | 0 => NbOps.base L
  | n + 1 => (NbOps.iter L n).zz

/-! ## Kernel-friendly operations

The kernel memoises only syntactically equal terms: `whnf` caches the term it was called
on, and an argument of a recursor (a `match`) is evaluated by such a call.  The arguments of
`restrictZ`, `pullbackZ` and `nbhdZ` arrive as unevaluated terms (`f.dom`, `X.reg i`, a
computed embedding, ...).  `NbOps.zzC` keys the work by canonical terms instead:

* a zigzag or map is taken apart into its fields, and the call on the rebuilt value is the
  argument of a `match` (`obar`), so it is evaluated, and cached, under that key;
* embeddings are canonical where they are made: `nbhd` and `pullback` return their
  embedding through `forceS`, which evaluates the window bounds and rebuilds the list of
  sub-embeddings from their (already canonical) constructors.  Arguments are not forced
  again, so each embedding is evaluated once, not at every level below it.

Then the restriction of a slice and the restriction of the domain or codomain of a leg
inside a pullback (`pullbackZR`) are one cached computation.  It is equal to `NbOps.zz`
(`zzC_eq`, `iterC_eq`). -/

/-- Evaluate a natural number, then continue with it. -/
def forceN {α : Sort _} : Nat → (Nat → α) → α
  | 0, k => k 0
  | n + 1, k => k (n + 1)

theorem forceN_eq {α : Sort _} (n : Nat) (k : Nat → α) : forceN n k = k n := by
  cases n <;> rfl

/-- The identity on `Option`, as a `match`: the kernel evaluates its argument by a separate,
cached `whnf` call. -/
def obar {α : Type} : Option α → Option α
  | none => none
  | some a => some a

theorem obar_eq {α : Type} (x : Option α) : obar x = x := by cases x <;> rfl

/-- Rebuild one embedding from its constructor (its fields are kept as they are). -/
def forceT {α : Sort _} : Emb → (Emb → α) → α
  | .pt, k => k .pt
  | .win a b c, k => k (.win a b c)

/-- `forceT` along a list, rebuilding the list. -/
def forceL {α : Sort _} : List Emb → (List Emb → α) → α
  | [], k => k []
  | e :: es, k => forceT e fun e' => forceL es fun es' => k (e' :: es')

/-- Make an embedding canonical, given canonical sub-embeddings: evaluate the window bounds
and rebuild the list of sub-embeddings. -/
def forceS {α : Sort _} : Emb → (Emb → α) → α
  | .pt, k => k .pt
  | .win lo hi ss, k =>
    forceN lo fun lo' => forceN hi fun hi' => forceL ss fun ss' => k (.win lo' hi' ss')

theorem forceT_eq {α : Sort _} (e : Emb) (k : Emb → α) : forceT e k = k e := by
  cases e <;> rfl

theorem forceL_eq {α : Sort _} : (es : List Emb) → (k : List Emb → α) → forceL es k = k es
  | [], _ => rfl
  | e :: es, k => by simp only [forceL, forceT_eq, forceL_eq es]

theorem forceS_eq {α : Sort _} (e : Emb) (k : Emb → α) : forceS e k = k e := by
  cases e with
  | pt => rfl
  | win lo hi ss => simp only [forceS, forceN_eq, forceL_eq]

/-- `restrictZ`, keyed by the fields of the zigzag. -/
def restrictZC (O : NbOps L) (X : Zigzag L) (e : Emb) : Option (Zigzag L) :=
  match X with
  | ⟨a, b, c, d, f⟩ => obar (restrictZ O ⟨a, b, c, d, f⟩ e)

theorem restrictZC_eq (O : NbOps L) : restrictZC O = restrictZ O := by
  funext X e; cases X; exact obar_eq _

/-- `pullbackZ` with the restrictions of the domain and the codomain of `f` done by `R`.
With `R = restrictZC O` they are keyed by stored values, as the restrictions of the slices
in `restrictZ`, so the kernel computes each of them once: the codomain restriction is the
restriction of the singular slice, the domain restriction (along a computed embedding) that
of the regular slice. -/
def pullbackZR (O : NbOps L) (R : Zigzag L → Emb → Option (Zigzag L)) (f : ZMap L) :
    Emb → Option (Emb × ZMap L)
  | .pt => none
  | .win lo hi ss => do
    if hi < lo ∨ f.cod.len < hi ∨ ss.length ≠ 2 * (hi - lo) + 1 then none else
    let rg : Nat → Option Nat := fun k => if h : k < f.cod.len + 1 then some (f.reg ⟨k, h⟩).val else none
    let lo' ← rg lo
    let hi' ← rg hi
    if hi' < lo' then none else
    let n' := hi' - lo'
    -- embeddings and restricted components of the domain's singular heights
    let singPB ← (List.range n').mapM fun j => do
      if h : lo' + j < f.dom.len then
        let t := (f.sing ⟨lo' + j, h⟩).val
        if t < lo ∨ hi ≤ t then none else
        let (e, g) ← O.pullback (f.singC ⟨lo' + j, h⟩) (← nthO ss (2 * (t - lo) + 1))
        pure (t - lo, e, g)
      else none
    -- embeddings of the domain's regular heights
    let regE ← (List.range (n' + 1)).mapM fun i => do
      let ks := (List.range (hi - lo + 1)).filter fun k => rg (lo + k) == some (lo' + i)
      match ks with
      | k :: _ =>
        if h : lo + k < f.cod.len + 1 then
          pure (← O.pullback (f.regC ⟨lo + k, h⟩) (← nthO ss (2 * k))).1
        else none
      | [] =>
        -- inside the fibre of the singular height above: pull back along fwd ≫ singC
        if h : lo' + i < f.dom.len then do
          let e₁ := (← nthO singPB i).2.1
          pure (← O.pullback (f.dom.fwd ⟨lo' + i, h⟩) e₁).1
        else none
    let regC ← (List.range (hi - lo + 1)).mapM fun k => do
      if h : lo + k < f.cod.len + 1 then
        pure (← O.pullback (f.regC ⟨lo + k, h⟩) (← nthO ss (2 * k))).2
      else none
    let ssDom : List Emb := (List.range (2 * n' + 1)).filterMap fun x =>
      if x % 2 = 0 then nthO regE (x / 2) else (nthO singPB (x / 2)).map (·.2.1)
    let E' : Emb := .win lo' hi' ssDom
    let X' ← R f.dom E'
    let Y' ← R f.cod (.win lo hi ss)
    if h : X'.len = n' ∧ Y'.len = hi - lo ∧ singPB.length = n' ∧ regC.length = hi - lo + 1 ∧
        ∀ x ∈ singPB, x.1 < Y'.len then
      let sm : Fin X'.len → Fin Y'.len := fun j =>
        let x := singPB.get (Fin.cast (by rw [h.2.2.1, ← h.1]) j)
        ⟨x.1, h.2.2.2.2 x (List.get_mem _ _)⟩
      some (E', { dom := X', cod := Y', sing := sm, reg := regDual sm
                  singC := fun j => (singPB.get (Fin.cast (by rw [h.2.2.1, ← h.1]) j)).2.2
                  regC := fun i => regC.get (Fin.cast (by rw [h.2.2.2.1, h.2.1]) i) })
    else none

theorem pullbackZR_restrictZ (O : NbOps L) : pullbackZR O (restrictZ O) = pullbackZ O := by
  funext f e; cases e <;> rfl

/-- `pullbackZ` with the restrictions inside done by `restrictZC` on a canonical embedding,
returning a canonical embedding. -/
def pullbackZC (O : NbOps L) (f : ZMap L) (e : Emb) : Option (Emb × ZMap L) :=
  match pullbackZR O (fun X e => forceS e (restrictZC O X)) f e with
  | some (e', g) => forceS e' fun e'' => some (e'', g)
  | none => none

theorem pullbackZC_eq (O : NbOps L) : pullbackZC O = pullbackZ O := by
  funext f e
  unfold pullbackZC
  simp only [forceS_eq]
  rw [show (fun X e => restrictZC O X e) = restrictZ O from restrictZC_eq O,
    pullbackZR_restrictZ]
  rcases pullbackZ O f e with _ | ⟨e', g⟩ <;> rfl

/-- `NbOps.zz`, keyed by canonical terms (see above). -/
def NbOps.zzC (O : NbOps L) : NbOps L.zz where
  restrict := restrictZC O
  pullback f e := match f with
    | ⟨a, b, c, d, g, h⟩ => obar (pullbackZC O ⟨a, b, c, d, g, h⟩ e)
  nbhd X p := match X with
    | ⟨a, b, c, d, f⟩ =>
      match nbhdZ O ⟨a, b, c, d, f⟩ p with
      | some e => forceS e some
      | none => none

theorem NbOps.zzC_eq (O : NbOps L) : O.zzC = O.zz := by
  unfold NbOps.zzC NbOps.zz
  rw [restrictZC_eq]
  congr 1
  · funext f e
    cases f
    exact (obar_eq _).trans (congrFun (congrFun (pullbackZC_eq O) _) e)
  · funext X p
    cases X
    show (match nbhdZ O _ p with | some e => forceS e some | none => none) = _
    rcases nbhdZ O _ p with _ | e
    · rfl
    · exact forceS_eq e some

/-- `NbOps.iter` through `NbOps.zzC`. -/
def NbOps.iterC (L : Level) : (n : Nat) → NbOps (L.iter n)
  | 0 => NbOps.base L
  | n + 1 => (NbOps.iterC L n).zzC

theorem NbOps.iterC_eq (L : Level) : ∀ n, NbOps.iterC L n = NbOps.iter L n
  | 0 => rfl
  | n + 1 => by rw [NbOps.iterC, NbOps.iter, NbOps.zzC_eq, NbOps.iterC_eq L n]

end Diagram.Typing
