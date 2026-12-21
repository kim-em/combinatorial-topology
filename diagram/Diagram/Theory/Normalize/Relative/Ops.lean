module

public import Diagram.Theory.Normalize.Relative.Category

/-!
# HRV relative normalisation: the construction

`NormOps L` packages, for one level `L`, the operations of the relative normaliser:

* `isUnit f` — the test for *units*, the invertible degeneracies (HRV's isomorphism
  test; the identity test for identity-normalisation);
* `inv f` — the inverse of a unit;
* `norm T S` — the degeneracy `d : N → T` of HRV Construction `constr:normalisation`
  (`2205.08952/arxiv.tex:1296–1351`) for the sink `S` of maps into `T`;
  `N = L.src d`;
* `fac d f` — the factor of `f` through a degeneracy `d` (unique, since
  degeneracies are monic; correct whenever a factorisation exists);
* `Deg` — the predicate "is a degeneracy map" (HRV Def `def:degeneracy-map`).

`NormOps.zz` lifts the operations from `L` to `L.zz` by HRV's recursion, and
`NormOps.iter` iterates from a base: `NormOps.isoBase` (HRV: `Z⁰` degeneracies are
the isomorphisms) or `NormOps.rigidBase` (degeneracies are the identities; the
identity-normal form).  All operations are computable and structurally recursive in
the dimension.

The construction at `L.zz` for `T` and a sink `S` (lists, finitely many maps):

1. `dR i = norm (T.reg i) [f.regC i | f ∈ S]` for every regular height `i`;
2. `dS h = norm (T.sing h) (legA h :: legB h :: [f.singC t | f ∈ S, f.sing t = h])`
   with `legA h = dR h ≫ T.fwd h` and `legB h = dR (h+1) ≫ T.bwd h`;
3. `P` has slices `src (dR i)`, `src (dS h)` and legs `fac (dS h) (legA h)`,
   `fac (dS h) (legB h)`; `dPar : P → T` is the parallel degeneracy;
4. a cospan of `P` is deleted iff both legs are units **and** no singular height of
   a sink map lands on it; `N = P.restrict σ` for the retained heights `σ`, and
   `ins : N → P` re-inserts the deleted cospans, with regular components the
   composites `chain` of the deleted cospans (`fwd ≫ inv bwd`);
5. `d = ins ≫ dPar`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

/-- Operations of a relative normaliser on one level. -/
structure NormOps (L : Level) where
  isUnit : L.Mor → Bool
  inv : L.Mor → L.Mor
  norm : L.Obj → List L.Mor → L.Mor
  fac : L.Mor → L.Mor → L.Mor
  Deg : L.Mor → Prop

variable {L : Level}

/-- The rigid base: degeneracies are the (valid) identities, every sink is already
normal, and factoring through an identity is the identity operation. -/
def NormOps.rigidBase (L : Level) (isId : L.Mor → Bool) : NormOps L where
  isUnit := isId
  inv f := f
  norm T _ := L.id T
  fac _ f := f
  Deg f := L.MorOK f ∧ f = L.id (L.src f)

/-- The isomorphism base (HRV): degeneracies in dimension 0 are the isomorphisms,
detected by `isIso` and inverted by `inv`; every sink is already normal, and the
factor of `f` through an isomorphism `d` is `f ≫ d⁻¹`. -/
def NormOps.isoBase (L : Level) (isIso : L.Mor → Bool) (inv : L.Mor → L.Mor) : NormOps L where
  isUnit := isIso
  inv := inv
  norm T _ := L.id T
  fac d f := L.comp f (inv d)
  Deg f := L.MorOK f ∧ isIso f = true

/-! ## Zigzag-level helpers -/

/-- Regular component at a natural-number height (clamped; only used in range). -/
def _root_.Diagram.Theory.Shape.ZMap.regCN (f : ZMap L) (n : ℕ) : L.Mor := f.regC ⟨min n f.cod.len, by omega⟩

theorem _root_.Diagram.Theory.Shape.ZMap.regCN_val (f : ZMap L) (i : Fin (f.cod.len + 1)) : f.regCN i.val = f.regC i := by
  unfold ZMap.regCN; congr; have := i.isLt; omega

/-- The singular height of `d.dom` sent to `x`, if any. -/
def _root_.Diagram.Theory.Shape.ZMap.pre (d : ZMap L) (x : ℕ) : Option (Fin d.dom.len) :=
  (List.finRange d.dom.len).find? (fun k => (d.sing k).val == x)

/-- Does some singular height of some sink map land on `n`? -/
def hitBy (S : List (ZMap L)) (n : ℕ) : Bool :=
  S.any (fun f => (List.finRange f.dom.len).any (fun t => (f.sing t).val == n))

/-- The regular part of the sink at height `n`. -/
def regSink (S : List (ZMap L)) (n : ℕ) : List L.Mor := S.map (fun f => f.regCN n)

/-- The singular components of the sink landing on height `n`. -/
def singSink (S : List (ZMap L)) (n : ℕ) : List L.Mor :=
  S.flatMap (fun f => (List.finRange f.dom.len).filterMap
    (fun t => if (f.sing t).val = n then some (f.singC t) else none))

/-- Is singular height `h` in the image of `σ`? -/
def hitσ {n m : ℕ} (σ : Fin m → Fin n) (h : Fin n) : Bool := (List.finRange m).any (fun k => σ k == h)

/-- The composite of the deleted cospans below regular height `n`, from the
representative height `rep σ (regDual σ n)` up to `n`: each deleted cospan
`r_h → s_h ← r_{h+1}` contributes `fwd h ≫ inv (bwd h)`.  An identity when the
deleted legs are identities (and `inv` of an identity is an identity). -/
def chainN (P : Zigzag L) {m : ℕ} (σ : Fin m → Fin P.len) (inv : L.Mor → L.Mor) : ℕ → L.Mor
  | 0 => L.id (P.reg 0)
  | n + 1 =>
    if h : n < P.len then
      if hitσ σ ⟨n, h⟩ then L.id (P.reg ⟨n + 1, by omega⟩)
      else L.comp (chainN P σ inv n) (L.comp (P.fwd ⟨n, h⟩) (inv (P.bwd ⟨n, h⟩)))
    else L.id (P.reg 0)

/-- `chainN` at a regular height. -/
def chain (P : Zigzag L) {m : ℕ} (σ : Fin m → Fin P.len) (inv : L.Mor → L.Mor) (i : Fin (P.len + 1)) :
    L.Mor := chainN P σ inv i.val

/-- Restrict a zigzag to the singular heights in the image of a strictly monotone
`σ`, deleting the others (cospans of units when this is used).  The forward leg of
a retained cospan is preceded by the composite of the deleted cospans below it. -/
@[reducible] def _root_.Diagram.Theory.Shape.Zigzag.restrict (P : Zigzag L) {m : ℕ} (σ : Fin m → Fin P.len)
    (inv : L.Mor → L.Mor) : Zigzag L where
  len := m
  reg p := P.reg (rep σ p)
  sing k := P.sing (σ k)
  fwd k := L.comp (chain P σ inv (σ k).castSucc) (P.fwd (σ k))
  bwd k := P.bwd (σ k)

/-- The simple degeneracy re-inserting the deleted cospans; its regular components
are the composites `chain`. -/
@[reducible] def insMap (P : Zigzag L) {m : ℕ} (σ : Fin m → Fin P.len) (inv : L.Mor → L.Mor) : ZMap L where
  dom := P.restrict σ inv
  cod := P
  sing := σ
  reg := regDual σ
  singC k := L.id (P.sing (σ k))
  regC i := chain P σ inv i

namespace NormOps

variable (O : NormOps L)

/-- Unit test at `L.zz`: the singular map is the identity and all components are units. -/
def isUnitZ (f : ZMap L) : Bool :=
  decide (f.dom.len = f.cod.len) && decide (∀ j : Fin f.dom.len, (f.sing j).val = j.val) &&
    decide (∀ j, O.isUnit (f.singC j) = true) && decide (∀ i, O.isUnit (f.regC i) = true)

/-- Inverse of a unit at `L.zz`: invert every component. -/
def invZ (f : ZMap L) : ZMap L :=
  if h : f.dom.len = f.cod.len then
    { dom := f.cod
      cod := f.dom
      sing := Fin.cast h.symm
      reg := Fin.cast (by omega)
      singC := fun j => O.inv (f.singC (Fin.cast h.symm j))
      regC := fun i => O.inv (f.regC (Fin.cast (by omega) i)) }
  else f

/-- Factor `f` through a degeneracy `d` at `L.zz`. -/
def facZ (d f : ZMap L) : ZMap L :=
  if h : ∀ t : Fin f.dom.len, (d.pre (f.sing t).val).isSome then
    let s := fun t => (d.pre (f.sing t).val).get (h t)
    { dom := f.dom
      cod := d.dom
      sing := s
      reg := regDual s
      singC := fun t => O.fac (d.singC (s t)) (f.singC t)
      regC := fun p => O.fac (d.regC (rep d.sing p)) (f.regCN (rep d.sing p).val) }
  else f

/-- HRV degeneracy at `L.zz`, in decomposed form (HRV Lemma
`degeneracy-decomposition`): injective singular map, degeneracy components, and
over every singular height not hit, the composite `N(r) → T(r) → T(s)` (the
parallel part's slice of the inserted cospan) is a degeneracy. -/
structure DegZ (Dg : L.Mor → Prop) (d : ZMap L) : Prop where
  ok : d.OK
  strict : StrictMono d.sing
  singC : ∀ j, Dg (d.singC j)
  regC : ∀ i, Dg (d.regC i)
  unhit : ∀ h : Fin d.cod.len, (∀ k, d.sing k ≠ h) → Dg (L.comp (d.regC h.castSucc) (d.cod.fwd h))

variable (T : Zigzag L) (S : List (ZMap L))

/-- Step 1: regular slices. -/
def dR (i : Fin (T.len + 1)) : L.Mor := O.norm (T.reg i) (regSink S i.val)

def legA (h : Fin T.len) : L.Mor := L.comp (O.dR T S h.castSucc) (T.fwd h)
def legB (h : Fin T.len) : L.Mor := L.comp (O.dR T S h.succ) (T.bwd h)

/-- The sink at singular height `h`: the two leg composites, then the sink's
singular components over `h`. -/
def sSink (h : Fin T.len) : List L.Mor := O.legA T S h :: O.legB T S h :: singSink S h.val

/-- Step 2: singular slices. -/
def dS (h : Fin T.len) : L.Mor := O.norm (T.sing h) (O.sSink T S h)

/-- Step 3: the zigzag `P`. -/
@[reducible] def P : Zigzag L where
  len := T.len
  reg i := L.src (O.dR T S i)
  sing h := L.src (O.dS T S h)
  fwd h := O.fac (O.dS T S h) (O.legA T S h)
  bwd h := O.fac (O.dS T S h) (O.legB T S h)

/-- Step 3: the parallel degeneracy `P → T`. -/
@[reducible] def dPar : ZMap L where
  dom := O.P T S
  cod := T
  sing j := j
  reg i := i
  singC := O.dS T S
  regC := O.dR T S

/-- Step 4: retained heights. -/
def keep (h : Fin T.len) : Bool :=
  !(O.isUnit ((O.P T S).fwd h) && O.isUnit ((O.P T S).bwd h)) || hitBy S h.val

def kept : List (Fin T.len) := (List.finRange T.len).filter (O.keep T S)

def σ (k : Fin (O.kept T S).length) : Fin (O.P T S).len := (O.kept T S).get k

/-- Steps 4–5: the relative normalisation `d = ins ≫ dPar : N → T`. -/
def normZ : ZMap L := ZMap.comp (insMap (O.P T S) (O.σ T S) O.inv) (O.dPar T S)

end NormOps

/-- Lift the operations from `L` to `L.zz`. -/
def NormOps.zz (O : NormOps L) : NormOps L.zz where
  isUnit := O.isUnitZ
  inv := O.invZ
  norm T S := O.normZ T S
  fac := O.facZ
  Deg := NormOps.DegZ O.Deg

/-- Iterate from a base: operations on `Zⁿ(L)` for every `n`. -/
def NormOps.iter (O : NormOps L) : (n : ℕ) → NormOps (L.iter n)
  | 0 => O
  | n + 1 => (O.iter n).zz

/-! ## Thin labels -/

/-- The base operations for labels in a partial order with decidable equality. -/
def thinOps (P : Type) [PartialOrder P] [DecidableEq P] : NormOps (Level.ofPreorder P) :=
  NormOps.rigidBase _ (fun f => decide ((f : P × P).1 = (f : P × P).2))

/-- **Relative normalisation** of an `n`-diagram labelled in a decidable partial
order (HRV's `Zⁿ(ℕ)` is `P = ℕ`): the degeneracy `d : N → T`. -/
def relNorm (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ)
    (T : NDiagram (Level.ofPreorder P) n) (S : List ((Level.ofPreorder P).iter n).Mor) :
    ((Level.ofPreorder P).iter n).Mor :=
  ((thinOps P).iter n).norm T S

/-- Absolute normalisation: the empty sink. -/
def absNorm (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ)
    (T : NDiagram (Level.ofPreorder P) n) : ((Level.ofPreorder P).iter n).Mor :=
  relNorm P n T []

/-- The factor of a sink map through the relative normalisation. -/
def relFac (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ)
    (d f : ((Level.ofPreorder P).iter n).Mor) : ((Level.ofPreorder P).iter n).Mor :=
  ((thinOps P).iter n).fac d f

end Diagram.Theory.Normalize.Relative
