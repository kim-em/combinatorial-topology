module

public import Diagram.Typing.Typed

/-!
# Diagram.Typing.Orient — negative and zero orientations

The local typing predicate `LocalTyped` accepts positively oriented points only. Here it is
extended by a set of invertible generators `inv : Gen → Bool`, following homotopy-rs
(`homotopy-core`, `rewrite.rs`, `diagram.rs`, `bubble.rs`):

* `oriAbove o d r` multiplies by `o` the orientation of every target label of `r` whose
  generator has dimension greater than `d` (H `orientation_transform_above`);
* `cospanInv` is the inverse cospan: both legs transformed by `neg`, then swapped
  (H `Cospan::inverse`), and `invD` is the inverse diagram: the target, with the inverse cospans
  in reverse order (H `DiagramN::inverse`);
* `dirId` is the directed identity of a diagram onto its zero-oriented copy, and `bubble` is the
  bubble of an atomic diagram `g`: an `(n+2)`-diagram from the identity on the source of `g` to
  `g ; g⁻¹`, whose centre is `g` with orientation `zero` (H `Diagram::directed_identity`,
  `DiagramN::bubble`).

A negatively oriented point labelled by an invertible `g` is compared with the iterated identity
on the inverse of `g`'s atomic cone, and a zero-oriented one with the iterated identity on the
bubble of that cone; the invertibility of `g` is the cancellation evidence. A point of a
directed generator must be positive.

`LocalTypedI P inv` is decided by `checkLocalI` (`checkLocalI_iff`), evaluated fast by
`checkLocalIF` (`checkLocalIF_eq`). With no invertible
generators it is `LocalTyped` (`localTypedI_false`), so every theorem about `LocalTyped` is the
case `inv = fun _ => false`; and a diagram typed in the old sense is typed for every `inv`
(`localTypedI_of_localTyped`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

/-! ## Inverse cospans and diagrams -/

/-- Multiply by `o` the orientation of every target label whose generator has dimension
greater than `d` (homotopy-rs `orientation_transform_above`). -/
def oriAbove (o : Orientation) (d : Nat) : (n : Nat) → Rew n → Rew n
  | 0, r => match (show Rew0 from r) with
    | .id => (Rew0.id : Rew0)
    | .step a b l => (Rew0.step a (if d < b.gen.dim then ⟨b.gen, b.ori * o⟩ else b) l : Rew0)
  | n + 1, r => ((show List (Cone (Rew n)) from r).map fun c =>
      (⟨c.index, { source := c.body.source
                   target := ⟨oriAbove o d n c.body.target.fwd, oriAbove o d n c.body.target.bwd⟩
                   reg := c.body.reg.map (oriAbove o d n)
                   sing := c.body.sing.map (oriAbove o d n) }⟩ : Cone (Rew n)) :
      List (Cone (Rew n)))

/-- Transform the orientation of an `n`-rewrite above its own dimension (homotopy-rs
`orientation_transform`). -/
def oriT (o : Orientation) (n : Nat) (r : Rew n) : Rew n := oriAbove o n n r

/-- The inverse cospan: both legs transformed by `neg`, then swapped (homotopy-rs
`Cospan::inverse`). -/
def cospanInv {n : Nat} (c : Cospan (Rew n)) : Cospan (Rew n) :=
  ⟨oriT .neg n c.bwd, oriT .neg n c.fwd⟩

/-- The inverse of an `(n+1)`-diagram: its target, with the inverse cospans in reverse order
(homotopy-rs `DiagramN::inverse`). -/
def invD (sig : Signature) {n : Nat} (d : Diag (n + 1)) : Except CoreError (Diag (n + 1)) := do
  let t ← d.tgt sig
  pure (Diag.mk t ((show DiagN (Diag n) (Rew n) from d).cospans.reverse.map cospanInv))

/-- The directed identity of a diagram onto its zero-oriented copy (homotopy-rs
`Diagram::directed_identity`): at a point the incidence into the zero-oriented point, one level
up one cone per cospan, with the zero-transformed legs as target and the directed identity of the
singular slice as singular witness. -/
def dirId (sig : Signature) : (n : Nat) → Diag n → Except CoreError (Rew n)
  | 0, s => pure (Rew0.step (show Cell0 from s) ⟨(show Cell0 from s).gen, .zero⟩ none : Rew0)
  | n + 1, d => do
    let x : DiagN (Diag n) (Rew n) := d
    let sl ← slicesAux (ops sig n) x.source x.cospans
    let cones ← (x.cospans.zipIdx).mapM fun (cs, i) => do
      let w ← dirId sig n (sl.getD (2 * i + 1) (x.source))
      let f0 := oriT .zero n cs.fwd
      let b0 := oriT .zero n cs.bwd
      pure (⟨i, { source := [cs], target := ⟨f0, b0⟩, reg := [f0, b0], sing := [w] }⟩ :
        Cone (Rew n))
    pure (cones : List (Cone (Rew n)))

/-- The bubble of an atomic `(n+1)`-diagram `g` (homotopy-rs `DiagramN::bubble`): the
`(n+2)`-diagram from the identity on the source of `g` to `g ; g⁻¹`. Its one cospan expands the
identity to the zero-oriented `g` and contracts `g ; g⁻¹` onto it. -/
def bubble (sig : Signature) {n : Nat} (d : Diag (n + 1)) : Except CoreError (Diag (n + 2)) := do
  let x : DiagN (Diag n) (Rew n) := d
  match x.cospans with
  | [c] =>
    let f0 := oriT .zero n c.fwd
    let b0 := oriT .zero n c.bwd
    let ic := cospanInv c
    let s0 ← (ops sig n).fwd c.fwd x.source
    let s1 ← (ops sig n).fwd ic.bwd x.source
    let w0 ← dirId sig n s0
    let w1 ← dirId sig n s1
    let contract : Rew (n + 1) :=
      ([⟨0, { source := [c, ic], target := ⟨f0, f0⟩, reg := [f0, b0, f0], sing := [w0, w1] }⟩] :
        List (Cone (Rew n)))
    let expand : Rew (n + 1) :=
      ([⟨0, { source := [], target := ⟨f0, f0⟩, reg := [f0], sing := [] }⟩] : List (Cone (Rew n)))
    pure (Diag.mk (Diag.identity x.source) [⟨expand, contract⟩])
  | _ => raise (n + 1) .decode

/-- The orientation change of a diagram by `k`: like `dirId` (which is the case `k = zero`), with
the legs transformed by `k` and, at a point, the cancellation step onto the point with orientation
multiplied by `k` (homotopy-rs `Rewrite0::new(d, apex, None)` at the apex of `colimit_base`). -/
def oriId (sig : Signature) (k : Orientation) : (n : Nat) → Diag n → Except CoreError (Rew n)
  | 0, s => pure (Rew0.step (show Cell0 from s)
      ⟨(show Cell0 from s).gen, (show Cell0 from s).ori * k⟩ none : Rew0)
  | n + 1, d => do
    let x : DiagN (Diag n) (Rew n) := d
    let sl ← slicesAux (ops sig n) x.source x.cospans
    let cones ← (x.cospans.zipIdx).mapM fun (cs, i) => do
      let w ← oriId sig k n (sl.getD (2 * i + 1) (x.source))
      let f0 := oriT k n cs.fwd
      let b0 := oriT k n cs.bwd
      pure (⟨i, { source := [cs], target := ⟨f0, b0⟩, reg := [f0, b0], sing := [w] }⟩ :
        Cone (Rew n))
    pure (cones : List (Cone (Rew n)))

/-- The contraction `g ; g⁻¹ ; g ⇛ g` of an atomic `(n+1)`-diagram `g` (homotopy-rs
`DiagramN::contract` of the three cospans): the orientations of the three top points count to
`pos`, so the apex is `g` itself; its one cone sends the singular slices of `g` to themselves and
that of `g⁻¹` to `g`'s by the orientation change `oriId neg`, and the regular slices by the legs
of `g`. The backward leg is the identity, so its target is `g`. -/
def tripleContract (sig : Signature) {n : Nat} (d : Diag (n + 1)) :
    Except CoreError (Diag (n + 2)) := do
  let x : DiagN (Diag n) (Rew n) := d
  match x.cospans with
  | [c] =>
    let ic := cospanInv c
    let s1 ← (ops sig n).fwd ic.bwd x.source
    let w ← oriId sig .neg n s1
    let k : Rew (n + 1) :=
      ([⟨0, { source := [c, ic, c], target := c, reg := [c.fwd, c.bwd, c.fwd, c.bwd],
              sing := [(ops sig n).idR, w, (ops sig n).idR] }⟩] : List (Cone (Rew n)))
    pure (Diag.mk (Diag.mk x.source [c, ic, c]) [⟨k, ([] : List (Cone (Rew n)))⟩])
  | _ => raise (n + 1) .decode

/-! ## The predicate -/

/-- The zero cone of an atomic `(n+1)`-diagram `g`: its source, with the one cospan of `g`
replaced by the zero-transformed forward leg on both sides, `s → g⁰ ← s`. It is the singular
slice of the bubble. It is **not** a reference: homotopy-rs rejects it standalone. -/
def zeroCone {n : Nat} (d : Diag (n + 1)) : Option (Diag (n + 1)) :=
  let x : DiagN (Diag n) (Rew n) := d
  match x.cospans with
  | [c] => some (Diag.mk x.source [⟨oriT .zero n c.fwd, oriT .zero n c.fwd⟩])
  | _ => none

/-- The zero-oriented atomic diagram `g⁰ : s → g⁰ ← t`: both legs of the one cospan of `g`
zero-transformed (homotopy-rs `orientation_transform(Zero)` on the cospan). -/
def zeroOri {n : Nat} (d : Diag (n + 1)) : Option (Diag (n + 1)) :=
  let x : DiagN (Diag n) (Rew n) := d
  match x.cospans with
  | [c] => some (Diag.mk x.source [⟨oriT .zero n c.fwd, oriT .zero n c.bwd⟩])
  | _ => none

/-- The two halves of a bubble `id ⇛ g⁰ ⇚ g ; g⁻¹`, each a one-cospan diagram onto the zero
cone: the expansion `id ⇛ g⁰` and the contraction `g ; g⁻¹ ⇛ g⁰`. They are **not** references:
homotopy-rs rejects them, since their regular slice is the zero cone. -/
def bubbleHalves (sig : Signature) {n : Nat} (b : Diag (n + 2)) : List (Diag (n + 2)) :=
  let x : DiagN (Diag (n + 1)) (Rew (n + 1)) := b
  match x.cospans with
  | [k] =>
    Diag.mk x.source [⟨k.fwd, ([] : List (Cone (Rew n)))⟩] ::
      (match b.tgt sig with
       | .ok t => [Diag.mk t [⟨k.bwd, ([] : List (Cone (Rew n)))⟩]]
       | .error _ => [])
  | _ => []

/-- A code with its inverse, when the inverse is defined. -/
def withInv (sig : Signature) {n : Nat} (d : Diag (n + 1)) : List (Diag (n + 1)) :=
  d :: (invD sig d).toOption.toList

/-- **The references of a zero-oriented point** of an invertible generator `g` with atomic cone
`cg`: homotopy-rs's accepted shapes (measured; `Tests/Typing/OrientUpstream.lean`).
* In `g`'s own dimension: `g⁰ : s → g⁰ ← t` (`zeroOri`) and its inverse `t → g⁰ ← s`.
* One dimension up: the bubble of `g` (`id s ⇛ g⁰ ⇚ g ; g⁻¹`), the bubble of `g⁻¹`, and their
  inverses (the cancellations `g ; g⁻¹ ⇛ id`, `g⁻¹ ; g ⇛ id`).

homotopy-rs rejects the standalone zero cone `s → g⁰ ← s` and the halves of the bubble, so
they are not references. A faithful port of homotopy-rs's check (`typecheck.rs`,
`collapse_simplicies`: orientation- and direction-blind label-chain sets after a greedy
union-find collapse) was ruled out: its specification is the greedy algorithm itself, about
1000 lines with no general theorems (`wt/briefs/K2-zero-B.md`). -/
def zeroRefs (sig : Signature) {n : Nat} (cg : Diag (n + 1)) : List (Σ n, Diag n) :=
  let bubs : Diag (n + 1) → List (Diag (n + 2)) := fun x =>
    (bubble sig x).toOption.toList.flatMap (withInv sig)
  ((bubs cg ++ (invD sig cg).toOption.toList.flatMap bubs).map (⟨n + 2, ·⟩)) ++
    ((zeroOri cg).toList.flatMap (withInv sig)).map (⟨n + 1, ·⟩)

/-- **The mixed references of a nonzero point** of an invertible generator with atomic cone (or
inverse cone) `cg`: the contraction `g ; g⁻¹ ; g ⇛ g` and its inverse, the expansion
`g ⇛ g ; g⁻¹ ; g` (homotopy-rs's contraction of a mixed count, measured accepted with its
inverse; `Tests/Typing/OrientUpstream.lean`). Longer alternating words (`g ; g⁻¹ ; g ; g⁻¹ ; g`),
which homotopy-rs also accepts, are not references. -/
def mixRefs (sig : Signature) {n : Nat} (cg : Diag (n + 1)) : List (Σ n, Diag n) :=
  ((tripleContract sig cg).toOption.toList.flatMap (withInv sig)).map (⟨n + 2, ·⟩)

/-- The reference codes at an orientation, from the atomic cone.  The mixed references of a
positive point need `g` both in `inv` and declared invertible, so that a positive point has the
same references for every `inv` containing the declared ones (`refsI_pos_mono`). -/
def refsOf (P : CheckedPres) (inv : Gen → Bool) (g : Gen) :
    Orientation → (Σ n, Diag n) → List (Σ n, Diag n)
  | .pos, ⟨n + 1, cg⟩ =>
    ⟨n + 1, cg⟩ :: if inv g && isInvertible P.sig g then mixRefs P.sig cg else []
  | .pos, x => [x]
  | .neg, ⟨n + 1, cg⟩ => if inv g then ((invD P.sig cg).toOption.map (⟨n + 1, ·⟩)).toList ++
      (invD P.sig cg).toOption.toList.flatMap (mixRefs P.sig) else []
  | .zero, ⟨_ + 1, cg⟩ => if inv g then zeroRefs P.sig cg else []
  | _, _ => []

/-- The reference codes of a label: the atomic cone for a positive point; its inverse for a
negative point of an invertible generator; and the `zeroRefs` of the cone for a zero point of
an invertible generator. -/
def refsI (P : CheckedPres) (inv : Gen → Bool) (c : Cell0) : List (Σ n, Diag n) :=
  match coneOf P c.gen with
  | some x => refsOf P inv c.gen c.ori x
  | none => []

/-- The two sides at a point, against a given reference code. -/
def sidesR (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) (r : Σ n, Diag n) :
    Option ((LL P.sig m).Obj × (LL P.sig m).Obj) := do
  let D ← decD P.sig m d
  let G ← decD P.sig r.1 r.2
  let G' ← idTo P.sig r.1 m G
  let e ← (NbOps.iter (labLevel P.sig) m).nbhd D p
  let N ← (NbOps.iter (labLevel P.sig) m).restrict D e
  pure (N, G')

/-- **The local typing condition with invertible generators**: the point is labelled, and its
neighbourhood has the normal form of one of the label's references. -/
def PointTypedI (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) (p : List Height) :
    Prop :=
  ∃ c, labelAt P.sig m d p = some c ∧ ∃ r ∈ refsI P inv c,
    ∃ N G, sidesR P m d p r = some (N, G) ∧ nf P.sig m N = nf P.sig m G

/-- **Local typing with invertible generators**: every point is typed. -/
def LocalTypedI (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) : Prop :=
  ∀ p ∈ points P.sig m d, PointTypedI P inv m d p

/-- The local condition against one reference, as a Boolean. -/
def refOKI (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) (r : Σ n, Diag n) : Bool :=
  match sidesR P m d p r with
  | some (N, G) => (eqOps P.sig m).eqO (nf P.sig m N) (nf P.sig m G)
  | none => false

/-- The local condition at one point, as a Boolean. -/
def pointOKI (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) (p : List Height) :
    Bool :=
  match labelAt P.sig m d p with
  | some c => (refsI P inv c).any (refOKI P m d p)
  | none => false

/-- The checker. -/
def checkLocalI (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) : Bool :=
  (points P.sig m d).all (pointOKI P inv m d)

theorem refOKI_iff (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height)
    (r : Σ n, Diag n) : refOKI P m d p r = true ↔
      ∃ N G, sidesR P m d p r = some (N, G) ∧ nf P.sig m N = nf P.sig m G := by
  unfold refOKI
  rcases sidesR P m d p r with _ | ⟨N, G⟩
  · simp
  · simp [(eqOps_sound P.sig m).1]

theorem pointOKI_iff (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m)
    (p : List Height) : pointOKI P inv m d p = true ↔ PointTypedI P inv m d p := by
  unfold pointOKI PointTypedI
  rcases labelAt P.sig m d p with _ | c
  · simp
  · simp [List.any_eq_true, refOKI_iff]

/-- **`checkLocalI = true ↔ LocalTypedI`.** -/
theorem checkLocalI_iff (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) :
    checkLocalI P inv m d = true ↔ LocalTypedI P inv m d := by
  simp [checkLocalI, LocalTypedI, List.all_eq_true, pointOKI_iff]

/-! ## Fast evaluation

`checkLocalI` decodes the diagram, cuts out the neighbourhood and normalises it once per
reference of each point (a zero point has up to six).  `checkLocalIF` does that once per point,
and goes through the fast decoder, neighbourhood operations, normaliser and equality of
`checkLocalF`.  It computes the same value (`checkLocalIF_eq`). -/

/-- The neighbourhood `d//p`, through the fast operations. -/
def nbhdIF (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) :
    Option (LL P.sig m).Obj := do
  let D ← decDF P.sig m d
  let e ← (NbOps.iterC (labLevel P.sig) m).nbhd D p
  (NbOps.iterC (labLevel P.sig) m).restrict D e

/-- A reference code, decoded and raised to dimension `m`. -/
def refIF (P : CheckedPres) (m : Nat) (r : Σ n, Diag n) : Option (LL P.sig m).Obj := do
  let G ← decDF P.sig r.1 r.2
  idTo P.sig r.1 m G

theorem sidesR_eq_nbhdIF (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height)
    (r : Σ n, Diag n) :
    sidesR P m d p r = (nbhdIF P m d p).bind fun N => (refIF P m r).map fun G => (N, G) := by
  simp only [sidesR, nbhdIF, refIF, decDF_eq, NbOps.iterC_eq]
  cases hD : decD P.sig m d with
  | none => rfl
  | some D =>
    cases decD P.sig r.1 r.2 with
    | none => cases (NbOps.iter (labLevel P.sig) m).nbhd D p <;> simp
    | some G =>
      cases hG' : idTo P.sig r.1 m G <;>
        cases he : (NbOps.iter (labLevel P.sig) m).nbhd D p <;> simp [hG', he]

/-- `pointOKI`, evaluated fast: the neighbourhood is cut out and normalised once. -/
def pointOKIF (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) (p : List Height) :
    Bool :=
  match labelAt P.sig m d p with
  | some c =>
    match nbhdIF P m d p with
    | some N =>
      let nN := nfF P.sig m N
      (refsI P inv c).any fun r =>
        match refIF P m r with
        | some G => (eqOpsF P.sig m).eqO nN (nfF P.sig m G)
        | none => false
    | none => false
  | none => false

theorem pointOKIF_eq (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m)
    (p : List Height) : pointOKIF P inv m d p = pointOKI P inv m d p := by
  unfold pointOKIF pointOKI refOKI
  rcases labelAt P.sig m d p with _ | c
  · rfl
  simp only [sidesR_eq_nbhdIF]
  rcases nbhdIF P m d p with _ | N
  · simp
  · simp only [Option.bind_some, eqOpsF_eq, nfF_eq]
    congr 1
    funext r
    rcases refIF P m r <;> rfl

/-- `checkLocalI`, evaluated fast. -/
def checkLocalIF (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) : Bool :=
  (points P.sig m d).all (pointOKIF P inv m d)

theorem checkLocalIF_eq (P : CheckedPres) (inv : Gen → Bool) (m : Nat) (d : Diag m) :
    checkLocalIF P inv m d = checkLocalI P inv m d := by
  unfold checkLocalIF checkLocalI
  congr 1
  funext p
  exact pointOKIF_eq P inv m d p

/-! ## Directed generators -/

/-- The atomic cone is a reference of a positive point. -/
theorem cone_mem_refsI (P : CheckedPres) (inv : Gen → Bool) {c : Cell0} (h : c.ori = .pos)
    {x : Σ n, Diag n} (hx : coneOf P c.gen = some x) : x ∈ refsI P inv c := by
  unfold refsI
  rw [hx]
  rcases c with ⟨g, o⟩; simp only at h; subst h
  rcases x with ⟨_ | k, cg⟩ <;> simp [refsOf]

/-- A positive point has more references for a larger `inv`. -/
theorem refsI_pos_mono (P : CheckedPres) {inv inv' : Gen → Bool} {c : Cell0} (h : c.ori = .pos)
    (hi : inv c.gen = true → isInvertible P.sig c.gen = true → inv' c.gen = true)
    {r : Σ n, Diag n} (hr : r ∈ refsI P inv c) : r ∈ refsI P inv' c := by
  unfold refsI at hr ⊢
  rcases c with ⟨g, o⟩; simp only at h hi hr ⊢; subst h
  revert hr
  rcases coneOf P g with _ | ⟨_ | k, cg⟩
  · intro hr; cases hr
  · intro hr; simpa [refsOf] using hr
  · intro hr
    simp only [refsOf, List.mem_cons] at hr ⊢
    rcases hr with hr | hr
    · exact Or.inl hr
    · right
      cases h1 : inv g <;> cases h2 : isInvertible P.sig g <;> simp_all

/-- With no invertible generators a positive point has only its atomic cone. -/
theorem refsI_pos (P : CheckedPres) {c : Cell0} (h : c.ori = .pos) :
    refsI P (fun _ => false) c = (coneOf P c.gen).toList := by
  unfold refsI
  rcases c with ⟨g, o⟩; simp only at h; subst h
  rcases coneOf P g with _ | ⟨_ | k, cg⟩ <;> simp [refsOf]

theorem refsI_false (P : CheckedPres) {c : Cell0} (h : c.ori ≠ .pos) :
    refsI P (fun _ => false) c = [] := by
  unfold refsI
  rcases coneOf P c.gen with _ | ⟨k, cg⟩
  · rfl
  · rcases c with ⟨g, o⟩
    cases o <;> cases k <;> simp_all [refsOf]

/-- Against the atomic cone of the label, `sidesR` is `sides`. -/
theorem sidesR_cone (P : CheckedPres) (m : Nat) (d : Diag m) (p : List Height) {c : Cell0}
    (hc : labelAt P.sig m d p = some c) {x : Σ n, Diag n} (hx : coneOf P c.gen = some x) :
    sidesR P m d p x = sides P m d p := by
  unfold sidesR sides
  rcases x with ⟨k, cg⟩
  simp only [hc, Option.bind_eq_bind, Option.bind_some]
  rcases decD P.sig m d with _ | D
  · rfl
  · simp only [Option.bind_some, hx]

/-- **A diagram typed with positive points only is typed for every set of invertible
generators.** -/
theorem localTypedI_of_localTyped {P : CheckedPres} (inv : Gen → Bool) {m : Nat} {d : Diag m}
    (h : LocalTyped P m d) : LocalTypedI P inv m d := by
  intro p hp
  obtain ⟨⟨c, hc, hpos⟩, N, G, hs, hnf⟩ := h p hp
  rcases hx : coneOf P c.gen with _ | x
  · simp [sides, hc, hx] at hs
  refine ⟨c, hc, x, cone_mem_refsI P inv hpos hx, N, G, ?_, hnf⟩
  rw [sidesR_cone P m d p hc hx]; exact hs

/-- **With no invertible generators, the predicate is `LocalTyped`.** -/
theorem localTypedI_false {P : CheckedPres} {m : Nat} {d : Diag m} :
    LocalTypedI P (fun _ => false) m d ↔ LocalTyped P m d := by
  refine ⟨fun h p hp => ?_, localTypedI_of_localTyped _⟩
  obtain ⟨c, hc, r, hr, N, G, hs, hnf⟩ := h p hp
  by_cases hpos : c.ori = .pos
  · rw [refsI_pos P hpos] at hr
    rcases hx : coneOf P c.gen with _ | x
    · rw [hx] at hr; cases hr
    rw [hx] at hr
    obtain rfl : r = x := by simpa using hr
    exact ⟨⟨c, hc, hpos⟩, N, G, by rw [← sidesR_cone P m d p hc hx]; exact hs, hnf⟩
  · rw [refsI_false P hpos] at hr; cases hr

/-! ## The signature's own invertible generators (decision 13) -/

/-- **Local typing with the presentation's invertible generators**: those marked `invertible`
in the `diagram_signature` (`GenEntry.invertible`). -/
abbrev LocalTypedP (P : CheckedPres) (m : Nat) (d : Diag m) : Prop :=
  LocalTypedI P (isInvertible P.sig) m d

/-- The checker of `LocalTypedP`. -/
abbrev checkLocalP (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  checkLocalI P (isInvertible P.sig) m d

theorem checkLocalP_iff (P : CheckedPres) (m : Nat) (d : Diag m) :
    checkLocalP P m d = true ↔ LocalTypedP P m d :=
  checkLocalI_iff P _ m d

/-- `checkLocalP`, evaluated fast (`checkLocalIF_eq`). -/
abbrev checkLocalPF (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  checkLocalIF P (isInvertible P.sig) m d

theorem checkLocalPF_iff (P : CheckedPres) (m : Nat) (d : Diag m) :
    checkLocalPF P m d = true ↔ LocalTypedP P m d := by
  rw [checkLocalPF, checkLocalIF_eq]; exact checkLocalI_iff P _ m d

/-- **For a directed presentation, `LocalTypedP` is `LocalTyped`.** -/
theorem localTypedP_directed {P : CheckedPres} (hd : directed P.sig = true) {m : Nat}
    {d : Diag m} : LocalTypedP P m d ↔ LocalTyped P m d := by
  have : isInvertible P.sig = fun _ => false := funext (isInvertible_directed hd)
  unfold LocalTypedP; rw [this]; exact localTypedI_false

end Diagram.Typing
