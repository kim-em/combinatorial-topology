module

public import FCT.Truss.StratifiedTruss
public import FCT.Truss.Zigzag

/-!
# Normal forms of stratified trusses: the open case of DD Prop. 5.69

`docs/ReferenceResults.md` row CN8, PLAN §5.3 B5.  Dorn–Douglas (arXiv:2112.14700) call a
stratified `n`-truss **normalized** if every label preserving truss coarsening out of it is an
identity (Def. 5.3 `defn:norm-classes`, `pq.tex` L5865), and claim (Prop. 5.69
`prop:truss-reduction-is-confluent`, L6368) that truss coarsenings are **confluent**: all chains
of non-identity truss coarsenings of `T` end in the same normalized truss `NF T`, and the truss
coarsening `T → NF T` is unique.  DD prove this geometrically through joins of open meshes; their
Rmk 5.71 claims a combinatorial pushout proof without giving it.

Here the combinatorial content is derived from CN6 (`LSTower.exists_isTop'`, the terminal
outgoing labelled coarsening), restricted to stratified towers (`FCT.Truss.StratifiedTruss`).
No pushouts are used: the terminal object of the outgoing coarsenings, together with rigidity,
gives everything except termination of chains.

## Main declarations

* `OneTrussStr.Hom.apply_eq_of_surjective`, `STower.IsCoarsening.eq_id`,
  `LSTower.Coarsening.eq_id`: **rigidity** (TW5 for coarsenings).  A coarsening of a tower to
  itself is the identity, because a surjective frame-monotone self-map of a finite linear order
  is the identity.
* `LSTower.isTop_iff_isNormal_tgt`: an outgoing coarsening is terminal iff its target is
  normalized.  Here "normalized" is DD's notion up to isomorphism: `LSTower.IsNormal` is
  equivalent to "every outgoing coarsening is an isomorphism" (`isNormal_iff_forall_isIso`).
  So DD's "no nontrivial coarsening" and terminality agree.
* `LSTower.Coarsening.eq_of_isNormal`: **uniqueness of the arrow**: two coarsenings from the same
  tower into a normalized tower are equal.
* `LSTower.strat_confluence`: **DD Prop. 5.69 without the termination clause**, for stratified
  towers over any base and with any fibres.  There is a normalized stratified coarsening
  `A → N`.  Every coarsening of `A` with normalized target reaches `N` through a unique
  compatible isomorphism, and every coarsening `A → N` equals the chosen one.
* `STower.IsFibOpen`, `STower.IsCoarsening.isFibOpen`: coarsenings of fibrewise-open towers are
  fibrewise open.  On open towers, DD's *open coarsenings* (fibrewise regular surjections of
  open 1-trusses, Term. `term:1-truss-surj` (4)) are therefore exactly the native coarsenings out
  of the tower.  So `strat_confluence` is DD 5.69 for open stratified trusses, minus termination.
  This is the **open case**.
* `Tests.deleteOrders`: the two deletion orders of the singular elements of `𝕋(5, 1)` with
  constant labels reach the same normal form by the same composite coarsening.

## What is not proved here

* **Termination** ("any chain … eventually ends") needs a strict drop of a finite invariant along
  non-invertible coarsenings.  Total cardinality alone does not drop: the point `s` coarsens
  bijectively, and not invertibly, to the point `r` (`Tests.point_not_isNormal`).  The invariant
  has to count singular elements level by level, and the proof needs the converse: a coarsening
  that is bijective and dimension-preserving at every level is an isomorphism.  For the cross
  relations this follows from singular determination (`IsBordism.eq_of_sing`), but the inverse
  tower coarsening has not been built.
* **Mixed and closed trusses.**  DD's coarsenings preserve endpoint types (Term.
  `term:1-truss-surj` (2)), native ones do not.  `Tests.point_not_isNormal` shows that the closed
  point `s`, which is DD-normalized, has the native normal form `r`.  So the native normal form
  of a closed tower is not DD's, and `strat_confluence` does not cover these cases.  `FCT.Truss.StratifiedClosed` treats them at one level.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Rigidity -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T]

/-- A surjective map of a 1-truss to itself is the identity: it is a surjective, hence
bijective, monotone self-map of the finite frame order. -/
theorem Hom.apply_eq_of_surjective {X : OneTrussStr T} (F : Hom X X)
    (hF : Function.Surjective F.toFun) (a : T) : F.toFun a = a := by
  let f : X.Fr → X.Fr := F.toFun
  have hmono : Monotone f := fun _ _ h => F.frame_mono h
  have hinj : Function.Injective f := Finite.injective_iff_surjective.2 hF
  have hs : StrictMono f := hmono.strictMono_of_injective hinj
  have h1 : @LE.le X.Fr _ a (f a) := hs.le_apply
  have h2 : @LE.le X.Frᵒᵈ _ (OrderDual.toDual a) (OrderDual.toDual (f a)) :=
    StrictMono.le_apply (f := OrderDual.toDual ∘ f ∘ OrderDual.ofDual) hs.dual
  exact le_antisymm (α := X.Fr) h2 h1

end OneTrussStr

namespace STower

variable {B : PartOrd.{u}}

/-- **Rigidity of towers**: a coarsening of a snoc tower to itself is the identity. -/
theorem IsCoarsening.eq_id {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {f : F →o F}
    (h : T.IsCoarsening T f) : f = OrderHom.id := by
  induction T with
  | base => exact h
  | snoc T p ih =>
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    obtain rfl := ih ha
    ext e
    exact congrArg Subtype.val
      ((c.fib (p.proj e)).apply_eq_of_surjective (hc _).2 ⟨e, rfl⟩)

/-! ### Fibrewise open towers -/

/-- A snoc tower is **fibrewise open** if every fibre of every bundle is an open 1-truss. -/
def IsFibOpen : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → Prop
  | 0, _, base => True
  | _ + 1, _, snoc T p => T.IsFibOpen ∧ ∀ x, (p.fibre x).IsOpen

end STower

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type u} [PartialOrder S]

/-- **Open coarsenings stay open**: the target of a coarsening of an open 1-truss is open.  The
images of the (regular) frame endpoints are regular and bound every singular element. -/
theorem Hom.IsCoarsening.isOpen {X : OneTrussStr T} {Y : OneTrussStr S} {F : Hom X Y}
    (hF : F.IsCoarsening) (hX : X.IsOpen) : Y.IsOpen := by
  intro b hb
  obtain ⟨a, rfl⟩ := hF.2 b
  have hreg : ∀ m, X.dim m = 1 → Y.dim (F.toFun m) ≠ Y.dim (F.toFun a) := fun m hm => by
    rw [hF.1 m hm, hb]; decide
  have hend : ∀ m, (∀ c, ¬ X.FLT c m) ∨ (∀ c, ¬ X.FLT m c) → X.dim m = 1 := fun m hm => by
    rcases OneTrussStr.fin2_eq_zero_or_one (X.dim m) with h | h
    · obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hX m h
      rcases hm with hm | hm
      · exact absurd hc (hm c)
      · exact absurd hc' (hm c')
    · exact h
  obtain ⟨m, hm⟩ := X.exists_fMin
  obtain ⟨M, hM⟩ := X.exists_fMax
  have hm1 := hend m (.inl fun c hc => not_le_of_gt (α := X.Fr) hc (hm c))
  have hM1 := hend M (.inr fun c hc => not_le_of_gt (α := X.Fr) hc (hM c))
  refine ⟨⟨F.toFun m, ?_⟩, ⟨F.toFun M, ?_⟩⟩
  · refine lt_of_le_of_ne (α := Y.Fr) (F.frame_mono (hm a)) fun h => hreg m hm1 ?_
    exact congrArg Y.dim h
  · refine lt_of_le_of_ne (α := Y.Fr) (F.frame_mono (hM a)) fun h => hreg M hM1 ?_
    exact congrArg Y.dim h.symm

end OneTrussStr

namespace STower

variable {B : PartOrd.{u}}

/-- **Coarsenings of fibrewise-open towers are fibrewise open.** -/
theorem IsCoarsening.isFibOpen {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsCoarsening T' f) (hT : T.IsFibOpen) :
    T'.IsFibOpen := by
  induction T generalizing F' with
  | base => cases T'; trivial
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    refine ⟨ih ha hT.1, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := ha.surjective y
    exact (hc x).isOpen (hT.2 x)

end STower

/-! ### Normal forms of stratified towers -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **Rigidity**: a labelled coarsening of a tower to itself is the identity. -/
theorem Coarsening.eq_id {A : LSTower B n C} (c : Coarsening A A) : c = Coarsening.id A :=
  Coarsening.ext fun e => by rw [STower.IsCoarsening.eq_id c.isCoarsening]; rfl

variable {A : LSTower B n C}

/-- **Terminal iff normalized target.**  An outgoing coarsening is terminal exactly when its
target admits no outgoing coarsening other than isomorphisms.  So DD's normalization
(`defn:norm-classes`, up to isomorphism) and terminality agree. -/
theorem isTop_iff_isNormal_tgt (R : Out A) : IsTop R ↔ R.tgt.IsNormal := by
  refine ⟨isNormal_tgt_of_isTop, fun hR => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isTop' A
  obtain ⟨h, eh⟩ := hQ R
  obtain ⟨k, hk, -⟩ := hR.isIso ⟨Q.tgt, h⟩
  have hQR : Q ≤ R := ⟨k, by
    rw [← eh]
    calc (R.map.comp h).comp k = R.map.comp (h.comp k) := Coarsening.ext fun _ => rfl
      _ = R.map := by rw [show h.comp k = Coarsening.id R.tgt from hk]; exact Coarsening.ext fun _ => rfl⟩
  exact fun R' => (hQ R').trans hQR

/-- **Uniqueness of the arrow**: any two coarsenings from `A` into a normalized tower are equal.
Both factor the terminal coarsening of `A` through isomorphisms, and the comparison of these
isomorphisms is an endo-coarsening, hence the identity by rigidity. -/
theorem Coarsening.eq_of_isNormal {D : LSTower B n C} (hD : D.IsNormal) (c c' : Coarsening A D) :
    c = c' := by
  obtain ⟨Q, hQ⟩ := exists_isTop' A
  obtain ⟨h, eh⟩ := hQ ⟨D, c⟩
  obtain ⟨h', eh'⟩ := hQ ⟨D, c'⟩
  obtain ⟨k, hk, -⟩ := hD.isIso ⟨Q.tgt, h⟩
  obtain ⟨k', hk', -⟩ := hD.isIso ⟨Q.tgt, h'⟩
  change h.comp k = Coarsening.id D at hk
  change h'.comp k' = Coarsening.id D at hk'
  change c.comp h = Q.map at eh
  change c'.comp h' = Q.map at eh'
  have e1 : c = Q.map.comp k := by
    rw [← eh]; exact Coarsening.ext fun e => by
      simp only [Coarsening.comp_toFun]
      exact (congrArg (fun m : Coarsening D D => m.toFun (c.toFun e)) hk).symm
  have e2 : c' = Q.map.comp k' := by
    rw [← eh']; exact Coarsening.ext fun e => by
      simp only [Coarsening.comp_toFun]
      exact (congrArg (fun m : Coarsening D D => m.toFun (c'.toFun e)) hk').symm
  have hkk : k = k' := by
    have h3 := Coarsening.eq_id (k.comp h')
    calc k = k.comp (h'.comp k') := by rw [hk']; exact Coarsening.ext fun _ => rfl
      _ = (k.comp h').comp k' := Coarsening.ext fun _ => rfl
      _ = k' := by rw [h3]; exact Coarsening.ext fun _ => rfl
  rw [e1, e2, hkk]

variable {P : Type u₁} [PartialOrder P]

/-- **DD Prop. 5.69 for stratified towers, without termination.**  A stratified tower `A` has a
normalized stratified coarsening `R : A → N` such that

1. every coarsening of `A` with normalized target reaches `N` by a unique compatible
   isomorphism, so all maximal chains of coarsenings end in `N` up to unique isomorphism;
2. `R` is the only coarsening `A → N`.

Normalization is DD's (every outgoing coarsening is an isomorphism, `isNormal_iff_forall_isIso`).
The coarsenings are DD's label preserving truss coarsenings: the stratified subcategory is closed
under them (`Coarsening.isStrat_tgt`).  No hypothesis on the fibres is made.  Only on
fibrewise-open towers do these coarsenings agree with DD's (`STower.IsCoarsening.isFibOpen`). -/
theorem strat_confluence (A : LSTower B n P) (hA : A.IsStrat) :
    ∃ R : Out A, R.tgt.IsStrat ∧ R.tgt.IsNormal ∧
      (∀ R' : Out A, R'.tgt.IsNormal →
        ∃! h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map ∧ h.IsIso) ∧
      ∀ c : Coarsening A R.tgt, c = R.map := by
  obtain ⟨R, hR⟩ := exists_isTop' A
  have hN := isNormal_tgt_of_isTop hR
  refine ⟨R, R.isStrat_tgt hA, hN, fun R' hR' => ?_, fun c => Coarsening.eq_of_isNormal hN c R.map⟩
  exact existsUnique_iso_of_isTop ((isTop_iff_isNormal_tgt R').2 hR') hR

/-- The open case: a fibrewise-open stratified tower has a fibrewise-open normal form. -/
theorem strat_confluence_open (A : LSTower B n P) (hA : A.IsStrat) (hO : A.tower.IsFibOpen) :
    ∃ R : Out A, R.tgt.IsStrat ∧ R.tgt.IsNormal ∧ R.tgt.tower.IsFibOpen ∧
      (∀ R' : Out A, R'.tgt.IsNormal →
        ∃! h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map ∧ h.IsIso) ∧
      ∀ c : Coarsening A R.tgt, c = R.map := by
  obtain ⟨R, h1, h2, h3, h4⟩ := strat_confluence A hA
  exact ⟨R, h1, h2, R.map.isCoarsening.isFibOpen hO, h3, h4⟩

/-- A coarsening of labelled 1-trusses as a coarsening of towers over the point. -/
def pointCoarsening {T S : Type u} [PartialOrder T] [PartialOrder S] {X : OneTrussStr T}
    {Y : OneTrussStr S} {L : T ⥤ C} {L' : S ⥤ C} (F : OneTrussStr.Hom X Y) (hF : F.IsCoarsening)
    (hL : F.face_mono.functor ⋙ L' = L) : Coarsening (pointTower X L) (pointTower Y L') where
  toFun := OrderHom.mk (α := PartOrd.of T) (β := PartOrd.of S) F.toFun F.face_mono
  isCoarsening := isCoarsening_point hF
  label := hL

end LSTower

/-! ### Checks -/

namespace Tests

open LSTower Coord OneTrussStr

/-- The constant label in the point. -/
abbrev cst (T : Type) [PartialOrder T] : T ⥤ PUnit.{1} := (Functor.const _).obj PUnit.unit

lemma cst_label {T S : Type} [PartialOrder T] [PartialOrder S] {f : T → S} (hf : Monotone f) :
    hf.functor ⋙ cst S = cst T :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- `𝕋(5, 1) → 𝕋(3, 1)` deleting the first singular element `s₁`. -/
def deleteFirst : Hom (str 5 1) (str 3 1) where
  toFun a := ⟨⟨a.idx.val - 2, by omega⟩⟩
  face_mono := by
    intro a b
    revert a b
    decide
  frame_mono := by
    intro a b h
    change a.idx.val - 2 ≤ b.idx.val - 2
    exact Nat.sub_le_sub_right h 2

lemma deleteFirst_isCoarsening : deleteFirst.IsCoarsening := by
  refine ⟨by intro a; revert a; decide, fun y => ⟨⟨⟨y.idx.val + 2, by omega⟩⟩, ?_⟩⟩
  ext
  change y.idx.val + 2 - 2 = y.idx.val
  omega

lemma collapseOpen_isCoarsening : collapseOpen.IsCoarsening :=
  ⟨fun _ _ => rfl, fun _ => ⟨⟨0⟩, Coord.ext (Subsingleton.elim _ _)⟩⟩

/-- `r s r s r`, `r s r` and `r`, with constant labels. -/
abbrev t5 := pointTower (str 5 1) (cst _)
abbrev t3 := pointTower (str 3 1) (cst _)
abbrev t1 := pointTower (str 1 1) (cst _)

/-- The two deletions `t5 → t3`. -/
def delFirst : Coarsening t5 t3 := pointCoarsening deleteFirst deleteFirst_isCoarsening (cst_label _)
def delSecond : Coarsening t5 t3 :=
  pointCoarsening deleteSecond deleteSecond_isCoarsening (cst_label _)
/-- The collapse `t3 → t1`. -/
def collapse3 : Coarsening t3 t1 :=
  pointCoarsening collapseOpen collapseOpen_isCoarsening (cst_label _)

/-- **Two deletion orders.**  Deleting `s₁` first or `s₃` first gives different coarsenings
`t5 → t3`, so arrows into the non-normalized `t3` are not unique.  After the final collapse both
chains reach `t1` by the same coarsening, as `Coarsening.eq_of_isNormal` predicts. -/
theorem deleteOrders : delFirst ≠ delSecond ∧ delFirst.comp collapse3 = delSecond.comp collapse3 := by
  refine ⟨fun h => ?_, Coarsening.ext fun _ => rfl⟩
  have := congrArg (fun c : Coarsening t5 t3 => c.toFun (⟨1⟩ : Coord 5 1)) h
  change (⟨0⟩ : Coord 3 1) = ⟨1⟩ at this
  exact absurd this (by decide)

/-- The closed point `s` and the open point `r`, with constant labels. -/
abbrev s0 := pointTower (str 1 0) (cst _)

/-- The map of the point `s` onto the point `r`: regular (vacuously) and surjective. -/
def sToR : Hom (str 1 0) (str 1 1) where
  toFun _ := ⟨0⟩
  face_mono _ _ _ := le_rfl
  frame_mono _ _ _ := le_refl (α := ℕ) _

/-- **The closed point is not natively normal.**  `s → r` is a bijective native coarsening that
is not an isomorphism, so the native normal form of the closed point `s` is `r`.  In DD, `s` is
normalized: a coarsening must preserve endpoint types (Term. `term:1-truss-surj` (2)).  So
native normal forms of closed towers are not DD's, and termination cannot be measured by
cardinality alone. -/
theorem point_not_isNormal : ¬ s0.IsNormal := by
  intro h
  obtain ⟨d, -, -⟩ := h.isIso ⟨t1, pointCoarsening sToR
    ⟨fun a ha => absurd ha (by revert a; decide), fun _ => ⟨⟨0⟩, Coord.ext (Subsingleton.elim _ _)⟩⟩
    (cst_label _)⟩
  obtain ⟨a, -, c, hc, hreg⟩ := d.isCoarsening
  have := (hreg PUnit.unit).1 ⟨(⟨0⟩ : Coord 1 1), rfl⟩ rfl
  have e : ∀ y : Coord 1 0, (str 1 0).dim y = 1 → False := by decide
  exact e _ this

end Tests

end FCT.Truss
