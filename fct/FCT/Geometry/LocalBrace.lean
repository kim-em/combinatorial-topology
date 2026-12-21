module

public import FCT.Truss.TowerCoarsening
public import FCT.Truss.LabelledComposition

/-!
# Local braces of towers

The **local brace** of an element `x` of the top total poset of a snoc tower is the principal
down-set `Iic x`, organised as a tower of the same height over `Iic (proj x)`: at every level the
elements below the projection of `x` to that level (Wei A.18, A.22, TT `LocalTower.Model`,
statement only).  Under the entrance-path convention (downward opens, PLAN §2.2) `Iic x` is the
open star of the stratum `x`.

* `OneTrussStr.restrict`: a 1-truss restricts to a frame-convex sub-poset, and
  `IsBordism.restrict`: bordisms restrict to frame-convex sub-trusses that contain the singular and
  regular partners of their elements.
* `Bundle.exists_between`: **arrows of a bundle factor through every intermediate fibre**: if
  `a ≤ f` and `proj a ≤ y ≤ proj f`, then `a ≤ b ≤ f` for some `b` over `y`.  The total poset of a
  bundle in total-poset form is therefore the collage of a functor to bordisms.
* `Bundle.restrict p x : Bundle (Iic (proj x)) (Iic x)`: the fibre over `y` is the column
  `{a | proj a = y, a ≤ x}` of the arrow bordism over `y ≤ proj x`, frame-convex by
  `IsBordism.rel_of_fLT_of_fLT'` and nonempty by `exists_rel_left`.
* `STower.localBraceOver T x b hb : STower (Iic b) n (Iic x)` for `hb : T.proj x = b`, and
  `LSTower.localBraceOver` with the restricted labelling.  The base point is a parameter so that
  local braces at `x` and at its image under a coarsening live over the same base.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u' v v'

/-! ### Restriction of 1-trusses and bordisms to frame-convex sub-posets -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {T' : Type u'} [PartialOrder T']

/-- The sub-poset `ι : T' ↪o T` is **frame-convex** in `X`: an element frame-between two elements of
the image is in the image. -/
def IsFrameConvex (X : OneTrussStr T) (ι : T' ↪o T) : Prop :=
  ∀ ⦃a b : T'⦄ ⦃c : T⦄, X.FLT (ι a) c → X.FLT c (ι b) → ∃ d, ι d = c

/-- **Restriction of a 1-truss to a nonempty frame-convex sub-poset**, with the induced frame order
and dimensions. -/
def restrict (X : OneTrussStr T) (ι : T' ↪o T) (hι : X.IsFrameConvex ι) (hne : Nonempty T') :
    OneTrussStr T' :=
  have hcov : ∀ a b : T', @CovBy T' (@LinearOrder.lift' T' T X.frame ι ι.injective).toLT a b ↔
      @CovBy T X.frame.toLT (ι a) (ι b) := by
    intro a b
    constructor
    · rintro ⟨hab, h⟩
      refine ⟨hab, fun c hac hcb => ?_⟩
      obtain ⟨d, rfl⟩ := hι hac hcb
      exact h hac hcb
    · rintro ⟨hab, h⟩
      exact ⟨hab, fun c hac hcb => h hac hcb⟩
  { frame := @LinearOrder.lift' T' T X.frame ι ι.injective
    dim := fun a => X.dim (ι a)
    finite := by have := X.finite; exact Finite.of_injective ι ι.injective
    nonempty := hne
    dim_of_lt := fun a b h => X.dim_of_lt (ι.lt_iff_lt.2 h)
    lt_or_gt_iff := by
      intro a b
      rw [hcov, hcov, ← X.lt_or_gt_iff, ι.lt_iff_lt, ι.lt_iff_lt] }

@[simp] lemma restrict_dim (X : OneTrussStr T) (ι : T' ↪o T) (hι : X.IsFrameConvex ι)
    (hne : Nonempty T') (a : T') : (X.restrict ι hι hne).dim a = X.dim (ι a) := rfl

lemma restrict_fLT (X : OneTrussStr T) (ι : T' ↪o T) (hι : X.IsFrameConvex ι)
    (hne : Nonempty T') {a b : T'} : (X.restrict ι hι hne).FLT a b ↔ X.FLT (ι a) (ι b) := Iff.rfl

lemma restrict_fLE (X : OneTrussStr T) (ι : T' ↪o T) (hι : X.IsFrameConvex ι)
    (hne : Nonempty T') {a b : T'} : (X.restrict ι hι hne).FLE a b ↔ X.FLE (ι a) (ι b) := Iff.rfl

end OneTrussStr

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {T' : Type u'} [PartialOrder T'] {S' : Type v'} [PartialOrder S']
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

/-- **Restriction of a bordism** to frame-convex sub-trusses of source and target that are related,
contain the singular partner of each of their singular elements and the regular partner of each of
their regular elements. -/
lemma restrict (h : IsBordism X Y R) (ι : T' ↪o T) (κ : S' ↪o S) (hι : X.IsFrameConvex ι)
    (hκ : Y.IsFrameConvex κ) (hne : Nonempty T') (hne' : Nonempty S')
    (hrel : ∃ a b, R (ι a) (κ b))
    (hsing : ∀ a, X.dim (ι a) = 0 → ∃ b, Y.dim (κ b) = 0 ∧ R (ι a) (κ b))
    (hreg : ∀ b, Y.dim (κ b) = 1 → ∃ a, X.dim (ι a) = 1 ∧ R (ι a) (κ b)) :
    IsBordism (X.restrict ι hι hne) (Y.restrict κ hκ hne') (fun a b => R (ι a) (κ b)) where
  nonempty := hrel
  mono := fun _ _ _ _ ha hb hab => h.mono (ι.monotone ha) (κ.monotone hb) hab
  sing_exists := hsing
  sing_unique := fun _ _ _ hb hb' h1 h2 ha => κ.injective (h.sing_unique _ _ _ hb hb' h1 h2 ha)
  reg_exists := hreg
  reg_unique := fun _ _ _ ha ha' h1 h2 hb => ι.injective (h.reg_unique _ _ _ ha ha' h1 h2 hb)
  bimono := fun _ _ _ _ haa hbb h1 h2 => h.bimono haa hbb h1 h2

end IsBordism

/-! ### Factorisation of arrows through intermediate fibres -/

namespace Bundle

variable {B : Type v} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- **Arrows of a bundle factor through every intermediate fibre.**  Both `≤` and the composite of
the two arrow bordisms are bordisms over `proj a ≤ proj f`, and their singular rows agree, so they
are equal (`IsBordism.eq_of_sing`). -/
theorem exists_between {a f : E} (h : a ≤ f) {y : B} (h₁ : p.proj a ≤ y) (h₂ : y ≤ p.proj f) :
    ∃ b, p.proj b = y ∧ a ≤ b ∧ b ≤ f := by
  have hxz : p.proj a ≤ p.proj f := h₁.trans h₂
  have hcomp := (p.arrow h₁).comp (p.arrow h₂)
  have key := (p.arrow hxz).eq_of_sing hcomp (fun s t hs => by
    refine ⟨fun hst => ?_, fun ⟨m, h1, h2⟩ => h1.trans h2⟩
    obtain ⟨m, hm, hsm⟩ := (p.arrow h₁).sing_exists s hs
    obtain ⟨t', ht', hmt'⟩ := (p.arrow h₂).sing_exists m hm
    have ht : (p.fibre _).dim t = 0 := (p.arrow hxz).dim_eq_zero_of_rel hs hst
    obtain rfl : t = t' := (p.arrow hxz).sing_unique s t t' ht ht' hst (hsm.trans hmt') hs
    exact ⟨m, hsm, hmt'⟩)
  have : (fun s t => ∃ m : {e : E // p.proj e = y}, s.1 ≤ m.1 ∧ m.1 ≤ t.1)
      (⟨a, rfl⟩ : {e : E // p.proj e = p.proj a}) (⟨f, rfl⟩ : {e : E // p.proj e = p.proj f}) := by
    rw [← key]; exact h
  obtain ⟨m, hm1, hm2⟩ := this
  exact ⟨m.1, m.2, hm1, hm2⟩

/-! ### Restriction of a bundle to a principal down-set -/

variable (x : E)

/-- The projection of `Iic x` onto `Iic (proj x)`. -/
def restrictProj : Set.Iic x →o Set.Iic (p.proj x) :=
  ⟨fun a => ⟨p.proj a.1, p.proj.monotone a.2⟩, fun _ _ h => p.proj.monotone h⟩

/-- The fibre of the restricted bundle over `y`, as a sub-poset of the fibre of `p` over `y`. -/
def restrictEmb (y : Set.Iic (p.proj x)) :
    {a : Set.Iic x // p.restrictProj x a = y} ↪o {e : E // p.proj e = y.1} where
  toFun a := ⟨a.1.1, congrArg Subtype.val a.2⟩
  inj' a b h := by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  map_rel_iff' := Iff.rfl

lemma restrictEmb_convex (y : Set.Iic (p.proj x)) :
    (p.fibre y.1).IsFrameConvex (p.restrictEmb x y) := by
  intro a b c hac hcb
  have hc : c.1 ≤ x := (p.arrow y.2).rel_of_fLT_of_fLT' (b := (⟨x, rfl⟩ : {e : E // p.proj e = p.proj x}))
    (show (p.restrictEmb x y a).1 ≤ x from a.1.2) (show (p.restrictEmb x y b).1 ≤ x from b.1.2)
    hac hcb
  exact ⟨⟨⟨c.1, hc⟩, Subtype.ext c.2⟩, rfl⟩

lemma restrict_nonempty (y : Set.Iic (p.proj x)) :
    Nonempty {a : Set.Iic x // p.restrictProj x a = y} := by
  obtain ⟨a, ha⟩ := (p.arrow y.2).exists_rel_left (⟨x, rfl⟩ : {e : E // p.proj e = p.proj x})
  exact ⟨⟨⟨a.1, ha⟩, Subtype.ext a.2⟩⟩

/-- The fibre of the restricted bundle over `y`: the column of `x` in the arrow bordism over
`y ≤ proj x`. -/
def restrictFibre (y : Set.Iic (p.proj x)) :
    OneTrussStr {a : Set.Iic x // p.restrictProj x a = y} :=
  (p.fibre y.1).restrict (p.restrictEmb x y) (p.restrictEmb_convex x y) (p.restrict_nonempty x y)

/-- **The restriction of a bundle to the principal down-set of `x`**, over the principal down-set
of `proj x`. -/
def restrict : Bundle (Set.Iic (p.proj x)) (Set.Iic x) where
  proj := p.restrictProj x
  fibre := p.restrictFibre x
  arrow {y z} hyz := by
    refine (p.arrow (show y.1 ≤ z.1 from hyz)).restrict (p.restrictEmb x y) (p.restrictEmb x z)
      (p.restrictEmb_convex x y) (p.restrictEmb_convex x z) (p.restrict_nonempty x y)
      (p.restrict_nonempty x z) ?_ ?_ ?_
    · obtain ⟨a⟩ := p.restrict_nonempty x y
      obtain ⟨b, hb, hab, hbx⟩ := p.exists_between a.1.2
        (le_of_eq_of_le (congrArg Subtype.val a.2) hyz) z.2
      exact ⟨a, ⟨⟨b, hbx⟩, Subtype.ext hb⟩, hab⟩
    · intro a ha
      obtain ⟨b, hb, hab, hbx⟩ := p.exists_between a.1.2
        (le_of_eq_of_le (congrArg Subtype.val a.2) hyz) z.2
      refine ⟨⟨⟨b, hbx⟩, Subtype.ext hb⟩, ?_, hab⟩
      exact (p.arrow (show y.1 ≤ z.1 from hyz)).dim_eq_zero_of_rel
        (b := (⟨b, hb⟩ : {e : E // p.proj e = z.1})) ha hab
    · intro b hb
      obtain ⟨a, ha, hab⟩ := (p.arrow (show y.1 ≤ z.1 from hyz)).reg_exists _ hb
      exact ⟨⟨⟨a.1, hab.trans b.1.2⟩, Subtype.ext a.2⟩, ha, hab⟩

@[simp] lemma restrict_proj_val (a : Set.Iic x) : ((p.restrict x).proj a).1 = p.proj a.1 := rfl

/-- Dimensions in the restricted bundle are dimensions in `p`. -/
@[simp] lemma restrict_dim (a : Set.Iic x) : (p.restrict x).dim a = p.dim a.1 := rfl

lemma restrict_fLE {y : Set.Iic (p.proj x)} {a b : {a : Set.Iic x // (p.restrict x).proj a = y}} :
    ((p.restrict x).fibre y).FLE a b ↔
      (p.fibre y.1).FLE ⟨a.1.1, congrArg Subtype.val a.2⟩ ⟨b.1.1, congrArg Subtype.val b.2⟩ :=
  Iff.rfl

/-! ### Restriction of maps over a base map -/

variable {E' F F' : Type u} [PartialOrder E'] [PartialOrder F] [PartialOrder F']

/-- The inclusion of a principal down-set. -/
def _root_.OrderHom.iicVal {X : Type*} [Preorder X] (x : X) : Set.Iic x →o X :=
  ⟨Subtype.val, fun _ _ h => h⟩

/-- A monotone map restricted to principal down-sets. -/
def _root_.OrderHom.restrictIic {X Y : Type*} [Preorder X] [Preorder Y] (g : X →o Y) (x : X)
    (y : Y) (h : g x ≤ y) : Set.Iic x →o Set.Iic y :=
  ⟨fun a => ⟨g a.1, (g.monotone a.2).trans h⟩, fun _ _ hab => g.monotone hab⟩

@[simp] lemma _root_.OrderHom.restrictIic_val {X Y : Type*} [Preorder X] [Preorder Y] (g : X →o Y)
    (x : X) (y : Y) (h : g x ≤ y) (a : Set.Iic x) : (g.restrictIic x y h a).1 = g a.1 := rfl

namespace HomOver

variable {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

lemma map_proj_le (c : HomOver p p' a) {x : F} {y : F'} (hxy : c.toFun x ≤ y) :
    a (p.proj x) ≤ p'.proj y :=
  (c.proj_toFun x).symm.le.trans (p'.proj.monotone hxy)

/-- **Restriction of a map over a base map to principal down-sets.** -/
def restrict (c : HomOver p p' a) (x : F) (y : F') (hxy : c.toFun x ≤ y) :
    HomOver (p.restrict x) (p'.restrict y) (a.restrictIic (p.proj x) (p'.proj y) (c.map_proj_le hxy))
    where
  toFun := c.toFun.restrictIic x y hxy
  proj_toFun e := Subtype.ext (c.proj_toFun e.1)
  frame_mono e _ _ h := c.frame_mono e.1 h

/-- **The total map of a coarsening over a base map is open, fibrewise**: if `t ≤ c b` and `t` lies
over `a e` with `e ≤ proj b`, then `t = c s` for some `s ≤ b` over `e`. -/
theorem exists_le_of_le_map {c : HomOver p p' a} (hc : c.IsCoarsening) {b : F} {e : E}
    (he : e ≤ p.proj b) {t : F'} (ht : p'.proj t = a e) (h : t ≤ c.toFun b) :
    ∃ s, s ≤ b ∧ p.proj s = e ∧ c.toFun s = t := by
  have hc' := (isCoarsening_toPullback_iff c).2 hc
  obtain ⟨s, hs, hst⟩ := Hom.exists_le_of_le_map hc' (b := b)
    (e := (⟨(e, t), ht.symm⟩ : PullTotal p' a)) ⟨he, h⟩
  have := congrArg Subtype.val hst
  exact ⟨s, hs, congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Restrictions of coarsenings to principal down-sets are coarsenings.** -/
theorem IsCoarsening.restrict {c : HomOver p p' a} (hc : c.IsCoarsening) (x : F) (y : F')
    (hxy : c.toFun x = y) : (c.restrict x y hxy.le).IsCoarsening := by
  intro e
  refine ⟨fun s hs => (hc e.1).1 ⟨s.1.1, congrArg Subtype.val s.2⟩ hs, fun t => ?_⟩
  obtain ⟨s, hs, hse, hst⟩ := exists_le_of_le_map hc (b := x) (e := e.1) e.2
    (congrArg Subtype.val t.2) (hxy ▸ t.1.2)
  exact ⟨⟨⟨s, hs⟩, Subtype.ext hse⟩, Subtype.ext (Subtype.ext hst)⟩

end HomOver

end Bundle

/-! ### Local braces of snoc towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- **The local brace of `x`** over a base point `b = proj x`: the tower of principal down-sets of
the projections of `x`, over `Iic b`. -/
def localBraceOver : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) → (x : F) → (b : B) →
    T.proj x = b → STower (PartOrd.of (Set.Iic b)) n (PartOrd.of (Set.Iic x))
  | _, _, base, _, _, rfl => base
  | _, _, snoc T p, x, b, hb => snoc (localBraceOver T (p.proj x) b hb) (p.restrict x)

@[simp] lemma localBraceOver_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F)
    (x : F) (b : B) (hb : (snoc T p).proj x = b) :
    (snoc T p).localBraceOver x b hb = snoc (T.localBraceOver (p.proj x) b hb) (p.restrict x) := rfl

/-- **The dimension signature** of an element of the top total poset: the dimensions of its
projections to the levels `1, …, n`, read in their fibres (Wei `Tower.dimsig`). -/
def dimSig : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → F → (Fin n → Fin 2)
  | _, _, base, _ => Fin.elim0
  | _, _, snoc T p, x => Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj x)) (p.dim x)

@[simp] lemma dimSig_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) (x : F) :
    (snoc T p).dimSig x = Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj x)) (p.dim x) := rfl

lemma snoc_le_snoc_iff {n : ℕ} {s t : Fin n → Fin 2} {i j : Fin 2} :
    Fin.snoc (α := fun _ => Fin 2) s i ≤ Fin.snoc (α := fun _ => Fin 2) t j ↔ s ≤ t ∧ i ≤ j := by
  refine ⟨fun h => ⟨fun k => ?_, ?_⟩, fun ⟨h₁, h₂⟩ k => ?_⟩
  · simpa using h k.castSucc
  · simpa using h (Fin.last n)
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa using h₂
    · simpa using h₁ k

/-- **Local braces keep dimensions**: the dimension signature of `a` in the local brace of `x` is
that of `a` in the tower. -/
@[simp] theorem dimSig_localBraceOver {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) (b : B)
    (hb : T.proj x = b) (a : Set.Iic x) : (T.localBraceOver x b hb).dimSig a = T.dimSig a.1 := by
  induction T generalizing b with
  | base => cases hb; exact funext fun i => i.elim0
  | snoc T p ih =>
    rw [localBraceOver_snoc, dimSig_snoc, dimSig_snoc]
    exact congrArg₂ (Fin.snoc (α := fun _ => Fin 2)) (ih (p.proj x) b hb ((p.restrict x).proj a)) rfl

/-- Coarsenings of towers are over the identity of the base. -/
theorem IsCoarsening.proj_eq {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {T' : STower B n F'}
    {f : F →o F'} (hf : T.IsCoarsening T' f) (x : F) : T'.proj (f x) = T.proj x := by
  induction T generalizing F' with
  | base => cases T'; obtain rfl : f = OrderHom.id := hf; rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, -⟩ := hf
    change T'.proj (p'.proj (c.toFun x)) = T.proj (p.proj x)
    rw [c.proj_toFun, ih ha]

/-- **Coarsenings do not decrease the dimension signature** (regular elements stay regular). -/
theorem IsCoarsening.dimSig_le {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) (x : F) :
    T.dimSig x ≤ T'.dimSig (f x) := by
  induction T generalizing F' with
  | base => exact fun i => i.elim0
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    rw [dimSig_snoc, dimSig_snoc, snoc_le_snoc_iff, c.proj_toFun]
    refine ⟨ih ha (p.proj x), ?_⟩
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim x) with h | h
    · rw [h]; exact Fin.zero_le _
    · rw [h]
      have := (hc (p.proj x)).1 ⟨x, rfl⟩ h
      rw [← Bundle.dim_val] at this
      exact this.ge

/-- **Coarsenings restrict to local braces**: a coarsening `f` restricts to a coarsening of the
local brace of `x` onto the local brace of `f x`, over the same base point. -/
theorem IsCoarsening.localBraceOver {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) (x : F) (y : F')
    (hxy : f x = y) (b : B) (hb : T.proj x = b) (hb' : T'.proj y = b) :
    (T.localBraceOver x b hb).IsCoarsening (T'.localBraceOver y b hb')
      (f.restrictIic x y hxy.le) := by
  induction T generalizing F' b with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    subst hxy
    cases hb
    exact OrderHom.ext _ _ rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    have hpy : a (p.proj x) = p'.proj y := (c.proj_toFun x).symm.trans (congrArg p'.proj hxy)
    exact ⟨_, ih ha (p.proj x) (p'.proj y) hpy b hb hb', c.restrict x y hxy.le, rfl,
      hc.restrict x y hxy⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u'} [Category.{v'} C]

/-- **The labelled local brace** of `x` over `b = proj x`, labelled by restriction. -/
def localBraceOver (A : LSTower B n C) (x : A.top) (b : B) (hb : A.tower.proj x = b) :
    LSTower (PartOrd.of (Set.Iic b)) n C :=
  ⟨PartOrd.of (Set.Iic x), A.tower.localBraceOver x b hb,
    (OrderHom.iicVal x).monotone.functor ⋙ A.label⟩

/-- The apex `x` of its local brace. -/
def apex (A : LSTower B n C) (x : A.top) : Set.Iic x := ⟨x, le_rfl⟩

lemma _root_.OrderHom.restrictIic_functor {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    (g : X →o Y) (x : X) (y : Y) (h : g x ≤ y) :
    (g.restrictIic x y h).monotone.functor ⋙ (OrderHom.iicVal y).monotone.functor =
      (OrderHom.iicVal x).monotone.functor ⋙ g.monotone.functor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

lemma _root_.OrderHom.restrictIic_functor_comp {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    (g : X →o Y) (x : X) (y : Y) (h : g x ≤ y) (L : Y ⥤ C) :
    (g.restrictIic x y h).monotone.functor ⋙ (OrderHom.iicVal y).monotone.functor ⋙ L =
      (OrderHom.iicVal x).monotone.functor ⋙ g.monotone.functor ⋙ L := by
  rw [← Functor.assoc, OrderHom.restrictIic_functor, Functor.assoc]

/-- **Labelled coarsenings restrict to labelled local braces.** -/
def Coarsening.localBraceOver {A D : LSTower B n C} (c : Coarsening A D) (x : A.top) (b : B)
    (hb : A.tower.proj x = b) (hb' : D.tower.proj (c.toFun x) = b) :
    Coarsening (A.localBraceOver x b hb) (D.localBraceOver (c.toFun x) b hb') where
  toFun := c.toFun.restrictIic x (c.toFun x) le_rfl
  isCoarsening := c.isCoarsening.localBraceOver x _ rfl b hb hb'
  label := by
    have := OrderHom.restrictIic_functor_comp c.toFun x (c.toFun x) le_rfl D.label
    rw [c.label] at this
    exact this

@[simp] lemma Coarsening.localBraceOver_apex {A D : LSTower B n C} (c : Coarsening A D) (x : A.top)
    (b : B) (hb : A.tower.proj x = b) (hb' : D.tower.proj (c.toFun x) = b) :
    (c.localBraceOver x b hb hb').toFun (A.apex x) = D.apex (c.toFun x) := rfl

end LSTower

end FCT.Truss
