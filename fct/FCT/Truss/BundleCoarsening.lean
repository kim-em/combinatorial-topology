module

public import FCT.Truss.Coarsening
public import FCT.Truss.BundleFunctor

/-!
# Coarsenings of 1-truss bundles over a fixed base

A *coarsening* of 1-truss bundles over a fixed base `B` is a monotone map of total posets over
`B` whose restriction to every point fibre is a 1-truss coarsening (regular and surjective,
`OneTrussStr.Hom.IsCoarsening`).  This file proves that coarsenings out of a fixed bundle are
classified by their *retained families*, the forward-stable families of singular elements
(`docs/ReferenceResults.md` row CN5; Wei, §2.4 of the normalisation chapter).  Everything holds
for **all** 1-trusses, open or closed, and over every poset `B`, finite or not.

## Main declarations

* `Bundle.Hom p p'`: maps of bundles over `B`, with fibre restrictions `Hom.fib c x`, 1-truss
  maps.  `Hom.IsCoarsening c`: every fibre restriction is a coarsening (the fibrewise
  definition).  `Hom.retFam c x := ret (c.fib x)`.
* `Hom.isCoarsening_iff`: a bundle map is a coarsening iff its total map is surjective and
  regular (Wei Prop. 2.26, the easy half).  The substantive half of 2.26, that the total map of a
  fibrewise coarsening is a coarsening of posets, is `Hom.le_iff_imageRel` (every arrow fibre of the
  target is the image of the source's), `Hom.exists_lift_le` (arrows lift) and
  `Hom.exists_le_of_le_map` (exact lifting of sources: the total map is open).
* `IsBordism.isBordism_imageRel`: **the image of a bordism under coarsenings of its two ends
  is a bordism**, provided the retained singular elements are carried to retained singular
  elements.  This is the one geometric input; its proof walks along a fibre of the target
  coarsening (`IsBordism.exists_rel_iff_of_map_eq`).
* `Bundle.IsForwardStable`: `σ_{xy}(R x) ⊆ R y` for the singular maps `σ_{xy}` of the arrow
  bordisms (Wei Def. 2.28).  `Hom.isForwardStable_retFam`: retained families are forward-stable
  (Wei 2.29).
* `Bundle.quot`, `Bundle.quotMap`, `Bundle.retFam_quotMap`, `Bundle.exists_retFam_eq`: every
  forward-stable family of singular elements is the retained family of a coarsening (Wei 2.30).
  The quotient is assembled with `Bundle.ofFunctor` from the fibrewise `retQuotMap`; functoriality
  is singular determination (DD Lemma 2.51, `IsBordism.eq_of_sing`).
* `Hom.exists_factor_iff`, `Hom.existsUnique_factor`: **classification** (Wei Prop. 2.35, the
  bundle analogue of CN3(a)): `c'` factors as `h ∘ c` through a coarsening `h` iff
  `retFam c' ⊆ retFam c` fibrewise, and then uniquely.
* `Hom.isoOfRetFamEq`, `Hom.existsUnique_iso_iff`: equal retained families give a unique pair of
  mutually inverse coarsenings under the source (CN3(b) for bundles).

The labelled theory (nontrivial families, closure, normal form) is in
`FCT.Truss.LabelledBundleCoarsening`.

## Design

A bundle map stores its total map `E →o E'`, the equation `p'.proj ∘ c = p.proj`, and frame
monotonicity on each fibre; fibre restrictions are then 1-truss maps by construction.  Retained
families are `∀ x, Set {e // p.proj e = x}`, so Wei's index sets `Fin (numSing)` are replaced by
the singular elements themselves.  Everything (base, total posets, fibres) lives in one universe
`Type u`, as `Bundle.ofFunctor` requires.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v u' v'

/-! ### Image relations of bordisms under coarsenings -/

/-- The **image** of a relation `R` under maps `F`, `G` of its two ends: `α` is related to `β`
iff some `a ↦ α` is related to some `b ↦ β`. -/
def imageRel {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {T' : Type u'}
    [PartialOrder T'] {S' : Type v'} [PartialOrder S'] {X : OneTrussStr T} {Y : OneTrussStr S}
    {X' : OneTrussStr T'} {Y' : OneTrussStr S'} (F : OneTrussStr.Hom X X')
    (G : OneTrussStr.Hom Y Y') (R : T → S → Prop) (α : T') (β : S') : Prop :=
  ∃ a b, F.toFun a = α ∧ G.toFun b = β ∧ R a b

namespace IsBordism

open OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {T' : Type u'}
  [PartialOrder T'] {S' : Type v'} [PartialOrder S'] {X : OneTrussStr T} {Y : OneTrussStr S}
  {X' : OneTrussStr T'} {Y' : OneTrussStr S'} {R : T → S → Prop}

/-- **Columns are frame-convex.**  The elements related to `b` form a frame interval. -/
theorem rel_of_fLE_of_fLE (h : IsBordism X Y R) {a₁ a a₂ : T} {b : S} (h₁ : X.FLE a₁ a)
    (h₂ : X.FLE a a₂) (r₁ : R a₁ b) (r₂ : R a₂ b) : R a b := by
  obtain ⟨b', hb'⟩ := h.exists_rel_right a
  by_cases e : b' = b
  · exact e ▸ hb'
  rcases Y.fLT_or_fLT_of_ne e with hlt | hlt
  · by_cases e₁ : a₁ = a
    · exact e₁ ▸ r₁
    exact (h.bimono (X.fLT_of_fLE_of_ne h₁ e₁) hlt r₁ hb').elim
  · by_cases e₂ : a = a₂
    · exact e₂ ▸ r₂
    exact (h.bimono (X.fLT_of_fLE_of_ne h₂ e₂) hlt hb' r₂).elim

variable {F : Hom X X'} {G : Hom Y Y'}

/-- If `F` retains no more than `G` sees along `R`, then the column of an element `b` that `G`
does not retain lies in a single fibre of `F`. -/
theorem map_eq_of_rel_of_rel (h : IsBordism X Y R) (hF : F.IsRegular)
    (hFS : ∀ a b, a ∈ F.ret → R a b → b ∈ G.ret) {a₁ a₂ : T} {b : S} (hb : b ∉ G.ret)
    (r₁ : R a₁ b) (r₂ : R a₂ b) : F.toFun a₁ = F.toFun a₂ := by
  have key : ∀ {a₁ a₂ : T}, X.FLE a₁ a₂ → R a₁ b → R a₂ b → F.toFun a₁ = F.toFun a₂ :=
    fun hle r₁ r₂ => Hom.map_eq_of_forall_notMem_ret hF hle fun s hs h₁ h₂ =>
      hb (hFS s b hs (h.rel_of_fLE_of_fLE h₁ h₂ r₁ r₂))
  rcases le_total (α := X.Fr) a₁ a₂ with hle | hle
  · exact key hle r₁ r₂
  · exact (key hle r₂ r₁).symm

/-- One step of the walk along a fibre of `G`: across a face relation `b < b'` collapsed by `G`,
the column meets the same fibres of `F`. -/
theorem exists_rel_iff_of_lt (h : IsBordism X Y R) (hF : F.IsRegular) (hG : G.IsRegular)
    (hFS : ∀ a b, a ∈ F.ret → R a b → b ∈ G.ret) {b b' : S} (hbb : b < b')
    (e : G.toFun b = G.toFun b') (α : T') :
    (∃ a, F.toFun a = α ∧ R a b) ↔ (∃ a, F.toFun a = α ∧ R a b') := by
  refine ⟨fun ⟨a, ha, r⟩ => ⟨a, ha, h.mono le_rfl hbb.le r⟩, fun ⟨a, ha, r⟩ => ?_⟩
  obtain ⟨a₀, r₀⟩ := h.exists_rel_left b
  have hb' : b' ∉ G.ret := fun hm => by
    have := hG b (Y.dim_of_lt hbb).1
    rw [e, hm.2] at this
    exact absurd this (by decide)
  exact ⟨a₀, (h.map_eq_of_rel_of_rel hF hFS hb' (h.mono le_rfl hbb.le r₀) r).trans ha, r₀⟩

/-- **The walk along a fibre of `G`.**  Elements of `Y` with the same image under `G` have
columns meeting the same fibres of `F`. -/
theorem exists_rel_iff_of_map_eq (h : IsBordism X Y R) (hF : F.IsRegular) (hG : G.IsRegular)
    (hFS : ∀ a b, a ∈ F.ret → R a b → b ∈ G.ret) {b b' : S} (e : G.toFun b = G.toFun b')
    (α : T') : (∃ a, F.toFun a = α ∧ R a b) ↔ (∃ a, F.toFun a = α ∧ R a b') := by
  have key : ∀ {b b' : S}, Y.FLE b b' → G.toFun b = G.toFun b' →
      ((∃ a, F.toFun a = α ∧ R a b) ↔ (∃ a, F.toFun a = α ∧ R a b')) := by
    intro b b' hle
    refine Y.fLE_induction (b := b') (P := fun m => G.toFun m = G.toFun b' →
      ((∃ a, F.toFun a = α ∧ R a m) ↔ (∃ a, F.toFun a = α ∧ R a b'))) (fun _ => Iff.rfl) ?_ b hle
    intro m k hmk hkb ih e
    have ek : G.toFun k = G.toFun m :=
      Hom.map_eq_of_fLE_of_fLE e (Y.fLE_of_fLT (Y.fLT_of_fCov hmk)) hkb
    refine Iff.trans ?_ (ih (ek.trans e))
    rcases (Y.lt_or_gt_iff_fAdj m k).2 (Or.inl hmk) with hlt | hlt
    · exact h.exists_rel_iff_of_lt hF hG hFS hlt ek.symm α
    · exact (h.exists_rel_iff_of_lt hF hG hFS hlt ek α).symm
  rcases le_total (α := Y.Fr) b b' with hle | hle
  · exact key hle e
  · exact (key hle e.symm).symm

/-- **The image of a bordism under coarsenings is a bordism**, provided `F`-retained elements are
related only to `G`-retained ones. -/
theorem isBordism_imageRel (h : IsBordism X Y R) (hF : F.IsCoarsening) (hG : G.IsCoarsening)
    (hFS : ∀ a b, a ∈ F.ret → R a b → b ∈ G.ret) : IsBordism X' Y' (imageRel F G R) where
  nonempty := by
    obtain ⟨a, b, r⟩ := h.nonempty
    exact ⟨_, _, a, b, rfl, rfl, r⟩
  mono := by
    rintro _ α' β β' hα hβ ⟨a, b, rfl, rfl, r⟩
    have step : imageRel F G R (F.toFun a) β' := by
      rcases eq_or_lt_of_le hβ with e | hlt
      · exact ⟨a, b, rfl, e, r⟩
      obtain ⟨r', t, hrt, er, rfl⟩ := Hom.exists_lift_lt hG hlt
      obtain ⟨a', ha', r''⟩ :=
        (h.exists_rel_iff_of_map_eq hF.1 hG.1 hFS er.symm (F.toFun a)).1 ⟨a, rfl, r⟩
      exact ⟨a', t, ha', rfl, h.mono le_rfl hrt.le r''⟩
    obtain ⟨a₁, b₁, ha₁, rfl, r₁⟩ := step
    rcases eq_or_lt_of_le hα with e | hlt
    · exact ⟨a₁, b₁, ha₁.trans e.symm, rfl, r₁⟩
    obtain ⟨r', s, hrs, er, es⟩ := Hom.exists_lift_lt hF hlt
    have hs : s ∈ F.ret := ⟨(X.dim_of_lt hrs).2, by rw [es]; exact (X'.dim_of_lt hlt).2⟩
    obtain rfl := Hom.eq_of_mem_ret_of_map_eq hF.1 hs (es.trans ha₁.symm)
    exact ⟨r', b₁, er, rfl, h.mono hrs.le le_rfl r₁⟩
  sing_exists := by
    intro α hα
    obtain ⟨s, rfl⟩ := hF.2 α
    have hs : s ∈ F.ret := (Hom.dim_map_eq_zero_iff hF.1).1 hα
    obtain ⟨t, -, r⟩ := h.sing_exists s hs.1
    exact ⟨G.toFun t, (hFS s t hs r).2, s, t, rfl, rfl, r⟩
  sing_unique := by
    rintro _ _ _ - - ⟨a, b, rfl, rfl, r⟩ ⟨a', b', ea, rfl, r'⟩ hα
    have ha : a ∈ F.ret := (Hom.dim_map_eq_zero_iff hF.1).1 hα
    obtain rfl := Hom.eq_of_mem_ret_of_map_eq hF.1 ha ea.symm
    rw [h.sing_unique a b b' (h.dim_eq_zero_of_rel ha.1 r) (h.dim_eq_zero_of_rel ha.1 r') r r' ha.1]
  reg_exists := by
    intro β hβ
    obtain ⟨b, rfl⟩ := hG.2 β
    obtain ⟨a, r⟩ := h.exists_rel_left b
    refine ⟨F.toFun a, (Hom.dim_map_eq_one_iff hF.1).2 fun ha => ?_, a, b, rfl, rfl, r⟩
    have := (hFS a b ha r).2
    rw [hβ] at this
    exact absurd this (by decide)
  reg_unique := by
    rintro _ _ _ - - ⟨a, b, rfl, eb, r⟩ ⟨a', b', rfl, rfl, r'⟩ hβ
    obtain ⟨a₁, ha₁, r₁⟩ :=
      (h.exists_rel_iff_of_map_eq hF.1 hG.1 hFS eb (F.toFun a)).1 ⟨a, rfl, r⟩
    have hb' : b' ∉ G.ret := fun hm => by
      rw [hm.2] at hβ
      exact absurd hβ (by decide)
    exact ha₁.symm.trans (h.map_eq_of_rel_of_rel hF.1 hFS hb' r₁ r')
  bimono := by
    rintro _ _ _ _ hα hβ ⟨a, b', rfl, rfl, r⟩ ⟨a', b, rfl, rfl, r'⟩
    exact h.bimono (Hom.fLT_of_map_fLT hα) (Hom.fLT_of_map_fLT hβ) r r'

end IsBordism

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {E' : Type u}
  [PartialOrder E'] {E'' : Type u} [PartialOrder E'']

/-- The dimension of an element of a fibre, read in the total poset. -/
lemma dim_val (p : Bundle B E) {x : B} (a : {e : E // p.proj e = x}) :
    p.dim a.1 = (p.fibre x).dim a := by
  obtain ⟨e, rfl⟩ := a
  rfl

/-! ### Singular maps and forward-stable families -/

/-- The singular map `σ_{xy}` of the arrow bordism over `x ≤ y`. -/
noncomputable def sing (p : Bundle B E) {x y : B} (h : x ≤ y) :
    {a // (p.fibre x).dim a = 0} → {b // (p.fibre y).dim b = 0} :=
  (p.arrowBordism h).sing

lemma le_sing (p : Bundle B E) {x y : B} (h : x ≤ y) (s : {a // (p.fibre x).dim a = 0}) :
    s.1.1 ≤ (p.sing h s).1.1 :=
  (p.arrowBordism h).rel_sing s

/-- `σ_{xy}(s)` is the unique element of the fibre over `y` above `s`. -/
lemma sing_eq_of_le (p : Bundle B E) {x y : B} (h : x ≤ y) {s : {e : E // p.proj e = x}}
    (hs : (p.fibre x).dim s = 0) {t : {e : E // p.proj e = y}} (hst : s.1 ≤ t.1) :
    (p.sing h ⟨s, hs⟩).1 = t :=
  (p.arrowBordism h).sing_eq hs ((p.arrow h).dim_eq_zero_of_rel hs hst) hst

lemma proj_le_of_le (p : Bundle B E) {x y : B} {s : {e : E // p.proj e = x}}
    {t : {e : E // p.proj e = y}} (hst : s.1 ≤ t.1) : x ≤ y := by
  have := p.proj.monotone hst
  rwa [s.2, t.2] at this

/-- A family `R x` of subsets of the fibres is **forward-stable** if the singular maps carry
`R x` into `R y` for `x ≤ y` (Wei Def. 2.28).  Only the singular elements of `R x` are
transported. -/
def IsForwardStable (p : Bundle B E) (R : ∀ x, Set {e : E // p.proj e = x}) : Prop :=
  ∀ ⦃x y : B⦄ (h : x ≤ y) (s : {a // (p.fibre x).dim a = 0}), s.1 ∈ R x → (p.sing h s).1 ∈ R y

variable {p : Bundle B E}

/-- Forward stability, relationally: a singular element of `R x` below `t` forces `t ∈ R y`. -/
lemma IsForwardStable.mem_of_le {R : ∀ x, Set {e : E // p.proj e = x}}
    (hR : p.IsForwardStable R) {x y : B} {s : {e : E // p.proj e = x}}
    {t : {e : E // p.proj e = y}} (hs : (p.fibre x).dim s = 0) (hsR : s ∈ R x)
    (hst : s.1 ≤ t.1) : t ∈ R y := by
  rw [← p.sing_eq_of_le (p.proj_le_of_le hst) hs hst]
  exact hR _ ⟨s, hs⟩ hsR

lemma isForwardStable_iff {R : ∀ x, Set {e : E // p.proj e = x}} :
    p.IsForwardStable R ↔ ∀ ⦃x y : B⦄ (s : {e : E // p.proj e = x})
      (t : {e : E // p.proj e = y}), (p.fibre x).dim s = 0 → s ∈ R x → s.1 ≤ t.1 → t ∈ R y :=
  ⟨fun hR _ _ _ _ hs hsR hst => hR.mem_of_le hs hsR hst,
    fun hR _ _ h s hs => hR _ _ s.2 hs (p.le_sing h s)⟩

/-! ### Bundle maps -/

variable (p) in
/-- A **map of bundles** over `B`: a monotone map of total posets over `B` that is frame-monotone
on each fibre. -/
structure Hom (p' : Bundle B E') where
  /-- The total map. -/
  toFun : E →o E'
  proj_toFun : ∀ e, p'.proj (toFun e) = p.proj e
  frame_mono : ∀ x ⦃a b : {e : E // p.proj e = x}⦄, (p.fibre x).FLE a b →
    (p'.fibre x).FLE ⟨toFun a.1, (proj_toFun a.1).trans a.2⟩ ⟨toFun b.1, (proj_toFun b.1).trans b.2⟩

namespace Hom

variable {p' : Bundle B E'} {p'' : Bundle B E''}

/-- Bundle maps are determined by their total maps. -/
theorem ext {c d : Hom p p'} (h : ∀ e, c.toFun e = d.toFun e) : c = d := by
  rcases c with ⟨f, _, _⟩
  rcases d with ⟨g, _, _⟩
  obtain rfl : f = g := OrderHom.ext _ _ (funext h)
  rfl

/-- The restriction of a bundle map to the fibre over `x`, as a function. -/
def fibreMap (c : Hom p p') (x : B) (a : {e : E // p.proj e = x}) : {e : E' // p'.proj e = x} :=
  ⟨c.toFun a.1, (c.proj_toFun a.1).trans a.2⟩

@[simp] lemma fibreMap_val (c : Hom p p') (x : B) (a : {e : E // p.proj e = x}) :
    (c.fibreMap x a).1 = c.toFun a.1 := rfl

/-- The **fibre restriction** `c_x` of a bundle map, a 1-truss map. -/
def fib (c : Hom p p') (x : B) : OneTrussStr.Hom (p.fibre x) (p'.fibre x) where
  toFun := c.fibreMap x
  face_mono := fun _ _ h => c.toFun.monotone h
  frame_mono := c.frame_mono x

@[simp] lemma fib_toFun_val (c : Hom p p') (x : B) (a : {e : E // p.proj e = x}) :
    ((c.fib x).toFun a).1 = c.toFun a.1 := rfl

variable (p) in
/-- The identity bundle map. -/
def id : Hom p p := ⟨OrderHom.id, fun _ => rfl, fun _ _ _ h => h⟩

/-- Composition of bundle maps, in diagrammatic order. -/
def comp (c : Hom p p') (d : Hom p' p'') : Hom p p'' where
  toFun := d.toFun.comp c.toFun
  proj_toFun e := (d.proj_toFun _).trans (c.proj_toFun e)
  frame_mono x _ _ h := d.frame_mono x (c.frame_mono x h)

lemma fib_comp (c : Hom p p') (d : Hom p' p'') (x : B) :
    (c.comp d).fib x = (c.fib x).comp (d.fib x) :=
  OneTrussStr.Hom.ext fun _ => rfl

lemma fib_id (x : B) : (Hom.id p).fib x = OneTrussStr.Hom.id (p.fibre x) :=
  OneTrussStr.Hom.ext fun _ => rfl

/-! ### Coarsenings and retained families -/

/-- A **coarsening of bundles**: every fibre restriction is a 1-truss coarsening (regular and
surjective). -/
def IsCoarsening (c : Hom p p') : Prop := ∀ x, (c.fib x).IsCoarsening

/-- The **retained family** of a bundle map: fibrewise, the retained set of `c_x`. -/
def retFam (c : Hom p p') (x : B) : Set {e : E // p.proj e = x} := (c.fib x).ret

lemma isCoarsening_id : (Hom.id p).IsCoarsening := fun x => by
  rw [fib_id]; exact OneTrussStr.Hom.isCoarsening_id _

lemma retFam_id (x : B) : (Hom.id p).retFam x = {a | (p.fibre x).dim a = 0} := by
  rw [retFam, fib_id, OneTrussStr.Hom.ret_id]

lemma IsCoarsening.comp {c : Hom p p'} {d : Hom p' p''} (hc : c.IsCoarsening)
    (hd : d.IsCoarsening) : (c.comp d).IsCoarsening := fun x => by
  rw [fib_comp]; exact (hc x).comp (hd x)

/-- **Wei Prop. 2.26, the fibrewise characterisation (easy half).**  A bundle map is a coarsening
iff its total map is surjective and sends regular elements to regular elements. -/
theorem isCoarsening_iff (c : Hom p p') :
    c.IsCoarsening ↔ Function.Surjective c.toFun ∧ ∀ e, p.dim e = 1 → p'.dim (c.toFun e) = 1 := by
  constructor
  · intro hc
    refine ⟨fun e' => ?_, fun e he => ?_⟩
    · obtain ⟨a, ha⟩ := (hc (p'.proj e')).2 ⟨e', rfl⟩
      exact ⟨a.1, congrArg Subtype.val ha⟩
    · have := (hc (p.proj e)).1 ⟨e, rfl⟩ he
      rwa [← dim_val] at this
  · rintro ⟨hs, hr⟩ x
    refine ⟨fun a ha => ?_, fun α => ?_⟩
    · rw [← dim_val] at ha ⊢
      exact hr a.1 ha
    · obtain ⟨e, he⟩ := hs α.1
      exact ⟨⟨e, (c.proj_toFun e).symm.trans (he ▸ α.2)⟩, Subtype.ext he⟩

lemma IsCoarsening.surjective {c : Hom p p'} (hc : c.IsCoarsening) :
    Function.Surjective c.toFun :=
  ((isCoarsening_iff c).1 hc).1

lemma dim_eq_zero_of_mem_retFam {c : Hom p p'} {x : B} {a : {e : E // p.proj e = x}}
    (h : a ∈ c.retFam x) : (p.fibre x).dim a = 0 := h.1

/-- Retained singular elements are carried to retained elements: if `s` is retained and `s ≤ t`,
then `t` is retained. -/
theorem mem_retFam_of_le (c : Hom p p') {x y : B} {s : {e : E // p.proj e = x}}
    {t : {e : E // p.proj e = y}} (hs : s ∈ c.retFam x) (hst : s.1 ≤ t.1) : t ∈ c.retFam y := by
  have hxy := p.proj_le_of_le hst
  exact ⟨(p.arrow hxy).dim_eq_zero_of_rel hs.1 hst,
    (p'.arrow hxy).dim_eq_zero_of_rel (a := c.fibreMap x s) (b := c.fibreMap y t) hs.2
      (c.toFun.monotone hst)⟩

/-- **Wei 2.28–2.29.**  The retained family of a bundle map is forward-stable.  No coarsening
hypothesis is needed. -/
theorem isForwardStable_retFam (c : Hom p p') : p.IsForwardStable c.retFam :=
  isForwardStable_iff.2 fun _ _ _ _ _ hs hst => c.mem_retFam_of_le hs hst

/-! ### The total map of a coarsening (Wei Prop. 2.26, substantive half) -/

variable {c : Hom p p'}

/-- **Arrow fibres of the target are images.**  Over `x ≤ y`, the arrow bordism of the target of a
coarsening is the image of the arrow bordism of the source. -/
theorem le_iff_imageRel (hc : c.IsCoarsening) {x y : B} (hxy : x ≤ y)
    (α : {e : E' // p'.proj e = x}) (β : {e : E' // p'.proj e = y}) :
    α.1 ≤ β.1 ↔ imageRel (c.fib x) (c.fib y) (fun a b => a.1 ≤ b.1) α β := by
  refine ⟨fun h => ?_, fun ⟨a, b, ha, hb, r⟩ => ha ▸ hb ▸ c.toFun.monotone r⟩
  refine (p'.arrow hxy).le_of_sing ((p.arrow hxy).isBordism_imageRel (hc x) (hc y)
    fun _ _ hs r => c.mem_retFam_of_le hs r) ?_ α β h
  intro α β hα hαβ
  obtain ⟨s, rfl⟩ := (hc x).2 α
  have hs : s ∈ c.retFam x := (OneTrussStr.Hom.dim_map_eq_zero_iff (hc x).1).1 hα
  obtain ⟨t, -, hst⟩ := (p.arrow hxy).sing_exists s hs.1
  refine ⟨s, t, rfl, ?_, hst⟩
  exact (p'.arrow hxy).sing_unique _ _ _ (c.mem_retFam_of_le hs hst).2
    ((p'.arrow hxy).dim_eq_zero_of_rel hα hαβ) (c.toFun.monotone hst) hαβ hα

/-- **Arrows lift along a coarsening.** -/
theorem exists_lift_le (hc : c.IsCoarsening) {e₁ e₂ : E'} (h : e₁ ≤ e₂) :
    ∃ a b, a ≤ b ∧ c.toFun a = e₁ ∧ c.toFun b = e₂ := by
  obtain ⟨a, b, ha, hb, r⟩ := (le_iff_imageRel hc (p'.proj.monotone h) ⟨e₁, rfl⟩ ⟨e₂, rfl⟩).1 h
  exact ⟨a.1, b.1, r, congrArg Subtype.val ha, congrArg Subtype.val hb⟩

/-- **Exact lifting of sources: the total map of a coarsening is open.**  If `e ≤ c b`, then
`e = c a` for some `a ≤ b`. -/
theorem exists_le_of_le_map (hc : c.IsCoarsening) {b : E} {e : E'} (h : e ≤ c.toFun b) :
    ∃ a, a ≤ b ∧ c.toFun a = e := by
  have hxy : p'.proj e ≤ p.proj b := (c.proj_toFun b) ▸ p'.proj.monotone h
  obtain ⟨a₀, b₀, ha₀, hb₀, r⟩ :=
    (le_iff_imageRel hc hxy ⟨e, rfl⟩ (c.fibreMap (p.proj b) ⟨b, rfl⟩)).1 h
  obtain ⟨a, ha, r'⟩ := ((p.arrow hxy).exists_rel_iff_of_map_eq (hc _).1 (hc _).1
    (fun _ _ hs r => c.mem_retFam_of_le hs r) (b' := ⟨b, rfl⟩) hb₀ _).1 ⟨a₀, ha₀, r⟩
  exact ⟨a.1, r', congrArg Subtype.val ha⟩

end Hom

/-! ### The quotient by a forward-stable family (Wei 2.30) -/

section Quotient

variable (p) (R : ∀ x, Set {e : E // p.proj e = x}) (hR : p.IsForwardStable R)

/-- The fibrewise quotient maps `retQuotMap`, keeping the singular elements of `R x`. -/
noncomputable abbrev quotFib (x : B) :
    OneTrussStr.Hom (p.fibre x) ((p.fibre x).retQuotStr (R x)) :=
  (p.fibre x).retQuotMap (R x)

include hR in
lemma quotFib_mem_ret {x y : B} (a : {e : E // p.proj e = x}) (b : {e : E // p.proj e = y})
    (ha : a ∈ (p.quotFib R x).ret) (r : a.1 ≤ b.1) : b ∈ (p.quotFib R y).ret := by
  rw [OneTrussStr.ret_retQuotMap] at ha ⊢
  exact ⟨hR.mem_of_le ha.2 ha.1 r, (p.arrow (p.proj_le_of_le r)).dim_eq_zero_of_rel ha.2 r⟩

include hR in
lemma isBordism_quot {x y : B} (h : x ≤ y) :
    IsBordism ((p.fibre x).retQuotStr (R x)) ((p.fibre y).retQuotStr (R y))
      (imageRel (p.quotFib R x) (p.quotFib R y) (fun a b => a.1 ≤ b.1)) :=
  (p.arrow h).isBordism_imageRel (OneTrussStr.isCoarsening_retQuotMap _ _)
    (OneTrussStr.isCoarsening_retQuotMap _ _) (p.quotFib_mem_ret R hR)

include hR in
lemma quot_sing_row {x y z : B} (h : x ≤ y) (h' : y ≤ z) (α : (p.fibre x).RetQuot (R x))
    (hα : ((p.fibre x).retQuotStr (R x)).dim α = 0) (γ : (p.fibre z).RetQuot (R z)) :
    imageRel (p.quotFib R x) (p.quotFib R z) (fun a b => a.1 ≤ b.1) α γ ↔
      ∃ β, imageRel (p.quotFib R x) (p.quotFib R y) (fun a b => a.1 ≤ b.1) α β ∧
        imageRel (p.quotFib R y) (p.quotFib R z) (fun a b => a.1 ≤ b.1) β γ := by
  obtain ⟨s, rfl⟩ := (OneTrussStr.isCoarsening_retQuotMap _ _).2 α
  have hs : s ∈ (p.quotFib R x).ret :=
    (OneTrussStr.Hom.dim_map_eq_zero_iff (OneTrussStr.isCoarsening_retQuotMap _ _).1).1 hα
  obtain ⟨t, -, hst⟩ := (p.arrow h).sing_exists s hs.1
  have ht := p.quotFib_mem_ret R hR s t hs hst
  obtain ⟨u, -, htu⟩ := (p.arrow h').sing_exists t ht.1
  have hu := p.quotFib_mem_ret R hR t u ht htu
  rw [(p.isBordism_quot R hR (h.trans h')).rel_iff_of_dim_eq_zero hα hu.2
      ⟨s, u, rfl, rfl, hst.trans htu⟩,
    ((p.isBordism_quot R hR h).comp (p.isBordism_quot R hR h')).rel_iff_of_dim_eq_zero hα hu.2
      ⟨_, ⟨s, t, rfl, rfl, hst⟩, ⟨t, u, rfl, rfl, htu⟩⟩]

/-- The functor `B ⥤ TBord` of the quotient: fibrewise `RetQuot`, and the image bordisms. -/
noncomputable def quotFunctor : B ⥤ TBord.{u} where
  obj x := TBord.of ((p.fibre x).retQuotStr (R x))
  map f := Bordism.ofIsBordism (p.isBordism_quot R hR (leOfHom f))
  map_id x := by
    refine Bordism.ext (funext fun α => funext fun β => propext ⟨?_, fun h => ?_⟩)
    · rintro ⟨a, b, rfl, rfl, r⟩
      exact (p.quotFib R x).face_mono r
    · obtain ⟨a, b, hab, rfl, rfl⟩ :=
        OneTrussStr.Hom.exists_lift_le (OneTrussStr.isCoarsening_retQuotMap _ _) h
      exact ⟨a, b, rfl, rfl, hab⟩
  map_comp {x y z} f g := by
    refine Bordism.ext ((p.isBordism_quot R hR (leOfHom (f ≫ g))).eq_of_sing
      ((p.isBordism_quot R hR (leOfHom f)).comp (p.isBordism_quot R hR (leOfHom g))) ?_)
    intro α γ hα
    exact p.quot_sing_row R hR (leOfHom f) (leOfHom g) α hα γ

/-- **The quotient bundle** of `p` by a forward-stable family `R`. -/
noncomputable def quot : Bundle B (Total (p.quotFunctor R hR)) := ofFunctor _

/-- The total map of the quotient. -/
noncomputable def quotToFun : E →o Total (p.quotFunctor R hR) where
  toFun e := ⟨p.proj e, (p.quotFib R (p.proj e)).toFun ⟨e, rfl⟩⟩
  monotone' e e' h := ⟨p.proj.monotone h, ⟨e, rfl⟩, ⟨e', rfl⟩, rfl, rfl, h⟩

lemma fibreIso_quotToFun {x : B} (a : {e : E // p.proj e = x})
    (h : totalProj (p.quotFunctor R hR) (p.quotToFun R hR a.1) = x) :
    fibreIso (p.quotFunctor R hR) x ⟨p.quotToFun R hR a.1, h⟩ = (p.quotFib R x).toFun a := by
  obtain ⟨e, rfl⟩ := a
  rfl

/-- **The quotient map** `p → p.quot R`. -/
noncomputable def quotMap : Hom p (p.quot R hR) where
  toFun := p.quotToFun R hR
  proj_toFun _ := rfl
  frame_mono x a b h := by
    change ((p.fibre x).retQuotStr (R x)).FLE
      (fibreIso (p.quotFunctor R hR) x ⟨p.quotToFun R hR a.1, a.2⟩)
      (fibreIso (p.quotFunctor R hR) x ⟨p.quotToFun R hR b.1, b.2⟩)
    rw [p.fibreIso_quotToFun R hR a a.2, p.fibreIso_quotToFun R hR b b.2]
    exact (p.quotFib R x).frame_mono h

/-- The fibre of the quotient over `x` is `RetQuot`. -/
noncomputable def quotFibreIso (x : B) :
    ((p.quot R hR).fibre x).Iso ((p.fibre x).retQuotStr (R x)) :=
  fibreTrussIso (p.quotFunctor R hR) x

lemma quotMap_fib (x : B) :
    (p.quotMap R hR).fib x = (p.quotFib R x).comp (p.quotFibreIso R hR x).symm.toHom :=
  OneTrussStr.Hom.ext fun a => (fibreIso (p.quotFunctor R hR) x).injective <| by
    change fibreIso _ x ⟨p.quotToFun R hR a.1, a.2⟩ =
      fibreIso _ x ((fibreIso _ x).symm ((p.quotFib R x).toFun a))
    rw [p.fibreIso_quotToFun R hR a a.2]
    exact ((fibreIso (p.quotFunctor R hR) x).apply_symm_apply _).symm

theorem isCoarsening_quotMap : (p.quotMap R hR).IsCoarsening := fun x => by
  rw [quotMap_fib]
  exact (OneTrussStr.isCoarsening_retQuotMap _ _).comp_iso _

/-- The retained family of the quotient map is the singular part of `R`. -/
theorem retFam_quotMap (x : B) :
    (p.quotMap R hR).retFam x = {a | a ∈ R x ∧ (p.fibre x).dim a = 0} := by
  rw [Hom.retFam, quotMap_fib, OneTrussStr.Hom.ret_comp_iso, OneTrussStr.ret_retQuotMap]

theorem retFam_quotMap_of_subset (hsing : ∀ x, ∀ a ∈ R x, (p.fibre x).dim a = 0) :
    (p.quotMap R hR).retFam = R :=
  funext fun x => by
    rw [retFam_quotMap]
    exact Set.ext fun a => ⟨fun h => h.1, fun h => ⟨h, hsing x a h⟩⟩

include hR in
/-- **Wei 2.30.**  Every forward-stable family of singular elements is the retained family of a
coarsening. -/
theorem exists_retFam_eq (hsing : ∀ x, ∀ a ∈ R x, (p.fibre x).dim a = 0) :
    ∃ (E' : Type u) (_ : PartialOrder E') (p' : Bundle B E') (c : Hom p p'),
      c.IsCoarsening ∧ c.retFam = R :=
  ⟨_, _, _, p.quotMap R hR, p.isCoarsening_quotMap R hR, p.retFam_quotMap_of_subset R hR hsing⟩

end Quotient

/-! ### Classification by retained families (Wei Prop. 2.35) -/

namespace Hom

variable {p' : Bundle B E'} {p'' : Bundle B E''} {c : Hom p p'} {c' : Hom p p''}

/-- If `h ∘ c = c'` with `h` fibrewise regular, then `c'` retains no more than `c`. -/
theorem retFam_subset_of_comp {h : Hom p' p''} (hh : ∀ x, (h.fib x).IsRegular)
    (e : ∀ a, h.toFun (c.toFun a) = c'.toFun a) (x : B) : c'.retFam x ⊆ c.retFam x :=
  OneTrussStr.Hom.ret_subset_of_comp (hh x) fun a => Subtype.ext (e a.1)

section Factor

variable (hc : c.IsCoarsening) (hc' : c'.IsCoarsening) (hsub : ∀ x, c'.retFam x ⊆ c.retFam x)

/-- The fibrewise factorisations (CN3(a)). -/
noncomputable def factorFib (x : B) : OneTrussStr.Hom (p'.fibre x) (p''.fibre x) :=
  OneTrussStr.Hom.factor (hc x) (hc' x).1 (hsub x)

lemma factorFib_val_eq (x : B) (a : {e : E' // p'.proj e = x}) :
    ((factorFib hc hc' hsub (p'.proj a.1)).toFun ⟨a.1, rfl⟩).1 =
      ((factorFib hc hc' hsub x).toFun a).1 := by
  obtain ⟨e, rfl⟩ := a
  rfl

/-- The total map of the factorisation. -/
noncomputable def factorFun (e : E') : E'' := ((factorFib hc hc' hsub (p'.proj e)).toFun ⟨e, rfl⟩).1

lemma factorFun_apply (a : E) : factorFun hc hc' hsub (c.toFun a) = c'.toFun a := by
  have := factorFib_val_eq hc hc' hsub (p.proj a) (c.fibreMap (p.proj a) ⟨a, rfl⟩)
  rw [factorFun, fibreMap_val] at *
  rw [this]
  exact congrArg Subtype.val (OneTrussStr.Hom.factor_apply (hc _) (hc' _).1 (hsub _) ⟨a, rfl⟩)

lemma factorFun_fib (x : B) (a : {e : E' // p'.proj e = x})
    (h : p''.proj (factorFun hc hc' hsub a.1) = x) :
    (⟨factorFun hc hc' hsub a.1, h⟩ : {e : E'' // p''.proj e = x}) =
      (factorFib hc hc' hsub x).toFun a :=
  Subtype.ext (factorFib_val_eq hc hc' hsub x a)

/-- **The factorisation** `h : p' → p''` with `h ∘ c = c'`. -/
noncomputable def factor : Hom p' p'' where
  toFun := ⟨factorFun hc hc' hsub, by
    intro e₁ e₂ h
    obtain ⟨a, b, hab, rfl, rfl⟩ := exists_lift_le hc h
    rw [factorFun_apply, factorFun_apply]
    exact c'.toFun.monotone hab⟩
  proj_toFun e := ((factorFib hc hc' hsub (p'.proj e)).toFun ⟨e, rfl⟩).2
  frame_mono x a b h := by
    change (p''.fibre x).FLE ⟨factorFun hc hc' hsub a.1, _⟩ ⟨factorFun hc hc' hsub b.1, _⟩
    rw [factorFun_fib, factorFun_fib]
    exact (factorFib hc hc' hsub x).frame_mono h

lemma factor_apply (a : E) : (factor hc hc' hsub).toFun (c.toFun a) = c'.toFun a :=
  factorFun_apply hc hc' hsub a

lemma factor_fib (x : B) : (factor hc hc' hsub).fib x = factorFib hc hc' hsub x :=
  OneTrussStr.Hom.ext fun a => factorFun_fib hc hc' hsub x a _

theorem isCoarsening_factor : (factor hc hc' hsub).IsCoarsening := fun x => by
  rw [factor_fib]
  exact OneTrussStr.Hom.factor_isCoarsening (hc x) (hc' x) (hsub x)

end Factor

/-- Factorisations through a coarsening are unique. -/
theorem factor_unique (hc : c.IsCoarsening) {h h' : Hom p' p''}
    (e : ∀ a, h.toFun (c.toFun a) = c'.toFun a) (e' : ∀ a, h'.toFun (c.toFun a) = c'.toFun a) :
    h = h' :=
  ext fun y => by
    obtain ⟨a, rfl⟩ := hc.surjective y
    rw [e, e']

/-- **Wei Prop. 2.35, order part.**  A coarsening `c'` factors as `h ∘ c` through a coarsening `c`
by a coarsening `h` iff `retFam c' ⊆ retFam c` fibrewise. -/
theorem exists_factor_iff (hc : c.IsCoarsening) (hc' : c'.IsCoarsening) :
    (∃ h : Hom p' p'', h.IsCoarsening ∧ ∀ a, h.toFun (c.toFun a) = c'.toFun a) ↔
      ∀ x, c'.retFam x ⊆ c.retFam x :=
  ⟨fun ⟨_, hh, e⟩ => retFam_subset_of_comp (fun x => (hh x).1) e,
    fun hsub => ⟨factor hc hc' hsub, isCoarsening_factor hc hc' hsub, factor_apply hc hc' hsub⟩⟩

/-- **Wei Prop. 2.35, uniqueness.** -/
theorem existsUnique_factor (hc : c.IsCoarsening) (hc' : c'.IsCoarsening)
    (hsub : ∀ x, c'.retFam x ⊆ c.retFam x) :
    ∃! h : Hom p' p'', h.IsCoarsening ∧ ∀ a, h.toFun (c.toFun a) = c'.toFun a :=
  ⟨factor hc hc' hsub, ⟨isCoarsening_factor hc hc' hsub, factor_apply hc hc' hsub⟩,
    fun _ hh => factor_unique hc hh.2 (factor_apply hc hc' hsub)⟩

/-- **Equal retained families give isomorphic targets** under the source: an order isomorphism of
total posets over `B`, restricting on each fibre to an isomorphism of 1-trusses
(`isoOfRetFamEq_fib`). -/
noncomputable def isoOfRetFamEq (hc : c.IsCoarsening) (hc' : c'.IsCoarsening)
    (h : c.retFam = c'.retFam) : E' ≃o E'' where
  toFun := (factor hc hc' fun x => (congrFun h x).ge).toFun
  invFun := (factor hc' hc fun x => (congrFun h x).le).toFun
  left_inv y := by
    obtain ⟨a, rfl⟩ := hc.surjective y
    rw [factor_apply, factor_apply]
  right_inv z := by
    obtain ⟨a, rfl⟩ := hc'.surjective z
    rw [factor_apply, factor_apply]
  map_rel_iff' {y y'} := by
    refine ⟨fun hle => ?_,
      fun hle => (factor hc hc' fun x => (congrFun h x).ge).toFun.monotone hle⟩
    obtain ⟨a, rfl⟩ := hc.surjective y
    obtain ⟨b, rfl⟩ := hc.surjective y'
    have := (factor hc' hc fun x => (congrFun h x).le).toFun.monotone hle
    simpa only [Equiv.coe_fn_mk, factor_apply] using this

lemma isoOfRetFamEq_apply (hc : c.IsCoarsening) (hc' : c'.IsCoarsening)
    (h : c.retFam = c'.retFam) (a : E) : isoOfRetFamEq hc hc' h (c.toFun a) = c'.toFun a :=
  factor_apply hc hc' (fun x => (congrFun h x).ge) a

lemma proj_isoOfRetFamEq (hc : c.IsCoarsening) (hc' : c'.IsCoarsening)
    (h : c.retFam = c'.retFam) (e : E') : p''.proj (isoOfRetFamEq hc hc' h e) = p'.proj e :=
  (factor hc hc' fun x => (congrFun h x).ge).proj_toFun e

/-- **Classification of coarsenings with equal retained families.**  Two coarsenings out of `p`
admit mutually inverse coarsenings under `p` iff their retained families agree, and the pair is
then unique. -/
theorem existsUnique_iso_iff (hc : c.IsCoarsening) (hc' : c'.IsCoarsening) :
    (∃! hh : Hom p' p'' × Hom p'' p', hh.1.IsCoarsening ∧ hh.2.IsCoarsening ∧
      (∀ a, hh.1.toFun (c.toFun a) = c'.toFun a) ∧ ∀ a, hh.2.toFun (c'.toFun a) = c.toFun a) ↔
      c.retFam = c'.retFam := by
  constructor
  · rintro ⟨⟨h, h'⟩, ⟨hh, hh', e, e'⟩, -⟩
    exact funext fun x => le_antisymm (retFam_subset_of_comp (fun x => (hh' x).1) e' x)
      (retFam_subset_of_comp (fun x => (hh x).1) e x)
  · intro h
    have h₁ : ∀ x, c'.retFam x ⊆ c.retFam x := fun x => (congrFun h x).ge
    have h₂ : ∀ x, c.retFam x ⊆ c'.retFam x := fun x => (congrFun h x).le
    refine ⟨⟨factor hc hc' h₁, factor hc' hc h₂⟩, ⟨isCoarsening_factor hc hc' h₁,
      isCoarsening_factor hc' hc h₂, factor_apply hc hc' h₁, factor_apply hc' hc h₂⟩, ?_⟩
    rintro ⟨k, k'⟩ ⟨-, -, e, e'⟩
    exact Prod.ext (factor_unique hc e (factor_apply hc hc' h₁))
      (factor_unique hc' e' (factor_apply hc' hc h₂))

end Hom

end Bundle

end FCT.Truss
