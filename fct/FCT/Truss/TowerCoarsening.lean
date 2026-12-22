module

public import FCT.Truss.SnocTower
public import FCT.Truss.LabelledBundleCoarsening

/-!
# Coarsenings of towers

A *coarsening* of `n`-truss bundles over `B` (DD Term. 2.3.64 at every level, as in Term. 2.3.66
with the identity base map; PLAN §4C 3.2;
`docs/ReferenceResults.md` §3.3) is a ladder of total maps, the identity on `B`, in which each map
lies over the previous one and restricts on every fibre to a 1-truss coarsening (a regular
surjective 1-truss map, `OneTrussStr.Hom.IsCoarsening`).  The fibre over `x` maps to the fibre over
the image of `x`, so the levels above the base are bundle maps over a *moving* base.  This file
defines this notion natively on snoc towers and proves that every coarsening factors as a
coarsening of the top bundle over the fixed base followed by a coarsening of the lower tower with
the pulled-back top bundle (`STower.IsCoarsening.factor`).  This factorisation is the starting
point of Wei's Construction 2.41 to Thm. 2.45 (row CN6); there it is built into the encoding
(compare `diagram`'s `TowerC`), here it is a theorem.

## Main declarations

* `Bundle.HomOver p p' a`: a map of bundles over a base map `a : E →o E'`; `HomOver.fib`, its
  fibre restrictions `p.fibre x → p'.fibre (a x)`; `HomOver.IsCoarsening`; `HomOver.id`,
  `HomOver.comp`.
* `Bundle.HomOver.toPullback`, `Bundle.HomOver.ofPullback`: maps over `a` are fixed-base maps
  into the pullback `a^* p'` (`Bundle.pullback`), coarsenings to coarsenings
  (`isCoarsening_toPullback_iff`, `isCoarsening_ofPullback_iff`).
* `Bundle.pullbackFst p' a : HomOver (p'.pullback a) p' a`, the projection of the pullback, a
  coarsening (fibrewise an isomorphism).
* `STower.IsCoarsening T T' f`: `f` is the top total map of a coarsening of towers, defined by
  recursion on the height; `isCoarsening_snoc_iff`, `IsCoarsening.append`, `IsCoarsening.id`,
  `IsCoarsening.comp`, `IsCoarsening.surjective`, `IsCoarsening.exists_le_of_le_map` (total
  maps of coarsenings are open), `IsCoarsening.lower_unique` (the lower map is determined by the
  top map).
* **`STower.IsCoarsening.factor`**, `STower.IsCoarsening.of_factor`: the top-then-lower
  factorisation `f = π ∘ c₁` with `c₁ : p → a^* p'` a coarsening over the fixed base `E` and
  `(a, π) : (T, a^* p') → (T', p')`; `isCoarsening_snoc_iff_pullback` is the same statement as
  an equivalence.
* Labelled versions: `LSTower.Coarsening A D` (strict labels, `f ⋙ L' = L`), `Coarsening.id`,
  `Coarsening.comp`, `Coarsening.ext`; `LSTower.Out A`, the outgoing coarsenings of `A`
  preordered by factorisation (`R ≤ R'` iff `R'` factors through `R`); `Out.le_def`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Bundle maps over a base map -/

namespace Bundle

variable {E E' E'' F F' F'' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder E'']
  [PartialOrder F] [PartialOrder F'] [PartialOrder F'']

/-- A **map of bundles over a base map** `a : E →o E'`: a monotone map of total posets commuting
with the projections, frame-monotone on fibres. -/
structure HomOver (p : Bundle E F) (p' : Bundle E' F') (a : E →o E') where
  /-- The total map. -/
  toFun : F →o F'
  proj_toFun : ∀ e, p'.proj (toFun e) = a (p.proj e)
  frame_mono : ∀ x ⦃s t : {e : F // p.proj e = x}⦄, (p.fibre x).FLE s t →
    (p'.fibre (a x)).FLE ⟨toFun s.1, (proj_toFun s.1).trans (congrArg a s.2)⟩
      ⟨toFun t.1, (proj_toFun t.1).trans (congrArg a t.2)⟩

namespace HomOver

variable {p : Bundle E F} {p' : Bundle E' F'} {p'' : Bundle E'' F''} {a : E →o E'}
  {b : E' →o E''}

/-- Maps over a base map are determined by their total maps. -/
theorem ext {c d : HomOver p p' a} (h : ∀ e, c.toFun e = d.toFun e) : c = d := by
  rcases c with ⟨f, _, _⟩
  rcases d with ⟨g, _, _⟩
  obtain rfl : f = g := OrderHom.ext _ _ (funext h)
  rfl

/-- The fibre restriction as a function. -/
def fibreMap (c : HomOver p p' a) (x : E) (s : {e : F // p.proj e = x}) :
    {e : F' // p'.proj e = a x} :=
  ⟨c.toFun s.1, (c.proj_toFun s.1).trans (congrArg a s.2)⟩

/-- The **fibre restriction** `c_x : p.fibre x → p'.fibre (a x)`, a 1-truss map. -/
def fib (c : HomOver p p' a) (x : E) : OneTrussStr.Hom (p.fibre x) (p'.fibre (a x)) where
  toFun := c.fibreMap x
  face_mono := fun _ _ h => c.toFun.monotone h
  frame_mono := c.frame_mono x

@[simp] lemma fib_toFun_val (c : HomOver p p' a) (x : E) (s : {e : F // p.proj e = x}) :
    ((c.fib x).toFun s).1 = c.toFun s.1 := rfl

/-- A map over a base map is a **coarsening** if every fibre restriction is. -/
def IsCoarsening (c : HomOver p p' a) : Prop := ∀ x, (c.fib x).IsCoarsening

variable (p) in
/-- The identity map over the identity. -/
def id : HomOver p p OrderHom.id := ⟨OrderHom.id, fun _ => rfl, fun _ _ _ h => h⟩

/-- Composition over the composite base map. -/
def comp (c : HomOver p p' a) (d : HomOver p' p'' b) : HomOver p p'' (b.comp a) where
  toFun := d.toFun.comp c.toFun
  proj_toFun e := (d.proj_toFun _).trans (congrArg b (c.proj_toFun e))
  frame_mono x _ _ h := d.frame_mono (a x) (c.frame_mono x h)

lemma fib_comp (c : HomOver p p' a) (d : HomOver p' p'' b) (x : E) :
    (c.comp d).fib x = (c.fib x).comp (d.fib (a x)) :=
  OneTrussStr.Hom.ext fun _ => rfl

lemma isCoarsening_id : (HomOver.id p).IsCoarsening := fun x => by
  have : (HomOver.id p).fib x = OneTrussStr.Hom.id (p.fibre x) := OneTrussStr.Hom.ext fun _ => rfl
  rw [this]
  exact OneTrussStr.Hom.isCoarsening_id _

lemma IsCoarsening.comp {c : HomOver p p' a} {d : HomOver p' p'' b} (hc : c.IsCoarsening)
    (hd : d.IsCoarsening) : (c.comp d).IsCoarsening := fun x => by
  rw [fib_comp]
  exact (hc x).comp (hd (a x))

/-- Total maps of coarsenings over surjective base maps are surjective. -/
lemma IsCoarsening.surjective {c : HomOver p p' a} (hc : c.IsCoarsening)
    (ha : Function.Surjective a) : Function.Surjective c.toFun := by
  intro e'
  obtain ⟨x, hx⟩ := ha (p'.proj e')
  obtain ⟨s, hs⟩ := (hc x).2 ⟨e', hx.symm⟩
  exact ⟨s.1, congrArg Subtype.val hs⟩

/-- The base map under a map of bundles is determined by the total map. -/
lemma base_unique {a a' : E →o E'} (c : HomOver p p' a) (c' : HomOver p p' a')
    (h : ∀ e, c.toFun e = c'.toFun e) : a = a' := by
  ext x
  obtain ⟨e, rfl⟩ := p.proj_surjective x
  rw [← c.proj_toFun, ← c'.proj_toFun, h]

/-! ### Maps over a base map are fixed-base maps into the pullback -/

/-- A map over `a` as a fixed-base map into the pullback `a^* p'`. -/
def toPullback (c : HomOver p p' a) : Hom p (p'.pullback a) where
  toFun := ⟨fun e => ⟨(p.proj e, c.toFun e), (c.proj_toFun e).symm⟩,
    fun _ _ h => ⟨p.proj.monotone h, c.toFun.monotone h⟩⟩
  proj_toFun _ := rfl
  frame_mono x _ _ h := c.frame_mono x h

@[simp] lemma toPullback_apply (c : HomOver p p' a) (e : F) :
    (c.toPullback.toFun e).1 = (p.proj e, c.toFun e) := rfl

/-- A fixed-base map into the pullback as a map over `a`. -/
def ofPullback (c : Hom p (p'.pullback a)) : HomOver p p' a where
  toFun := ⟨fun e => (c.toFun e).1.2, fun _ _ h => (c.toFun.monotone h).2⟩
  proj_toFun e := (c.toFun e).2.symm.trans (congrArg a (c.proj_toFun e))
  frame_mono x _ _ h := c.frame_mono x h

@[simp] lemma ofPullback_apply (c : Hom p (p'.pullback a)) (e : F) :
    (ofPullback c).toFun e = (c.toFun e).1.2 := rfl

lemma ofPullback_toPullback (c : HomOver p p' a) : ofPullback c.toPullback = c := ext fun _ => rfl

lemma toPullback_ofPullback (c : Hom p (p'.pullback a)) : (ofPullback c).toPullback = c :=
  Hom.ext fun e => Subtype.ext (Prod.ext (c.proj_toFun e).symm rfl)

/-- The fibres of `c.toPullback` are those of `c`, read through `pullFibreIso`. -/
lemma pullFibreIso_toPullback_fib (c : HomOver p p' a) (x : E) (s : {e : F // p.proj e = x}) :
    pullFibreIso a p' x ((c.toPullback.fib x).toFun s) = (c.fib x).toFun s := rfl

theorem isCoarsening_toPullback_iff (c : HomOver p p' a) :
    c.toPullback.IsCoarsening ↔ c.IsCoarsening := by
  refine forall_congr' fun x => ?_
  refine and_congr (forall_congr' fun s => imp_congr Iff.rfl ?_) ?_
  · exact Iff.rfl
  · constructor
    · intro h β
      obtain ⟨s, hs⟩ := h ((pullFibreIso a p' x).symm β)
      refine ⟨s, ?_⟩
      rw [← pullFibreIso_toPullback_fib, hs, OrderIso.apply_symm_apply]
    · intro h β
      obtain ⟨s, hs⟩ := h (pullFibreIso a p' x β)
      refine ⟨s, (pullFibreIso a p' x).injective ?_⟩
      rw [pullFibreIso_toPullback_fib, hs]

theorem isCoarsening_ofPullback_iff (c : Hom p (p'.pullback a)) :
    (ofPullback c).IsCoarsening ↔ c.IsCoarsening := by
  conv_rhs => rw [← toPullback_ofPullback c]
  exact (isCoarsening_toPullback_iff _).symm

end HomOver

/-- A fixed-base bundle map is a map over the identity. -/
def Hom.toHomOver {p : Bundle E F} {p' : Bundle E F'} (c : Hom p p') :
    HomOver p p' OrderHom.id :=
  ⟨c.toFun, c.proj_toFun, c.frame_mono⟩

@[simp] lemma Hom.toHomOver_toFun {p : Bundle E F} {p' : Bundle E F'} (c : Hom p p') :
    c.toHomOver.toFun = c.toFun := rfl

lemma Hom.isCoarsening_toHomOver_iff {p : Bundle E F} {p' : Bundle E F'} (c : Hom p p') :
    c.toHomOver.IsCoarsening ↔ c.IsCoarsening := Iff.rfl

/-- The **projection of the pullback** `a^* p' → p'`, a map over `a`. -/
def pullbackFst (p' : Bundle E' F') (a : E →o E') : HomOver (p'.pullback a) p' a where
  toFun := ⟨fun z => z.1.2, fun _ _ h => h.2⟩
  proj_toFun z := z.2.symm
  frame_mono _ _ _ h := h

/-- The projection of the pullback is a coarsening: fibrewise it is the isomorphism
`pullFibreIso`. -/
lemma isCoarsening_pullbackFst (p' : Bundle E' F') (a : E →o E') :
    (pullbackFst p' a).IsCoarsening := by
  intro x
  have hfib : ∀ s, (pullbackFst p' a |>.fib x).toFun s = pullFibreIso a p' x s := fun _ => rfl
  refine ⟨fun s hs => ?_, fun β => ⟨(pullFibreIso a p' x).symm β, ?_⟩⟩
  · rw [hfib]
    exact hs
  · exact (hfib _).trans (OrderIso.apply_symm_apply _ _)

end Bundle

/-! ### Coarsenings of towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- **Coarsenings of towers.**  `IsCoarsening T T' f` says that `f` is the top total map of a
coarsening `T → T'` over `B`: for height zero `f` is the identity of `B`, and for height `n + 1`
there is a coarsening `a` of the lower towers such that `f` is a coarsening of the top bundles
over `a` (DD Term. 2.3.64, levelwise). -/
def IsCoarsening : {n : ℕ} → {F F' : PartOrd.{u}} → STower B n F → STower B n F' →
    (F →o F') → Prop
  | 0, _, _, base, base, f => f = OrderHom.id
  | _ + 1, _, _, snoc T p, snoc T' p', f =>
    ∃ a, IsCoarsening T T' a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsCoarsening

lemma isCoarsening_base_iff (f : B →o B) : (base : STower B 0 B).IsCoarsening base f ↔
    f = OrderHom.id := Iff.rfl

lemma isCoarsening_snoc_iff {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B n E'} {p : Bundle E F} {p' : Bundle E' F'} {f : F →o F'} :
    (snoc T p).IsCoarsening (snoc T' p') f ↔
      ∃ a, T.IsCoarsening T' a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsCoarsening :=
  Iff.rfl

/-- Assemble a coarsening of snoc towers from a lower coarsening and a top coarsening over it. -/
lemma IsCoarsening.append {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B n E'} {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}
    (ha : T.IsCoarsening T' a) {c : Bundle.HomOver p p' a} (hc : c.IsCoarsening) :
    (snoc T p).IsCoarsening (snoc T' p') c.toFun :=
  ⟨a, ha, c, rfl, hc⟩

lemma IsCoarsening.id {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.IsCoarsening T OrderHom.id := by
  induction T with
  | base => rfl
  | snoc T p ih => exact ⟨_, ih, Bundle.HomOver.id p, rfl, Bundle.HomOver.isCoarsening_id⟩

lemma IsCoarsening.comp {n : ℕ} {F F' F'' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {T'' : STower B n F''} {f : F →o F'} {g : F' →o F''}
    (hf : T.IsCoarsening T' f) (hg : T'.IsCoarsening T'' g) : T.IsCoarsening T'' (g.comp f) := by
  induction T generalizing F' F'' with
  | base =>
    cases T'; cases T''
    obtain rfl : f = OrderHom.id := hf
    obtain rfl : g = OrderHom.id := hg
    rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    cases T'' with | snoc T'' p'' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨b, hb, d, rfl, hd⟩ := hg
    exact ⟨_, ih ha hb, c.comp d, rfl, hc.comp hd⟩

/-- Total maps of tower coarsenings are surjective. -/
lemma IsCoarsening.surjective {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) : Function.Surjective f := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    exact Function.surjective_id
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    exact hc.surjective (ih ha)

/-- The lower map of a coarsening of snoc towers is determined by its top map. -/
lemma IsCoarsening.lower_unique {E E' F F' : PartOrd.{u}} {p : Bundle E F} {p' : Bundle E' F'}
    {a a' : E →o E'} {c : Bundle.HomOver p p' a} {c' : Bundle.HomOver p p' a'}
    (h : c.toFun = c'.toFun) : a = a' :=
  Bundle.HomOver.base_unique c c' fun e => by rw [h]

/-! ### The top-then-lower factorisation -/

/-- **The factorisation theorem.**  A coarsening `f : (T, p) → (T', p')` of snoc towers is
`π ∘ c₁`, where `a : T → T'` is a coarsening of the lower towers, `c₁ : p → a^* p'` is a
coarsening of the top bundle over the fixed base, and `π : (T, a^* p') → (T', p')` is the
pullback projection over `a`; both `(id, c₁)` and `(a, π)` are coarsenings of towers. -/
theorem IsCoarsening.factor {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B n E'} {p : Bundle E F} {p' : Bundle E' F'} {f : F →o F'}
    (hf : (snoc T p).IsCoarsening (snoc T' p') f) :
    ∃ (a : E →o E') (c₁ : Bundle.Hom p (p'.pullback a)), T.IsCoarsening T' a ∧
      c₁.IsCoarsening ∧
      (snoc T p).IsCoarsening (snoc T (p'.pullback a) (F := PartOrd.of _)) c₁.toFun ∧
      (snoc T (p'.pullback a) (F := PartOrd.of _)).IsCoarsening (snoc T' p')
        (Bundle.pullbackFst p' a).toFun ∧
      f = (Bundle.pullbackFst p' a).toFun.comp c₁.toFun := by
  obtain ⟨a, ha, c, rfl, hc⟩ := hf
  have hc₁ : c.toPullback.IsCoarsening := (c.isCoarsening_toPullback_iff).2 hc
  exact ⟨a, c.toPullback, ha, hc₁, ⟨_, IsCoarsening.id T, c.toPullback.toHomOver, rfl, hc₁⟩,
    ⟨a, ha, _, rfl, Bundle.isCoarsening_pullbackFst p' a⟩, rfl⟩

/-- The converse of the factorisation: a lower coarsening `a` and a fixed-base coarsening
`c₁ : p → a^* p'` give a coarsening of towers. -/
theorem IsCoarsening.of_factor {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B n E'} {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}
    (ha : T.IsCoarsening T' a) {c₁ : Bundle.Hom p (p'.pullback a)} (hc₁ : c₁.IsCoarsening) :
    (snoc T p).IsCoarsening (snoc T' p') ((Bundle.pullbackFst p' a).toFun.comp c₁.toFun) :=
  ⟨a, ha, Bundle.HomOver.ofPullback c₁, rfl,
    (Bundle.HomOver.isCoarsening_ofPullback_iff c₁).2 hc₁⟩

/-- The factorisation as an equivalence. -/
theorem isCoarsening_snoc_iff_pullback {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B n E'} {p : Bundle E F} {p' : Bundle E' F'} {f : F →o F'} :
    (snoc T p).IsCoarsening (snoc T' p') f ↔
      ∃ a, T.IsCoarsening T' a ∧ ∃ c₁ : Bundle.Hom p (p'.pullback a), c₁.IsCoarsening ∧
        ∀ e, (c₁.toFun e).1.2 = f e := by
  constructor
  · intro hf
    obtain ⟨a, c₁, ha, hc₁, -, -, rfl⟩ := hf.factor
    exact ⟨a, ha, c₁, hc₁, fun _ => rfl⟩
  · rintro ⟨a, ha, c₁, hc₁, he⟩
    have := IsCoarsening.of_factor ha hc₁
    rwa [show (Bundle.pullbackFst p' a).toFun.comp c₁.toFun = f from OrderHom.ext _ _ (funext he)]
      at this

/-- **Total maps of tower coarsenings are open**: if `e ≤ f b`, then `e = f a` for some `a ≤ b`. -/
theorem IsCoarsening.exists_le_of_le_map {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) {b : F} {e : F'}
    (h : e ≤ f b) : ∃ a, a ≤ b ∧ f a = e := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    exact ⟨e, h, rfl⟩
  | @snoc n E F T p ih =>
    cases T' with | @snoc _ E' F' T' p' =>
    obtain ⟨a, c₁, ha, hc₁, -, -, rfl⟩ := hf.factor
    have hproj : p'.proj e ≤ a (p.proj b) :=
      le_of_le_of_eq (p'.proj.monotone h)
        ((c₁.toFun b).2.symm.trans (congrArg a (c₁.proj_toFun b)))
    obtain ⟨y, hy, hya⟩ := ih ha hproj
    have hle : (⟨(y, e), hya.trans rfl⟩ : Bundle.PullTotal p' a) ≤ c₁.toFun b :=
      ⟨by rw [show (c₁.toFun b).1.1 = p.proj b from c₁.proj_toFun b]; exact hy, h⟩
    obtain ⟨a₀, ha₀, he⟩ := Bundle.Hom.exists_le_of_le_map hc₁ hle
    exact ⟨a₀, ha₀, by simp only [OrderHom.comp_coe, Function.comp_apply]; rw [he]; rfl⟩

end STower

/-! ### Labelled coarsenings and outgoing coarsenings -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- A **labelled coarsening** of labelled snoc towers: a coarsening whose top total map carries
the labels strictly, `f ⋙ L' = L`. -/
structure Coarsening (A D : LSTower B n C) where
  /-- The top total map. -/
  toFun : A.top →o D.top
  isCoarsening : A.tower.IsCoarsening D.tower toFun
  label : toFun.monotone.functor ⋙ D.label = A.label

namespace Coarsening

variable {A D W : LSTower B n C}

theorem ext {c d : Coarsening A D} (h : ∀ e, c.toFun e = d.toFun e) : c = d := by
  rcases c with ⟨f, _, _⟩
  rcases d with ⟨g, _, _⟩
  obtain rfl : f = g := OrderHom.ext _ _ (funext h)
  rfl

lemma functor_comp {X Y Z : Type u} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    (f : X →o Y) (g : Y →o Z) :
    (g.comp f).monotone.functor = f.monotone.functor ⋙ g.monotone.functor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

variable (A) in
/-- The identity coarsening. -/
def id : Coarsening A A where
  toFun := OrderHom.id
  isCoarsening := STower.IsCoarsening.id A.tower
  label := rfl

/-- Composition, in diagrammatic order. -/
def comp (c : Coarsening A D) (d : Coarsening D W) : Coarsening A W where
  toFun := d.toFun.comp c.toFun
  isCoarsening := c.isCoarsening.comp d.isCoarsening
  label := by rw [functor_comp, Functor.assoc, d.label, c.label]

@[simp] lemma comp_toFun (c : Coarsening A D) (d : Coarsening D W) (e : A.top) :
    (c.comp d).toFun e = d.toFun (c.toFun e) := rfl

@[simp] lemma id_toFun (e : A.top) : (Coarsening.id A).toFun e = e := rfl

lemma surjective (c : Coarsening A D) : Function.Surjective c.toFun :=
  c.isCoarsening.surjective

/-- Coarsenings are epimorphisms. -/
lemma cancel {W' : LSTower B n C} (c : Coarsening A D) {d d' : Coarsening D W'}
    (h : ∀ e, d.toFun (c.toFun e) = d'.toFun (c.toFun e)) : d = d' :=
  ext fun e => by obtain ⟨a, rfl⟩ := c.surjective e; exact h a

end Coarsening

/-- An **outgoing coarsening** of `A`: a labelled coarsening out of `A`, with target in the same
universe. -/
structure Out (A : LSTower B n C) where
  /-- The target. -/
  tgt : LSTower B n C
  /-- The coarsening. -/
  map : Coarsening A tgt

variable {A : LSTower B n C}

/-- Outgoing coarsenings are preordered by factorisation: `R ≤ R'` iff `R'` factors through
`R`, so larger means coarser. -/
instance : Preorder (Out A) where
  le R R' := ∃ h : Coarsening R.tgt R'.tgt, R.map.comp h = R'.map
  le_refl R := ⟨Coarsening.id _, Coarsening.ext fun _ => rfl⟩
  le_trans R R' R'' := by
    rintro ⟨h, e⟩ ⟨h', e'⟩
    refine ⟨h.comp h', ?_⟩
    rw [← e', ← e]
    exact Coarsening.ext fun _ => rfl

lemma Out.le_def {R R' : Out A} : R ≤ R' ↔ ∃ h : Coarsening R.tgt R'.tgt, R.map.comp h = R'.map :=
  Iff.rfl

/-- Factorisations through an outgoing coarsening are unique. -/
lemma Out.factor_unique {R R' : Out A} {h h' : Coarsening R.tgt R'.tgt}
    (e : R.map.comp h = R'.map) (e' : R.map.comp h' = R'.map) : h = h' :=
  R.map.cancel fun a => by
    have := congrArg (fun c : Coarsening A R'.tgt => c.toFun a) (e.trans e'.symm)
    exact this

/-- The identity as an outgoing coarsening; it is the least element. -/
def Out.refl (A : LSTower B n C) : Out A := ⟨A, Coarsening.id A⟩

lemma Out.refl_le (R : Out A) : Out.refl A ≤ R := ⟨R.map, Coarsening.ext fun _ => rfl⟩

end LSTower

/-! ### Labelled factorisation -/

namespace Bundle

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {C : Type u₁} [Category.{v₁} C]

/-- The fixed-base part of a labelled map over `a` is labelled by the pulled-back labelling. -/
lemma HomOver.isLabelled_toPullback {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}
    (c : HomOver p p' a) {L : F ⥤ C} {L' : F' ⥤ C} (h : c.toFun.monotone.functor ⋙ L' = L) :
    c.toPullback.IsLabelled L (p'.pullLabel a L') := by
  have e : c.toPullback.functor ⋙
      (show Monotone (fun z : PullTotal p' a => z.1.2) from fun _ _ h => h.2).functor =
      c.toFun.monotone.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  unfold Hom.IsLabelled pullLabel
  rw [← Functor.assoc, e, h]

end Bundle

/-! ### Checks -/

section Checks

/-- The identity of a height-one tower is a coarsening. -/
example : (pointAppearsTower.toSnoc).IsCoarsening pointAppearsTower.toSnoc OrderHom.id :=
  STower.IsCoarsening.id _

end Checks

end FCT.Truss
