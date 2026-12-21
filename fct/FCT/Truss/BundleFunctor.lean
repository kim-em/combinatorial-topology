module

public import FCT.Truss.Composition
public import FCT.Truss.Tower

/-!
# 1-truss bundles are functors into the bordism category

DD Obs. 2.74 (`obs:bundles-as-functors`; `docs/ReferenceResults.md` row `U3`) asserts that 1-truss
bundles over a poset `B` correspond to functors `B ⥤ TBord`.  Here bundles are defined as total
posets (`FCT.Truss.Bundle`, book-faithful), and the correspondence is a theorem.

## Main declarations

* `Bundle.arrow_comp`: **the arrow fibres of a bundle compose.**  Over `x ≤ y ≤ z` the arrow
  fibre over `x ≤ z` is the composite of those over `x ≤ y` and `y ≤ z`.  Transitivity gives one
  inclusion; the other is singular determination (DD Lemma 2.51, `IsBordism.le_of_sing`), since
  both are bordisms with the same singular map.  This is the step the book leaves implicit.
* `Bundle.toFunctor : Bundle B E → B ⥤ TBord`: fibres and arrow-fibre bordisms.
* `Bundle.ofFunctor : (B ⥤ TBord) → Bundle B (Bundle.Total F)`: the Grothendieck-style total
  poset `Σ x, F x`, with `(x, a) ≤ (y, b)` iff `x ≤ y` and `F(x ≤ y)` relates `a` to `b`.
* `Bundle.toFunctorOfFunctorIso : (ofFunctor F).toFunctor ≅ F`, and
  `Bundle.totalIso : E ≃o Total p.toFunctor` over `B` (`totalIso_proj`, `totalIso_dim`): the two
  constructions are inverse up to isomorphism.

Bundle *maps* and the resulting equivalence of categories are not set up here.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace Bundle

variable {B : Type u} [PartialOrder B]

/-! ### From bundles to functors -/

section ToFunctor

variable {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- **The arrow fibres of a bundle compose** (the functoriality in DD Obs. 2.74). -/
theorem arrow_comp {x y z : B} (hxy : x ≤ y) (hyz : y ≤ z) (a : {e : E // p.proj e = x})
    (c : {e : E // p.proj e = z}) :
    a.1 ≤ c.1 ↔ ∃ b : {e : E // p.proj e = y}, a.1 ≤ b.1 ∧ b.1 ≤ c.1 := by
  have hD := p.arrow (hxy.trans hyz)
  have hC := (p.arrow hxy).comp (p.arrow hyz)
  have hCD : ∀ a c, (∃ b : {e : E // p.proj e = y}, a.1 ≤ b.1 ∧ b.1 ≤ c.1) →
      (a : {e : E // p.proj e = x}).1 ≤ (c : {e : E // p.proj e = z}).1 :=
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  refine ⟨hD.le_of_sing hC ?_ a c, hCD a c⟩
  intro a c ha hac
  obtain ⟨c₀, hc₀, hac₀⟩ := hC.sing_exists a ha
  obtain rfl := hD.sing_unique a c c₀ (hD.dim_eq_zero_of_rel ha hac) hc₀ hac (hCD a c₀ hac₀) ha
  exact hac₀

/-- The functor `B ⥤ TBord` of a bundle: fibres and arrow-fibre bordisms. -/
noncomputable def toFunctor : B ⥤ TBord.{u} where
  obj x := TBord.of (p.fibre x)
  map f := p.arrowBordism (leOfHom f)
  map_id _ := Bordism.ext rfl
  map_comp f g := Bordism.ext <| funext fun a => funext fun c => propext <|
    p.arrow_comp (leOfHom f) (leOfHom g) a c

@[simp] lemma toFunctor_map_rel {x y : B} (f : x ⟶ y) (a : {e : E // p.proj e = x})
    (b : {e : E // p.proj e = y}) : (p.toFunctor.map f).rel a b ↔ a.1 ≤ b.1 := Iff.rfl

end ToFunctor

/-! ### From functors to bundles -/

section OfFunctor

variable (F : B ⥤ TBord.{u})

lemma map_rel_refl (x : B) (h : x ≤ x) (a b : (F.obj x).carrier) :
    (F.map (homOfLE h)).rel a b ↔ a ≤ b := by
  rw [Subsingleton.elim (homOfLE h) (𝟙 x), F.map_id]
  rfl

lemma map_rel_trans {x y z : B} (h : x ≤ y) (h' : y ≤ z) (a : (F.obj x).carrier)
    (c : (F.obj z).carrier) :
    (F.map (homOfLE (h.trans h'))).rel a c ↔
      ∃ b, (F.map (homOfLE h)).rel a b ∧ (F.map (homOfLE h')).rel b c := by
  rw [Subsingleton.elim (homOfLE (h.trans h')) (homOfLE h ≫ homOfLE h'), F.map_comp]
  rfl

/-- The total poset `Σ x, F x` of a functor `F : B ⥤ TBord`. -/
@[ext] structure Total where
  /-- The base point. -/
  base : B
  /-- The point of the fibre. -/
  pt : (F.obj base).carrier

instance : PartialOrder (Total F) where
  le e e' := ∃ h : e.base ≤ e'.base, (F.map (homOfLE h)).rel e.pt e'.pt
  le_refl e := ⟨le_rfl, (map_rel_refl F _ _ _ _).2 le_rfl⟩
  le_trans := fun _ _ _ ⟨h₁, r₁⟩ ⟨h₂, r₂⟩ => ⟨h₁.trans h₂, (map_rel_trans F h₁ h₂ _ _).2 ⟨_, r₁, r₂⟩⟩
  le_antisymm := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨h₁, r₁⟩ ⟨h₂, r₂⟩
    obtain rfl := le_antisymm h₁ h₂
    rw [map_rel_refl] at r₁ r₂
    exact congrArg (Total.mk x) (le_antisymm r₁ r₂)

lemma total_le_iff {x y : B} (a : (F.obj x).carrier) (b : (F.obj y).carrier) :
    (Total.mk x a : Total F) ≤ Total.mk y b ↔ ∃ h : x ≤ y, (F.map (homOfLE h)).rel a b := Iff.rfl

/-- The projection of the total poset. -/
def totalProj : Total F →o B := ⟨Total.base, fun _ _ h => h.1⟩

/-- The fibre of `Total F` over `x` is `F x`. -/
def fibreIso (x : B) : {e : Total F // totalProj F e = x} ≃o (F.obj x).carrier where
  toFun e := cast (congrArg (fun y => (F.obj y).carrier) e.2) e.1.pt
  invFun a := ⟨⟨x, a⟩, rfl⟩
  left_inv := by rintro ⟨⟨y, a⟩, rfl⟩; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨y, a⟩, rfl⟩ ⟨⟨y', b⟩, h⟩
    obtain rfl : y' = y := h
    exact (map_rel_refl F _ le_rfl a b).symm.trans
      ⟨fun r => ⟨le_rfl, r⟩, fun ⟨_, r⟩ => r⟩

@[simp] lemma fibreIso_mk (x : B) (a : (F.obj x).carrier) :
    fibreIso F x ⟨⟨x, a⟩, rfl⟩ = a := rfl

/-- **The bundle of a functor `B ⥤ TBord`.** -/
def ofFunctor : Bundle B (Total F) where
  proj := totalProj F
  fibre x := (F.obj x).str.ofOrderIso (fibreIso F x)
  arrow {x y} h := by
    refine ((F.map (homOfLE h)).isBordism.comap (fibreIso F x) (fibreIso F y)).congr ?_
    rintro ⟨⟨_, a⟩, rfl⟩ ⟨⟨_, b⟩, rfl⟩
    exact ⟨fun r => ⟨h, r⟩, fun ⟨_, r⟩ => r⟩

end OfFunctor

/-! ### The round trips -/

section RoundTrip

variable (F : B ⥤ TBord.{u})

/-- The fibre of `ofFunctor F` over `x` is isomorphic, as a 1-truss, to `F x`. -/
def fibreTrussIso (x : B) : ((ofFunctor F).fibre x).Iso (F.obj x).str where
  toOrderIso := fibreIso F x
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

/-- **Functor → bundle → functor is the identity up to isomorphism.** -/
noncomputable def toFunctorOfFunctorIso : (ofFunctor F).toFunctor ≅ F :=
  NatIso.ofComponents (fun x => TBord.isoOfIso (X := TBord.of _) (Y := F.obj x)
    (fibreTrussIso F x)) <| by
    intro x y f
    apply Bordism.ext
    funext a c
    apply propext
    obtain ⟨⟨_, a⟩, rfl⟩ := a
    -- both sides are `F f` applied to `(a, c)`
    have hf : f = homOfLE (leOfHom f) := rfl
    change (∃ b, _ ∧ _) ↔ ∃ b, _ ∧ _
    constructor
    · rintro ⟨⟨⟨_, b⟩, rfl⟩, ⟨_, r⟩, hbc⟩
      exact ⟨a, le_rfl, (F.map f).isBordism.mono le_rfl hbc (hf ▸ r)⟩
    · rintro ⟨a', haa', r⟩
      refine ⟨⟨⟨y, c⟩, rfl⟩, ⟨leOfHom f, ?_⟩, le_rfl⟩
      exact (F.map f).isBordism.mono haa' le_rfl (hf ▸ r)

variable {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- **Bundle → functor → bundle is the identity up to isomorphism** of total posets over `B`. -/
def totalIso : E ≃o Total p.toFunctor where
  toFun e := ⟨p.proj e, ⟨e, rfl⟩⟩
  invFun e := e.pt.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, he⟩⟩ => by subst he; rfl
  map_rel_iff' := by
    intro e e'
    exact ⟨fun ⟨_, r⟩ => r, fun h => ⟨p.proj.monotone h, h⟩⟩

@[simp] lemma totalIso_proj (e : E) : totalProj p.toFunctor (p.totalIso e) = p.proj e := rfl

@[simp] lemma totalIso_dim (e : E) : (ofFunctor p.toFunctor).dim (p.totalIso e) = p.dim e := rfl

end RoundTrip

end Bundle

end FCT.Truss
