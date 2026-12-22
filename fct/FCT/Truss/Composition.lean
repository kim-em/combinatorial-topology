module

public import FCT.Truss.Determination
public import Mathlib.CategoryTheory.Opposites

/-!
# The bordism category of 1-trusses

Composition of bordisms (Dorn–Douglas, *Framed combinatorial topology*, Def. 2.1.59 and Obs. 2.1.58;
`docs/ReferenceResults.md` row `BD2`), the category `TBord` whose objects are **all** 1-trusses
and whose morphisms are bordisms, duality of bordisms, and the coordinate skeleton.

## Main declarations

* `IsBordism.id`: the face order of any 1-truss is a bordism, the identity bordism.
* `IsBordism.comp`: **DD Obs 2.1.58.**  The relational composite of two bordisms is a bordism.
  Uniqueness of singular images uses the singular-row lemma, uniqueness of regular preimages the
  regular-column lemma of `FCT.Truss.Determination`; bimonotonicity reduces to that of a factor,
  or, when the middle witnesses agree, to the row and column lemmas.
* `Bordism.id`, `Bordism.comp`, with `id_comp`, `comp_id`, `assoc`.  The singular map of a
  composite is the composite of singular maps (by definition).
* `TBord`: bundled 1-trusses, with `Category TBord` given by bordisms.
* `Bordism.dual`, `TBord.dualFunctor : TBord ⥤ TBordᵒᵖ`: duality `R ↦ R†`, contravariant, with
  `dual_comp` and `dual_id`; the involution `OneTrussStr.dualDualIso : X†† ≅ X` and
  `TBord.dualDualIso : (·)†† ≅ 𝟭`.
* `Bordism.ofIso`, `TBord.isoOfIso`, `TBord.isoCoord`: an isomorphism of 1-trusses is an
  isomorphism in `TBord`, so by the classification every object is isomorphic to a coordinate
  object `𝕋(n, d)`.

## Universes

`TBord.{u}` has carriers in `Type u` and morphisms in `Type u` (relations are `Prop`-valued).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OneTrussStr

universe u v w

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

namespace OneTrussStr

lemma fLT_irrefl (X : OneTrussStr T) (a : T) : ¬ X.FLT a a := lt_irrefl (α := X.Fr) a

/-- The frame order is read off from coordinates. -/
lemma coord_fLT_iff (X : OneTrussStr T) {a b : T} :
    (Coord.str X.card X.initDim).FLT (X.coord a) (X.coord b) ↔ X.FLT a b := by
  rw [Coord.str_fLT]
  exact Fin.lt_def.symm.trans X.pos.lt_iff_lt

end OneTrussStr

namespace IsBordism

/-- **The identity bordism**: the face order of a 1-truss is a bordism. -/
theorem id (X : OneTrussStr T) : IsBordism X X (· ≤ ·) where
  nonempty := by obtain ⟨a⟩ := X.nonempty; exact ⟨a, a, le_rfl⟩
  mono := fun _ _ _ _ ha hb h => ha.trans (h.trans hb)
  sing_exists := fun a ha => ⟨a, ha, le_rfl⟩
  sing_unique := fun a b b' _ _ hb hb' ha =>
    (X.eq_of_le_of_dim_eq_zero hb ha).symm.trans (X.eq_of_le_of_dim_eq_zero hb' ha)
  reg_exists := fun b hb => ⟨b, hb, le_rfl⟩
  reg_unique := fun a a' b _ _ ha ha' hb =>
    (X.eq_of_le_of_dim_eq_one ha hb).trans (X.eq_of_le_of_dim_eq_one ha' hb).symm
  bimono := fun a a' b b' haa hbb h1 h2 =>
    (Coord.isBordism_le (n := X.card) (d := X.initDim)).bimono
      (X.coord_fLT_iff.2 haa) (X.coord_fLT_iff.2 hbb)
      (X.coord_le_iff.2 h1) (X.coord_le_iff.2 h2)

/-- **DD Obs 2.1.58: bordisms compose.** -/
theorem comp {R : T → S → Prop} {Q : S → U → Prop} (h : IsBordism X Y R)
    (h' : IsBordism Y Z Q) : IsBordism X Z (fun a c => ∃ b, R a b ∧ Q b c) where
  nonempty := by
    obtain ⟨b⟩ := Y.nonempty
    obtain ⟨a, hab⟩ := h.exists_rel_left b
    obtain ⟨c, hbc⟩ := h'.exists_rel_right b
    exact ⟨a, c, b, hab, hbc⟩
  mono := fun _ _ _ _ ha hc ⟨b, hab, hbc⟩ => ⟨b, h.mono ha le_rfl hab, h'.mono le_rfl hc hbc⟩
  sing_exists := fun a ha => by
    obtain ⟨b, hb, hab⟩ := h.sing_exists a ha
    obtain ⟨c, hc, hbc⟩ := h'.sing_exists b hb
    exact ⟨c, hc, b, hab, hbc⟩
  sing_unique := by
    rintro a c c' hc hc' ⟨b, hab, hbc⟩ ⟨b', hab', hbc'⟩ ha
    have hb := h.dim_eq_zero_of_rel ha hab
    obtain rfl : b = b' :=
      h.sing_unique a b b' hb (h.dim_eq_zero_of_rel ha hab') hab hab' ha
    exact h'.sing_unique b c c' hc hc' hbc hbc' hb
  reg_exists := fun c hc => by
    obtain ⟨b, hb, hbc⟩ := h'.reg_exists c hc
    obtain ⟨a, ha, hab⟩ := h.reg_exists b hb
    exact ⟨a, ha, b, hab, hbc⟩
  reg_unique := by
    rintro a a' c ha ha' ⟨b, hab, hbc⟩ ⟨b', hab', hbc'⟩ hc
    have hb := h'.dim_eq_one_of_rel hc hbc
    obtain rfl : b = b' :=
      h'.reg_unique b b' c hb (h'.dim_eq_one_of_rel hc hbc') hbc hbc' hc
    exact h.reg_unique a a' b ha ha' hab hab' hb
  bimono := by
    rintro a a' c c' haa hcc ⟨b, hab, hbc'⟩ ⟨b', hab', hb'c⟩
    by_cases e : b = b'
    · subst e
      rcases fin2_eq_zero_or_one (Y.dim b) with hb | hb
      · obtain rfl := h'.sing_unique b c c' (h'.dim_eq_zero_of_rel hb hb'c)
          (h'.dim_eq_zero_of_rel hb hbc') hb'c hbc' hb
        exact Z.fLT_irrefl _ hcc
      · obtain rfl := h.reg_unique a a' b (h.dim_eq_one_of_rel hb hab)
          (h.dim_eq_one_of_rel hb hab') hab hab' hb
        exact X.fLT_irrefl _ haa
    rcases Y.fLT_or_fLT_of_ne e with hbb | hbb
    · exact h'.bimono hbb hcc hbc' hb'c
    · exact h.bimono haa hbb hab hab'

/-- Precomposition with an isomorphism of 1-trusses preserves bordisms. -/
theorem precomp {R : S → U → Prop} (h : IsBordism Y Z R) (e : X.Iso Y) :
    IsBordism X Z (fun a c => R (e.toOrderIso a) c) where
  nonempty := by
    obtain ⟨b, c, hbc⟩ := h.nonempty
    exact ⟨e.toOrderIso.symm b, c, by simpa using hbc⟩
  mono := fun _ _ _ _ ha hc hac => h.mono (e.toOrderIso.monotone ha) hc hac
  sing_exists := fun a ha => h.sing_exists _ (by rw [e.dim_eq]; exact ha)
  sing_unique := fun a _ _ hc hc' h1 h2 ha =>
    h.sing_unique _ _ _ hc hc' h1 h2 (by rw [e.dim_eq]; exact ha)
  reg_exists := fun c hc => by
    obtain ⟨b, hb, hbc⟩ := h.reg_exists c hc
    exact ⟨e.toOrderIso.symm b, by rw [← e.dim_eq]; simpa using hb, by simpa using hbc⟩
  reg_unique := fun a a' c ha ha' h1 h2 hc =>
    e.toOrderIso.injective (h.reg_unique _ _ c (by rw [e.dim_eq]; exact ha)
      (by rw [e.dim_eq]; exact ha') h1 h2 hc)
  bimono := fun _ _ _ _ haa hcc h1 h2 =>
    h.bimono (e.frameIso.lt_iff_lt.2 haa) hcc h1 h2

end IsBordism

/-! ### Identity and composition of bordisms -/

namespace Bordism

/-- The identity bordism: the face order. -/
def id (X : OneTrussStr T) : Bordism X X where
  rel := (· ≤ ·)
  isBordism := IsBordism.id X
  sing := fun a => a
  rel_sing _ := le_rfl
  reg := fun b => b
  rel_reg _ := le_rfl

/-- The composite of bordisms, the relational composite. -/
def comp (B : Bordism X Y) (C : Bordism Y Z) : Bordism X Z where
  rel a c := ∃ b, B.rel a b ∧ C.rel b c
  isBordism := B.isBordism.comp C.isBordism
  sing a := C.sing (B.sing a)
  rel_sing a := ⟨_, B.rel_sing a, C.rel_sing _⟩
  reg c := B.reg (C.reg c)
  rel_reg c := ⟨_, B.rel_reg _, C.rel_reg c⟩

@[simp] lemma id_rel (a a' : T) : (Bordism.id X).rel a a' ↔ a ≤ a' := Iff.rfl

@[simp] lemma comp_rel (B : Bordism X Y) (C : Bordism Y Z) (a : T) (c : U) :
    (B.comp C).rel a c ↔ ∃ b, B.rel a b ∧ C.rel b c := Iff.rfl

@[simp] lemma comp_sing (B : Bordism X Y) (C : Bordism Y Z) (a : {a // X.dim a = 0}) :
    (B.comp C).sing a = C.sing (B.sing a) := rfl

@[simp] lemma id_comp (B : Bordism X Y) : (Bordism.id X).comp B = B :=
  Bordism.ext <| funext fun a => funext fun _ => propext
    ⟨fun ⟨_, h1, h2⟩ => B.isBordism.mono h1 le_rfl h2, fun h => ⟨a, le_rfl, h⟩⟩

@[simp] lemma comp_id (B : Bordism X Y) : B.comp (Bordism.id Y) = B :=
  Bordism.ext <| funext fun _ => funext fun b => propext
    ⟨fun ⟨_, h1, h2⟩ => B.isBordism.mono le_rfl h2 h1, fun h => ⟨b, h, le_rfl⟩⟩

lemma assoc {T' : Type*} [PartialOrder T'] {W : OneTrussStr T'} (B : Bordism X Y)
    (C : Bordism Y Z) (D : Bordism Z W) : (B.comp C).comp D = B.comp (C.comp D) :=
  Bordism.ext <| funext fun _ => funext fun _ => propext
    ⟨fun ⟨c, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, c, h2, h3⟩,
      fun ⟨b, h1, c, h2, h3⟩ => ⟨c, ⟨b, h1, h2⟩, h3⟩⟩

lemma _root_.FCT.Truss.Coord.idBordism_eq (n : ℕ) [NeZero n] (d : Fin 2) :
    Coord.idBordism n d = Bordism.id (Coord.str n d) := rfl

/-! ### Duality -/

/-- The dual bordism `R† : Y† ⇸ X†`: the converse relation. -/
def dual (B : Bordism X Y) : Bordism Y.dual X.dual where
  rel b a := B.rel (OrderDual.ofDual a) (OrderDual.ofDual b)
  isBordism := B.isBordism.dual
  sing b := ⟨OrderDual.toDual (B.reg ⟨OrderDual.ofDual b.1, (Y.dual_dim_eq_zero).1 b.2⟩).1,
    (X.dual_dim_eq_zero).2 (B.reg _).2⟩
  rel_sing b := B.rel_reg ⟨OrderDual.ofDual b.1, (Y.dual_dim_eq_zero).1 b.2⟩
  reg a := ⟨OrderDual.toDual (B.sing ⟨OrderDual.ofDual a.1, (X.dual_dim_eq_one).1 a.2⟩).1,
    (Y.dual_dim_eq_one).2 (B.sing _).2⟩
  rel_reg a := B.rel_sing ⟨OrderDual.ofDual a.1, (X.dual_dim_eq_one).1 a.2⟩

@[simp] lemma dual_rel (B : Bordism X Y) (b : Sᵒᵈ) (a : Tᵒᵈ) :
    B.dual.rel b a ↔ B.rel (OrderDual.ofDual a) (OrderDual.ofDual b) := Iff.rfl

/-- Duality reverses composition. -/
lemma dual_comp (B : Bordism X Y) (C : Bordism Y Z) : (B.comp C).dual = C.dual.comp B.dual :=
  Bordism.ext <| funext fun _ => funext fun _ => propext
    ⟨fun ⟨b, h1, h2⟩ => ⟨OrderDual.toDual b, h2, h1⟩, fun ⟨b, h1, h2⟩ => ⟨b, h2, h1⟩⟩

/-- Duality preserves identities. -/
lemma dual_id (X : OneTrussStr T) : (Bordism.id X).dual = Bordism.id X.dual := rfl

/-- The double dual of a bordism is the bordism, read through `Tᵒᵈᵒᵈ = T`. -/
@[simp] lemma dual_dual_rel (B : Bordism X Y) (a : Tᵒᵈᵒᵈ) (b : Sᵒᵈᵒᵈ) :
    B.dual.dual.rel a b ↔ B.rel (OrderDual.ofDual (OrderDual.ofDual a))
      (OrderDual.ofDual (OrderDual.ofDual b)) := Iff.rfl

/-! ### Isomorphisms of 1-trusses as bordisms -/

/-- The bordism of an isomorphism `e`: `a` is related to `b` iff `e a ⊴ b`. -/
def ofIso (e : X.Iso Y) : Bordism X Y where
  rel a b := e.toOrderIso a ≤ b
  isBordism := (IsBordism.id Y).precomp e
  sing a := ⟨e.toOrderIso a.1, by rw [e.dim_eq]; exact a.2⟩
  rel_sing _ := le_rfl
  reg b := ⟨e.toOrderIso.symm b.1, by rw [← e.dim_eq]; simpa using b.2⟩
  rel_reg _ := by simp

lemma ofIso_comp_ofIso_symm (e : X.Iso Y) : (ofIso e).comp (ofIso e.symm) = Bordism.id X :=
  Bordism.ext <| funext fun a => funext fun a' => propext
    ⟨fun ⟨b, h1, h2⟩ => by
      have : a ≤ e.toOrderIso.symm b := by simpa using e.toOrderIso.symm.monotone h1
      exact this.trans h2,
    fun h => ⟨e.toOrderIso a, le_rfl, by
      show e.toOrderIso.symm (e.toOrderIso a) ≤ a'
      simpa using h⟩⟩

end Bordism

/-! ### The bordism category -/

/-- A **1-truss**, bundled: a type with a face order and the 1-truss structure. -/
structure TBord : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [po : PartialOrder carrier]
  /-- The 1-truss structure. -/
  str : OneTrussStr carrier

attribute [instance] TBord.po

namespace TBord

/-- Bundle a 1-truss. -/
abbrev of (X : OneTrussStr T) : TBord.{u} := ⟨T, X⟩

/-- **The category of 1-trusses and bordisms** (DD Notn. 2.1.61 / Wei `TrussBord`). -/
instance : Category.{u} TBord.{u} where
  Hom X Y := Bordism X.str Y.str
  id X := Bordism.id X.str
  comp B C := B.comp C
  id_comp := Bordism.id_comp
  comp_id := Bordism.comp_id
  assoc := Bordism.assoc

@[simp] lemma id_def (X : TBord.{u}) : (𝟙 X : Bordism X.str X.str) = Bordism.id X.str := rfl

@[simp] lemma comp_def {X Y Z : TBord.{u}} (B : X ⟶ Y) (C : Y ⟶ Z) :
    (B ≫ C : Bordism X.str Z.str) = Bordism.comp B C := rfl

/-- **Duality** `X ↦ X†`, `R ↦ R†` as a contravariant functor. -/
def dualFunctor : TBord.{u} ⥤ TBord.{u}ᵒᵖ where
  obj X := Opposite.op (of X.str.dual)
  map B := Quiver.Hom.op (Bordism.dual B)
  map_id X := congrArg Quiver.Hom.op (Bordism.dual_id X.str)
  map_comp B C := congrArg Quiver.Hom.op (Bordism.dual_comp B C)

/-- An isomorphism of 1-trusses is an isomorphism in `TBord`. -/
def isoOfIso {X Y : TBord.{u}} (e : X.str.Iso Y.str) : X ≅ Y where
  hom := Bordism.ofIso e
  inv := Bordism.ofIso e.symm
  hom_inv_id := Bordism.ofIso_comp_ofIso_symm e
  inv_hom_id := by
    have := Bordism.ofIso_comp_ofIso_symm e.symm
    rwa [show e.symm.symm = e from Subsingleton.elim _ _] at this

/-- **The coordinate skeleton.**  Every 1-truss is isomorphic in `TBord` to the coordinate
1-truss `𝕋(#X, d₀)` (via `OneTrussStr.classify`). -/
noncomputable def isoCoord (X : TBord.{0}) : X ≅ of (Coord.str X.str.card X.str.initDim) :=
  isoOfIso X.str.classify

/-- **`X†† ≅ X`** (DD Constr. 2.1.26): the double dual of a 1-truss is isomorphic to it, through
`Tᵒᵈᵒᵈ ≃o T`. -/
def _root_.FCT.Truss.OneTrussStr.dualDualIso {T : Type u} [PartialOrder T] (X : OneTrussStr T) :
    X.dual.dual.Iso X where
  toOrderIso := (OrderIso.dualDual T).symm
  frame_iff _ _ := Iff.rfl
  dim_eq a := by
    have h : ∀ d : Fin 2, 1 - (1 - d) = d := by decide
    exact (h _).symm

/-- **Double duality is naturally isomorphic to the identity**: `(·)†† ≅ 𝟭` on `TBord`, with
components `isoOfIso X.dualDualIso`. -/
def dualDualIso : dualFunctor.{u} ⋙ dualFunctor.op ⋙ unopUnop TBord.{u} ≅ 𝟭 TBord.{u} :=
  NatIso.ofComponents (fun X => isoOfIso (X := of X.str.dual.dual) (Y := X) X.str.dualDualIso)
    fun {X Y} B => by
      change (Bordism.dual (Bordism.dual B)).comp (Bordism.ofIso Y.str.dualDualIso) =
        (Bordism.ofIso X.str.dualDualIso).comp B
      refine Bordism.ext <| funext fun a => funext fun c => propext ⟨?_, ?_⟩
      · rintro ⟨b, hab, hbc⟩
        exact ⟨_, le_rfl, B.isBordism.mono le_rfl hbc hab⟩
      · rintro ⟨b, hab, hbc⟩
        exact ⟨OrderDual.toDual (OrderDual.toDual c), B.isBordism.mono hab le_rfl hbc, le_rfl⟩

end TBord

end FCT.Truss
