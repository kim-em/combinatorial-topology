module

public import FCT.Truss.Relabel
public import FCT.Truss.LabelledBundleFunctor
public import FCT.Truss.SingMap
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Zigzags as open labelled 1-trusses (PLAN B1, ZZ1–ZZ2)

The zigzag category `Z(C)` of Heidemann–Reutter–Vicary (arXiv:2205.08952, Def. zigzag `:485`,
Def. zigzag-map `:509`; `docs/ReferenceResults.md` rows `ZZ1`, `ZZ2`) is the category of open
`C`-labelled 1-trusses and labelled bordisms.  Here that is the native *definition*, and the
HRV description of the morphisms is a theorem.

## Definitions and composition

* `OneTrussStr.IsOpen`: every singular element has a frame predecessor and a frame successor,
  i.e. both frame endpoints are regular.  An open 1-truss is isomorphic to exactly one
  coordinate truss `Open k = 𝕋(2k+1, 1)` (`OneTrussStr.IsOpen.iso`).
* `Zig C`: a zigzag `r₀ → s₀ ← r₁ → ⋯ ← r_k` in `C` is a length `k` and a functor
  `Open k ⥤ C` on the face order of `Open k`.  This *is* the zigzag: the face order of `Open k`
  is exactly `r_j ◁ s_j ▷ r_(j+1)`.
* Morphisms are the labelled bordisms of `LTBord C` between the coordinate trusses, and
  **composition is composition of labelled bordisms** (relational composite of the bordisms, the
  collage label glued through any middle witness, DD Lemma 2.2.43, row `LB3`).  Nothing is
  transported.  `Zig.incl : Zig C ⥤ LTBord C` is fully faithful by definition.
* `Zig.equivalence : Zig C ≌ OpenLTBord C`: the full subcategory of `LTBord C` on open
  1-trusses (in `Type`) is equivalent to `Zig C` (classification, row `IV2`).  This is the
  native form of Wei's `zigzagEquivalence : Zigzag C ≌ OpenLabeled C`.
* Change of labels: `Zig.map G`, `Zig.mapNatTrans`, `Zig.mapIso`, strictly functorial in `G`
  (`Zig.map_id`, `Zig.map_comp` are `rfl`), and `Zig.mapEquiv`, an equivalence `C ≌ D` gives
  `Zig C ≌ Zig D` with explicit unit and counit.

## The HRV data of a morphism

A morphism `f : X ⟶ Y` has a singular map `Zig.Hom.fs f : Fin X.len →o Fin Y.len` and a regular
map `Zig.Hom.fr f : Fin (Y.len + 1) → Fin (X.len + 1)` (the stored maps of the bordism), its
singular slices `sslice f j : X(s_j) ⟶ Y(s_(fs j))` and regular slices
`rslice f i : X(r_(fr i)) ⟶ Y(r_i)` (cross labels).  HRV's composition law is a theorem:
`fs_comp`, `fr_comp`, `sslice_comp` (`(g ∘ f)(s_j) = g(s_(f j)) ∘ f(s_j)`) and `rslice_comp`
(`(g ∘ f)(r_i) = g(r_i) ∘ f(r_(g i))`).  The HRV square axioms are instances of one principle,
that the label of the collage is a functor on a poset (`sq_left`, `sq_right`, `sq_inner`,
`sq_empty`).

The converse (every HRV zigzag map is a labelled bordism, i.e. fullness of the HRV data) and
`fr = regDual fs` are in `FCT.Truss.ZigzagHRV` (`Zig.homEquiv`, `Zig.Hom.fr_eq_regDual`).

## Universes

The coordinate trusses live in `Type`; labels `C : Type u₁` with `[Category.{v₁} C]` are
arbitrary, and `Zig C : Type (max u₁ v₁)` with hom types in `Type (max u₁ v₁)`.  So for
`C : Type w` with `[Category.{w} C]` the category `Zig C` is again in `Type w` with homs in
`Type w`, which is what iteration (`FCT.Truss.ZIter`) needs.

Wei's `Truss/Zigzag/Equivalence.lean` was read for the statement only (Provenance).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### Open 1-trusses -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]

/-- A 1-truss is **open** if every singular element has a frame predecessor and a frame
successor: both frame endpoints are regular. -/
def IsOpen (X : OneTrussStr T) : Prop :=
  ∀ a, X.dim a = 0 → (∃ b, X.FLT b a) ∧ ∃ b, X.FLT a b

lemma Iso.fLT_iff {X : OneTrussStr T} {Y : OneTrussStr S} (e : X.Iso Y) (a b : T) :
    Y.FLT (e.toOrderIso a) (e.toOrderIso b) ↔ X.FLT a b := by
  have h₁ : Y.FLT (e.toOrderIso a) (e.toOrderIso b) ↔ ¬ Y.FLE (e.toOrderIso b) (e.toOrderIso a) :=
    lt_iff_not_ge (α := Y.Fr)
  have h₂ : X.FLT a b ↔ ¬ X.FLE b a := lt_iff_not_ge (α := X.Fr)
  rw [h₁, h₂, e.frame_iff]

/-- Openness is invariant under isomorphism. -/
theorem IsOpen.of_iso {X : OneTrussStr T} {Y : OneTrussStr S} (e : X.Iso Y) (h : Y.IsOpen) :
    X.IsOpen := by
  intro a ha
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := h (e.toOrderIso a) (by rw [e.dim_eq]; exact ha)
  refine ⟨⟨e.toOrderIso.symm b, ?_⟩, ⟨e.toOrderIso.symm c, ?_⟩⟩
  · rw [← e.fLT_iff, OrderIso.apply_symm_apply]; exact hb
  · rw [← e.fLT_iff, OrderIso.apply_symm_apply]; exact hc

end OneTrussStr

namespace Coord

open OneTrussStr

/-- `Open k` is open. -/
theorem isOpen_open (k : ℕ) : (str (2 * k + 1) 1).IsOpen := by
  intro a ha
  rw [str_dim, dim_eq_zero_iff] at ha
  have h := a.idx.isLt
  simp only [Fin.val_one] at ha
  refine ⟨⟨⟨⟨a.idx.val - 1, by omega⟩⟩, ?_⟩, ⟨⟨⟨a.idx.val + 1, by omega⟩⟩, ?_⟩⟩
  · rw [str_fLT]; show a.idx.val - 1 < a.idx.val; omega
  · rw [str_fLT]; show a.idx.val < a.idx.val + 1; omega

/-- An open coordinate 1-truss has odd length and starts with a regular element. -/
theorem eq_of_isOpen {n : ℕ} [NeZero n] {d : Fin 2} (h : (str n d).IsOpen) :
    d = 1 ∧ n = 2 * (n / 2) + 1 := by
  have hn := NeZero.pos n
  have hd : d = 1 := by
    by_contra hd
    have hd0 : d.val = 0 := by have := d.isLt; omega
    obtain ⟨⟨b, hb⟩, -⟩ := h ⟨⟨0, hn⟩⟩ (by rw [str_dim, dim_eq_zero_iff]; simp [hd0])
    rw [str_fLT] at hb
    exact absurd hb (by simp)
  subst hd
  refine ⟨rfl, ?_⟩
  by_contra hodd
  obtain ⟨-, ⟨b, hb⟩⟩ := h ⟨⟨n - 1, by omega⟩⟩ (by
    rw [str_dim, dim_eq_zero_iff]; simp only [Fin.val_one]; omega)
  rw [str_fLT] at hb
  have := b.idx.isLt
  change n - 1 < b.idx.val at hb
  omega

/-- Coordinate 1-trusses with equal parameters are isomorphic. -/
def castIso {n n' : ℕ} [NeZero n] [NeZero n'] {d d' : Fin 2} (h : n = n') (h' : d = d') :
    (str n d).Iso (str n' d') := by
  subst h h'
  exact ⟨OrderIso.refl _, fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- The index of a singular element of `Open k`. -/
def Open.singIdx {k : ℕ} (b : Open k) (hb : b.dim = 0) : Fin k :=
  ⟨b.idx.val / 2, by
    have := b.idx.isLt
    rw [dim_eq_zero_iff] at hb; simp only [Fin.val_one] at hb; omega⟩

lemma Open.sing_singIdx {k : ℕ} (b : Open k) (hb : b.dim = 0) :
    Open.sing (Open.singIdx b hb) = b := by
  rw [dim_eq_zero_iff] at hb; simp only [Fin.val_one] at hb
  ext; simp only [Open.sing, Open.singIdx]; omega

@[simp] lemma Open.singIdx_sing {k : ℕ} (j : Fin k) (h : (Open.sing j).dim = 0) :
    Open.singIdx (Open.sing j) h = j := by
  ext; simp only [Open.sing, Open.singIdx]; omega

/-- The index of a regular element of `Open k`. -/
def Open.regIdx {k : ℕ} (b : Open k) (_hb : b.dim = 1) : Fin (k + 1) :=
  ⟨b.idx.val / 2, by have := b.idx.isLt; omega⟩

lemma Open.reg_regIdx {k : ℕ} (b : Open k) (hb : b.dim = 1) : Open.reg (Open.regIdx b hb) = b := by
  rw [dim_eq_one_iff] at hb; unfold IsReg at hb; simp only [Fin.val_one] at hb
  ext; simp only [Open.reg, Open.regIdx]; omega

@[simp] lemma Open.regIdx_reg {k : ℕ} (i : Fin (k + 1)) (h : (Open.reg i).dim = 1) :
    Open.regIdx (Open.reg i) h = i := by
  ext; simp only [Open.reg, Open.regIdx]; omega

end Coord

namespace OneTrussStr

variable {T : Type u} [PartialOrder T]

/-- **An open 1-truss is a coordinate open truss**: `X ≅ Open k` with `2k + 1 = card X`. -/
noncomputable def IsOpen.iso {X : OneTrussStr T} (h : X.IsOpen) :
    X.Iso (Coord.str (2 * (X.card / 2) + 1) 1) :=
  have h' := Coord.eq_of_isOpen (h.of_iso X.classify.symm)
  X.classify.trans (Coord.castIso h'.2 h'.1)

theorem isOpen_iff_nonempty_iso (X : OneTrussStr T) :
    X.IsOpen ↔ ∃ k, Nonempty (X.Iso (Coord.str (2 * k + 1) 1)) :=
  ⟨fun h => ⟨_, ⟨h.iso⟩⟩, fun ⟨_, ⟨e⟩⟩ => (Coord.isOpen_open _).of_iso e⟩

end OneTrussStr

/-! ### The zigzag category -/

/-- A **zigzag** `r₀ → s₀ ← r₁ → ⋯ ← r_k` in `C` (HRV Def. zigzag): a length and a labelling of
the face order of the open coordinate truss `Open k`. -/
structure Zig (C : Type u₁) [Category.{v₁} C] where
  /-- The number `k` of singular heights. -/
  len : ℕ
  /-- The labelling: `r_j ◁ s_j ▷ r_(j+1)` are the legs. -/
  label : Coord.Open len ⥤ C

namespace Zig

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

open Coord

/-- The open labelled 1-truss of a zigzag. -/
def toLT (X : Zig C) : LTBord.{0} C := ⟨TBord.of (str (2 * X.len + 1) 1), X.label⟩

/-- The regular object `X(r_i)`. -/
abbrev reg (X : Zig C) (i : Fin (X.len + 1)) : C := X.label.obj (Open.reg i)

/-- The singular object `X(s_j)`. -/
abbrev sing (X : Zig C) (j : Fin X.len) : C := X.label.obj (Open.sing j)

/-- The left leg `X(r_j) ⟶ X(s_j)`. -/
def fwd (X : Zig C) (j : Fin X.len) : X.reg j.castSucc ⟶ X.sing j :=
  X.label.map (homOfLE (Open.reg_lt_sing j).1.le)

/-- The right leg `X(r_(j+1)) ⟶ X(s_j)`. -/
def bwd (X : Zig C) (j : Fin X.len) : X.reg j.succ ⟶ X.sing j :=
  X.label.map (homOfLE (Open.reg_lt_sing j).2.le)

/-- **The zigzag category `Z(C)`**: morphisms are labelled bordisms, composed as labelled
bordisms. -/
noncomputable instance category : Category.{max u₁ v₁} (Zig C) where
  Hom X Y := X.toLT ⟶ Y.toLT
  id X := 𝟙 X.toLT
  comp f g := CategoryStruct.comp (obj := LTBord.{0} C) f g
  id_comp := Category.id_comp (obj := LTBord.{0} C)
  comp_id := Category.comp_id (obj := LTBord.{0} C)
  assoc := Category.assoc (obj := LTBord.{0} C)

/-- The inclusion into labelled 1-trusses. -/
noncomputable def incl : Zig C ⥤ LTBord.{0} C where
  obj := toLT
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `incl` is fully faithful, by definition. -/
noncomputable def fullyFaithfulIncl : (incl (C := C)).FullyFaithful where
  preimage f := f

instance : (incl (C := C)).Full := fullyFaithfulIncl.full
instance : (incl (C := C)).Faithful := fullyFaithfulIncl.faithful

theorem isOpen_toLT (X : Zig C) : X.toLT.truss.str.IsOpen := isOpen_open X.len

end Zig

/-- The objects of `LTBord C` whose 1-truss is open. -/
def LTBord.isOpen (C : Type u₁) [Category.{v₁} C] : ObjectProperty (LTBord.{u} C) :=
  fun P => P.truss.str.IsOpen

/-- **Open labelled 1-trusses** (in `Type`) and labelled bordisms: Wei's `OpenLabeled C`. -/
abbrev OpenLTBord (C : Type u₁) [Category.{v₁} C] := (LTBord.isOpen.{0} C).FullSubcategory

namespace Zig

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The coordinate zigzag of an open labelled 1-truss. -/
noncomputable def ofOpen (P : LTBord.{0} C) (h : P.truss.str.IsOpen) : Zig C :=
  ⟨P.truss.str.card / 2, h.iso.symm.toOrderIso.monotone.functor ⋙ P.label⟩

/-- An open labelled 1-truss is isomorphic to its coordinate zigzag. -/
noncomputable def isoOfOpen (P : LTBord.{0} C) (h : P.truss.str.IsOpen) :
    P ≅ (ofOpen P h).toLT :=
  LTBord.isoOfIso (Q := (ofOpen P h).toLT) h.iso (LBordism.symm_label h.iso.symm rfl)

/-- The corestriction of `incl` to open labelled 1-trusses. -/
noncomputable def toOpen : Zig C ⥤ OpenLTBord C :=
  (LTBord.isOpen.{0} C).lift incl isOpen_toLT

instance : (toOpen (C := C)).Full :=
  Functor.Full.of_comp_faithful_iso (F := toOpen) (G := ObjectProperty.ι _)
    ((LTBord.isOpen.{0} C).liftCompιIso incl isOpen_toLT)
instance : (toOpen (C := C)).Faithful :=
  Functor.Faithful.of_comp_iso (F := toOpen) (G := ObjectProperty.ι _)
    ((LTBord.isOpen.{0} C).liftCompιIso incl isOpen_toLT)
instance : (toOpen (C := C)).EssSurj :=
  ⟨fun P => ⟨ofOpen P.obj P.property,
    ⟨((LTBord.isOpen.{0} C).isoMk (isoOfOpen P.obj P.property)).symm⟩⟩⟩
instance : (toOpen (C := C)).IsEquivalence where

/-- **Zigzags are open labelled 1-trusses** (native form of Wei's `zigzagEquivalence`, row
`ZZ2`): `Z(C) ≌ OpenLTBord C`. -/
noncomputable def equivalence : Zig C ≌ OpenLTBord C := (toOpen (C := C)).asEquivalence

/-! ### Change of labels -/

/-- **Change of labels** along `G : C ⥤ D`. -/
noncomputable def map (G : C ⥤ D) : Zig C ⥤ Zig D where
  obj X := ⟨X.len, X.label ⋙ G⟩
  map f := (LTBord.map G).map f
  map_id X := (LTBord.map G).map_id X.toLT
  map_comp f g := (LTBord.map G).map_comp (X := Zig.toLT _) (Y := Zig.toLT _) (Z := Zig.toLT _) f g

/-- `map G` is `LTBord.map G` on the underlying labelled 1-trusses. -/
theorem map_comp_incl (G : C ⥤ D) : map G ⋙ incl = incl ⋙ LTBord.map G := rfl

theorem map_id : map (𝟭 C) = 𝟭 (Zig C) := rfl

theorem map_comp (G : C ⥤ D) (H : D ⥤ E) : map (G ⋙ H) = map G ⋙ map H := rfl

/-- **Change of labels along a natural transformation**: the cylinders of `X.label ◁ α`. -/
noncomputable def mapNatTrans {G G' : C ⥤ D} (α : G ⟶ G') : map G ⟶ map G' where
  app X := (LTBord.mapNatTrans α).app X.toLT
  naturality _ _ f := (LTBord.mapNatTrans α).naturality (X := Zig.toLT _) (Y := Zig.toLT _) f

theorem mapNatTrans_id (G : C ⥤ D) : mapNatTrans (𝟙 G) = 𝟙 (map G) := by
  ext X
  exact NatTrans.congr_app (LTBord.mapNatTrans_id G) X.toLT

theorem mapNatTrans_comp {G G' G'' : C ⥤ D} (α : G ⟶ G') (β : G' ⟶ G'') :
    mapNatTrans (α ≫ β) = (mapNatTrans α ≫ mapNatTrans β : map G ⟶ map G'') := by
  ext X
  exact NatTrans.congr_app (LTBord.mapNatTrans_comp α β) X.toLT

/-- A natural isomorphism of label functors gives a natural isomorphism of relabellings. -/
noncomputable def mapIso {G G' : C ⥤ D} (α : G ≅ G') : map G ≅ map G' where
  hom := mapNatTrans α.hom
  inv := mapNatTrans α.inv
  hom_inv_id := by rw [← mapNatTrans_comp, α.hom_inv_id, mapNatTrans_id]
  inv_hom_id := by rw [← mapNatTrans_comp, α.inv_hom_id, mapNatTrans_id]

/-- **Change of labels preserves equivalences**, with unit `mapIso e.unitIso` and counit
`mapIso e.counitIso` (`map` is strictly functorial, so no further coherence is inserted). -/
noncomputable def mapEquiv (e : C ≌ D) : Zig C ≌ Zig D :=
  CategoryTheory.Equivalence.mk (map e.functor) (map e.inverse) (mapIso e.unitIso)
    (mapIso e.counitIso)

theorem mapEquiv_functor (e : C ≌ D) : (mapEquiv e).functor = map e.functor := rfl

theorem mapEquiv_inverse (e : C ≌ D) : (mapEquiv e).inverse = map e.inverse := rfl

/-! ### The HRV data of a morphism -/

namespace Hom

open Coord

variable {X Y Z : Zig C}

lemma _root_.FCT.Truss.LBordism.crossLabel_src_congr {T : Type u} [PartialOrder T] {S : Type v}
    [PartialOrder S] {X' : OneTrussStr T} {Y' : OneTrussStr S} {B : Bordism X' Y'} {L : T ⥤ C}
    {L' : S ⥤ C} (F : LBordism B L L') {a a' : T} {b : S} (e : a = a') (h : B.rel a b)
    (h' : B.rel a' b) : eqToHom (congrArg L.obj e) ≫ F.crossLabel h' = F.crossLabel h := by
  subst e
  simp

lemma _root_.FCT.Truss.LBordism.crossLabel_tgt_congr {T : Type u} [PartialOrder T] {S : Type v}
    [PartialOrder S] {X' : OneTrussStr T} {Y' : OneTrussStr S} {B : Bordism X' Y'} {L : T ⥤ C}
    {L' : S ⥤ C} (F : LBordism B L L') {a : T} {b b' : S} (e : b = b') (h : B.rel a b)
    (h' : B.rel a b') : F.crossLabel h ≫ eqToHom (congrArg L'.obj e) = F.crossLabel h' := by
  subst e
  simp

/-- The underlying bordism of a morphism of zigzags. -/
abbrev bord (f : X ⟶ Y) : Bordism (str (2 * X.len + 1) 1) (str (2 * Y.len + 1) 1) := f.1

/-- The underlying labelled bordism of a morphism of zigzags. -/
abbrev lab (f : X ⟶ Y) : LBordism (bord f) X.label Y.label := f.2

/-- `s_j` as a singular element. -/
abbrev sg {k : ℕ} (j : Fin k) : {a : Open k // (str (2 * k + 1) 1).dim a = 0} :=
  ⟨Open.sing j, Open.sing_dim j⟩

/-- `r_i` as a regular element. -/
abbrev rg {k : ℕ} (i : Fin (k + 1)) : {a : Open k // (str (2 * k + 1) 1).dim a = 1} :=
  ⟨Open.reg i, Open.reg_dim i⟩

lemma _root_.FCT.Truss.LBordism.crossLabel_congr_both {T : Type u} [PartialOrder T] {S : Type v}
    [PartialOrder S] {X' : OneTrussStr T} {Y' : OneTrussStr S} {B : Bordism X' Y'} {L : T ⥤ C}
    {L' : S ⥤ C} (F : LBordism B L L') {a a' : T} {b b' : S} (ea : a = a') (eb : b = b')
    (h : B.rel a b) (h' : B.rel a' b') :
    F.crossLabel h = eqToHom (congrArg L.obj ea) ≫ F.crossLabel h' ≫
      eqToHom (congrArg L'.obj eb.symm) := by
  subst ea eb
  simp

/-- The **singular map** `fˢ` of a morphism of zigzags: the singular map of its bordism. -/
def fs (f : X ⟶ Y) : Fin X.len →o Fin Y.len where
  toFun j := Open.singIdx ((bord f).sing (sg j)).1 ((bord f).sing (sg j)).2
  monotone' j j' hjj := by
    have h := Bordism.sing_mono (bord f) (sg j) (sg j')
      (by rw [str_fLE]; show 2 * j.val + 1 ≤ 2 * j'.val + 1; have : j.val ≤ j'.val := hjj; omega)
    rw [str_fLE] at h
    show _ / 2 ≤ _ / 2
    exact Nat.div_le_div_right h

/-- The **regular map** `fʳ` of a morphism of zigzags: the regular map of its bordism. -/
def fr (f : X ⟶ Y) (i : Fin (Y.len + 1)) : Fin (X.len + 1) :=
  Open.regIdx ((bord f).reg (rg i)).1 ((bord f).reg (rg i)).2

lemma sing_fs (f : X ⟶ Y) (j : Fin X.len) : Open.sing (fs f j) = ((bord f).sing (sg j)).1 :=
  Open.sing_singIdx _ ((bord f).sing (sg j)).2

lemma reg_fr (f : X ⟶ Y) (i : Fin (Y.len + 1)) : Open.reg (fr f i) = ((bord f).reg (rg i)).1 :=
  Open.reg_regIdx _ ((bord f).reg (rg i)).2

lemma rel_fs (f : X ⟶ Y) (j : Fin X.len) : (bord f).rel (Open.sing j) (Open.sing (fs f j)) := by
  rw [sing_fs]; exact (bord f).rel_sing (sg j)

lemma rel_fr (f : X ⟶ Y) (i : Fin (Y.len + 1)) : (bord f).rel (Open.reg (fr f i)) (Open.reg i) := by
  rw [reg_fr]; exact (bord f).rel_reg (rg i)

/-- The **singular slice** `f(s_j) : X(s_j) ⟶ Y(s_(fˢ j))`: a cross label. -/
def sslice (f : X ⟶ Y) (j : Fin X.len) : X.sing j ⟶ Y.sing (fs f j) :=
  (lab f).crossLabel (rel_fs f j)

/-- The **regular slice** `f(r_i) : X(r_(fʳ i)) ⟶ Y(r_i)`: a cross label. -/
def rslice (f : X ⟶ Y) (i : Fin (Y.len + 1)) : X.reg (fr f i) ⟶ Y.reg i :=
  (lab f).crossLabel (rel_fr f i)

theorem fs_id (X : Zig C) : fs (𝟙 X) = OrderHom.id := by
  ext j
  exact congrArg Fin.val (Open.singIdx_sing j (Open.sing_dim j))

theorem fr_id (X : Zig C) (i : Fin (X.len + 1)) : fr (𝟙 X) i = i :=
  Open.regIdx_reg i (Open.reg_dim i)

/-- **HRV composition, singular maps**: `(g ∘ f)ˢ = gˢ ∘ fˢ`. -/
theorem fs_comp (f : X ⟶ Y) (g : Y ⟶ Z) : fs (f ≫ g) = (fs g).comp (fs f) := by
  ext j
  have e : sg (fs f j) = (bord f).sing (sg j) := Subtype.ext (sing_fs f j)
  change (Open.singIdx ((bord g).sing ((bord f).sing (sg j))).1
      ((bord g).sing ((bord f).sing (sg j))).2).val =
    (Open.singIdx ((bord g).sing (sg (fs f j))).1 ((bord g).sing (sg (fs f j))).2).val
  rw [e]

theorem fs_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin X.len) :
    fs (f ≫ g) j = fs g (fs f j) :=
  DFunLike.congr_fun (fs_comp f g) j

/-- **HRV composition, regular maps**: `(g ∘ f)ʳ = fʳ ∘ gʳ`. -/
theorem fr_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin (Z.len + 1)) :
    fr (f ≫ g) i = fr f (fr g i) := by
  have e : rg (fr g i) = (bord g).reg (rg i) := Subtype.ext (reg_fr g i)
  change Open.regIdx ((bord f).reg ((bord g).reg (rg i))).1
      ((bord f).reg ((bord g).reg (rg i))).2 =
    Open.regIdx ((bord f).reg (rg (fr g i))).1 ((bord f).reg (rg (fr g i))).2
  rw [e]

/-- **HRV composition, singular slices**: `(g ∘ f)(s_j) = g(s_(fˢ j)) ∘ f(s_j)`. -/
theorem sslice_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin X.len) :
    sslice (f ≫ g) j = sslice f j ≫ sslice g (fs f j) ≫
      eqToHom (congrArg Z.sing (fs_comp_apply f g j).symm) := by
  have h₂ : (bord g).rel (Open.sing (fs f j)) (Open.sing (fs (f ≫ g) j)) := by
    rw [fs_comp]; exact rel_fs g (fs f j)
  refine (LBordism.comp_crossLabel (lab f) (lab g) (rel_fs (f ≫ g) j) (rel_fs f j) h₂).trans ?_
  rw [sslice, sslice,
    LBordism.crossLabel_tgt_congr (lab g) (congrArg Open.sing (fs_comp_apply f g j).symm)
      (rel_fs g (fs f j)) h₂]

/-- **HRV composition, regular slices**: `(g ∘ f)(r_i) = g(r_i) ∘ f(r_(gʳ i))`. -/
theorem rslice_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin (Z.len + 1)) :
    rslice (f ≫ g) i = eqToHom (congrArg X.reg (fr_comp f g i)) ≫ rslice f (fr g i) ≫
      rslice g i := by
  have h₁ : (bord f).rel (Open.reg (fr (f ≫ g) i)) (Open.reg (fr g i)) := by
    rw [fr_comp]; exact rel_fr f (fr g i)
  refine (LBordism.comp_crossLabel (lab f) (lab g) (rel_fr (f ≫ g) i) h₁ (rel_fr g i)).trans ?_
  rw [rslice, rslice, ← Category.assoc,
    LBordism.crossLabel_src_congr (lab f) (congrArg Open.reg (fr_comp f g i)) h₁
      (rel_fr f (fr g i))]

/-! The HRV square axioms (HRV `:518–559`): each side is a cross label of the same pair. -/

/-- **Left boundary square**: at a fibre-initial column `j`. -/
theorem sq_left (f : X ⟶ Y) (j : Fin X.len) (hj : fr f (fs f j).castSucc = j.castSucc) :
    rslice f (fs f j).castSucc ≫ Y.fwd (fs f j) =
      eqToHom (congrArg X.reg hj) ≫ X.fwd j ≫ sslice f j := by
  rw [rslice, fwd, LBordism.crossLabel_map, fwd, sslice, LBordism.map_crossLabel,
    LBordism.crossLabel_src_congr (lab f) (congrArg Open.reg hj)]

/-- **Right boundary square**: at a fibre-final column `j`. -/
theorem sq_right (f : X ⟶ Y) (j : Fin X.len) (hj : fr f (fs f j).succ = j.succ) :
    rslice f (fs f j).succ ≫ Y.bwd (fs f j) =
      eqToHom (congrArg X.reg hj) ≫ X.bwd j ≫ sslice f j := by
  rw [rslice, bwd, LBordism.crossLabel_map, bwd, sslice, LBordism.map_crossLabel,
    LBordism.crossLabel_src_congr (lab f) (congrArg Open.reg hj)]

/-- **Interior triangle**: consecutive columns `j`, `j'` in one fibre. -/
theorem sq_inner (f : X ⟶ Y) (j j' : Fin X.len) (hjj : j.succ = j'.castSucc)
    (hfs : fs f j = fs f j') :
    X.bwd j ≫ sslice f j = eqToHom (congrArg X.reg hjj) ≫ X.fwd j' ≫ sslice f j' ≫
      eqToHom (congrArg Y.sing hfs.symm) := by
  have h' : (bord f).rel (Open.reg j'.castSucc) (Open.sing (fs f j')) :=
    (bord f).isBordism.mono (Open.reg_lt_sing j').1.le le_rfl (rel_fs f j')
  rw [bwd, sslice, LBordism.map_crossLabel, fwd, sslice,
    ← Category.assoc (X.label.map _) ((lab f).crossLabel _), LBordism.map_crossLabel,
    LBordism.crossLabel_congr_both (lab f) (congrArg Open.reg hjj) (congrArg Open.sing hfs) _ h']

/-- **Empty-fibre square**: over an empty fibre the two regular slices agree through `Y`'s
legs. -/
theorem sq_empty (f : X ⟶ Y) (i : Fin Y.len) (hi : fr f i.castSucc = fr f i.succ) :
    rslice f i.castSucc ≫ Y.fwd i = eqToHom (congrArg X.reg hi) ≫ rslice f i.succ ≫ Y.bwd i := by
  rw [rslice, fwd, LBordism.crossLabel_map, rslice, bwd, LBordism.crossLabel_map,
    LBordism.crossLabel_src_congr (lab f) (congrArg Open.reg hi)]

end Hom

end Zig

/-! ### Checks -/

section Checks

open Coord

/-- `regularStep` as a morphism of zigzags of length `0` in the walking arrow. -/
noncomputable def regularStepZ : (⟨0, constLabel 0⟩ : Zig (Fin 2)) ⟶ ⟨0, constLabel 1⟩ :=
  ⟨idBordism 1 1, regularStep⟩

/-- Its regular slice is the nonidentity arrow `0 ⟶ 1`, over `fʳ 0 = 0`. -/
example : Zig.Hom.fr regularStepZ 0 = 0 ∧
    HEq (Zig.Hom.rslice regularStepZ 0) (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
  ⟨rfl, heq_of_eq (Subsingleton.elim _ _)⟩

end Checks

end FCT.Truss
