module

public import FCT.Truss.ZIter
public import FCT.Truss.ZigzagHRV

/-!
# Faces, slices and explosion of iterated zigzags; B2 at a point (PLAN B2, rows TW3, ZZ2)

PLAN B2 asks for the specialisation of `OLTowers.equivalence` at a point, and for the
commutation of the **dimension order** with explosion, faces, regular and singular restriction,
endpoints, globularity and label naturality.  The dimension order is the one fixed by
`ZIter (n + 1) C = Zig (ZIter n C)` and by `OLTower.cl`: dimension `0` is the outer zigzag, which
classifies the first bundle of a tower (the one over the base); coordinates are listed outermost
first, as in `Diagram.Internal.Explode`.  TN's `towerClassify` (`IteratedClassifier.lean`)
classifies the top bundle first, into the innermost `LabOneTruss`; the two orders assign the
same bundle to the same dimension.

## Zigzags

* `Zig.Hom.fs_map`, `fr_map`, `sslice_map`, `rslice_map`: slices are natural in the labels;
  `rslice_id`, `rslice_congr`.
* `Zig.Hom.fr_zero`, `fr_last`: the regular map `fʳ = regDual fˢ` preserves the endpoints.
* `Zig.face ε : Zig C ⥤ C` (`false` source `r₀`, `true` target `r_k`), on morphisms the regular
  slice at the endpoint.  **Label naturality** `Zig.map_comp_face : Z(G) ⋙ ∂ε = ∂ε ⋙ G`.
* **Globularity** `Zig.endIso`: if a functor `F` inverts every leg of `X` (e.g. `F` an inner face
  and the legs boundary-preserving, as HC rewrites are), then `F (∂₀ X) ≅ F (∂₁ X)`
  (`Zig.legIso` along the zigzag).

## Iterated zigzags

* `ZIter.face n i ε : ZIter (n + 1) C ⥤ ZIter n C`, the endpoint `ε` in dimension `i`
  (`face_zero`, `face_succ`).
* **Faces commute in the dimension order** (cubical identities) `ZIter.face_face`:
  `∂_i^ε ⋙ ∂_j^δ = ∂_(j+1)^δ ⋙ ∂_i^ε` for `i ≤ j`.
* **Label naturality** `ZIter.map_face : map G ⋙ ∂ = ∂ ⋙ map G`.
* **Restrictions commute with faces in the other dimensions** `face_succ_reg`, `face_succ_sing`
  (objects, `rfl`), `face_succ_rslice`, `face_succ_sslice` (morphisms).
* **Explosion** `ZIter.Pt n X` (coordinate vectors, outermost first) with `labelAt`;
  `ptMap`/`labelAt_ptMap` (explosion commutes with change of labels);
  `faceIncl`/`labelAt_faceIncl`/`faceIncl_injective` (explosion commutes with faces: insert the
  endpoint coordinate in position `i`).

## Classifier

* `LTBord.trussIso`, `LTBord.labelIso`: an isomorphism of labelled 1-trusses is a truss
  isomorphism `e` with label isomorphisms `P(a) ≅ Q(e a)`.
* `OLTower.lower`, `OLTower.clInclIso`: the outer level of `cl (n + 1) T`, as labelled 1-trusses,
  is the first bundle labelled by `cl n T.lower`.
* **Explosion, restrictions and endpoints commute with classification** `OLTower.clSliceIso`,
  `clRegIso`, `clSingIso`, `clFaceIso` (with `clFibreIso` the coordinate isomorphism of the
  fibre, `clReg_dim`, `clSing_dim`): each slice of the classified zigzag is the classifier of the
  lower tower at the corresponding (regular, singular, end) point of the fibre.

## At a point

* `pointEquiv : (PUnit ⥤ D) ≌ D`, **`OLTowers.pointEquivalence n C : OLTowers n PUnit C ≌ ZIter n
  C`**, sending a tower to its classifier at the point (`pointEquivalence_functor_obj`, `rfl`);
  checks at `n = 0, 1, 2` by substitution.

Not done: label naturality of the classifier itself (`cl` of a relabelled tower versus
`cl ⋙ ZIter.map G`), the iterated explosion of `cl` (points of `cl T` versus points of the top
total poset), and the nonidentity regular slice through `OLTower.cl`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe w u₁ v₁ u₂ v₂

namespace Zig

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Hom

variable {X Y Z : Zig C}

theorem fs_map (G : C ⥤ D) (f : X ⟶ Y) : fs ((map G).map f) = fs f := rfl

theorem fr_map (G : C ⥤ D) (f : X ⟶ Y) : fr ((map G).map f) = fr f := rfl

theorem sslice_map (G : C ⥤ D) (f : X ⟶ Y) (j : Fin X.len) :
    sslice ((map G).map f) j = G.map (sslice f j) :=
  LBordism.mapLabel_crossLabel _ _ _

theorem rslice_map (G : C ⥤ D) (f : X ⟶ Y) (i : Fin (Y.len + 1)) :
    rslice ((map G).map f) i = G.map (rslice f i) :=
  LBordism.mapLabel_crossLabel _ _ _

theorem rslice_id (X : Zig C) (i : Fin (X.len + 1)) :
    rslice (𝟙 X) i = eqToHom (congrArg X.reg (fr_id X i)) := by
  refine (LBordism.id_crossLabel _ _).trans ?_
  exact (fun {a a' : Open X.len} (e : a = a') (h : a ≤ a') => by subst e; simp :
    ∀ {a a' : Open X.len} (e : a = a') (h : a ≤ a'),
      X.label.map (homOfLE h) = eqToHom (congrArg X.label.obj e))
    (congrArg Open.reg (fr_id X i)) _

theorem fr_zero (f : X ⟶ Y) : fr f 0 = 0 := by
  rw [fr_eq_regDual]
  exact Diagram.Theory.Normalize.Relative.regDual_ext (fs f).monotone _ _ fun k => by
    simp

theorem fr_last (f : X ⟶ Y) : fr f (Fin.last _) = Fin.last _ := by
  rw [fr_eq_regDual]
  exact Diagram.Theory.Normalize.Relative.regDual_ext (fs f).monotone _ _ fun k => by
    simp [k.isLt, (fs f k).isLt]

theorem rslice_congr (f : X ⟶ Y) {i i' : Fin (Y.len + 1)} (e : i = i') :
    rslice f i = eqToHom (congrArg (fun i => X.reg (fr f i)) e) ≫ rslice f i' ≫
      eqToHom (congrArg Y.reg e.symm) := by
  subst e; simp

end Hom

/-! ### Endpoints -/

/-- The endpoint index: `false ↦ 0` (source), `true ↦ k` (target). -/
def endIdx (k : ℕ) : Bool → Fin (k + 1)
  | false => 0
  | true => Fin.last k

theorem Hom.fr_endIdx {X Y : Zig C} (f : X ⟶ Y) : ∀ ε, fr f (endIdx Y.len ε) = endIdx X.len ε
  | false => fr_zero f
  | true => fr_last f

/-- **The endpoint (face) functor** of a zigzag: `false` the source `r₀`, `true` the target
`r_k`; a morphism goes to its regular slice there (`fʳ` preserves endpoints). -/
noncomputable def face (ε : Bool) : Zig C ⥤ C where
  obj X := X.reg (endIdx X.len ε)
  map f := eqToHom (congrArg _ (Hom.fr_endIdx f ε).symm) ≫ Hom.rslice f (endIdx _ ε)
  map_id X := by rw [Hom.rslice_id]; simp
  map_comp {X Y Z} f g := by
    rw [Hom.rslice_comp, Hom.rslice_congr f (Hom.fr_endIdx g ε)]
    simp

theorem face_obj (ε : Bool) (X : Zig C) : (face ε).obj X = X.reg (endIdx X.len ε) := rfl

/-- **Label naturality of endpoints**: `Z(G) ⋙ ∂ = ∂ ⋙ G`. -/
theorem map_comp_face (G : C ⥤ D) (ε : Bool) : map G ⋙ face ε = face ε ⋙ G := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  change eqToHom (congrArg (fun i => G.obj (X.reg i)) (Hom.fr_endIdx f ε).symm) ≫
      Hom.rslice ((map G).map f) (endIdx Y.len ε) =
    G.map (eqToHom (congrArg X.reg (Hom.fr_endIdx f ε).symm) ≫ Hom.rslice f (endIdx Y.len ε))
  rw [G.map_comp, eqToHom_map, Hom.rslice_map]
  rfl

/-! ### Globularity -/

/-- **Transport along the legs**: if `F` inverts every leg of `X`, then `F (r₀) ≅ F (r_i)`. -/
noncomputable def legIso {D' : Type*} [Category D'] (F : C ⥤ D') (X : Zig C)
    (hf : ∀ j, IsIso (F.map (X.fwd j))) (hb : ∀ j, IsIso (F.map (X.bwd j))) :
    (i : ℕ) → (hi : i < X.len + 1) → F.obj (X.reg 0) ≅ F.obj (X.reg ⟨i, hi⟩)
  | 0, _ => Iso.refl _
  | i + 1, hi => legIso F X hf hb i (by omega) ≪≫ asIso (F.map (X.fwd ⟨i, by omega⟩)) ≪≫
      (asIso (F.map (X.bwd ⟨i, by omega⟩))).symm

/-- **Globularity**: if `F` inverts every leg of `X`, the images of the two endpoints agree. -/
noncomputable def endIso {D' : Type*} [Category D'] (F : C ⥤ D') (X : Zig C)
    (hf : ∀ j, IsIso (F.map (X.fwd j))) (hb : ∀ j, IsIso (F.map (X.bwd j))) :
    F.obj ((face false).obj X) ≅ F.obj ((face true).obj X) :=
  legIso F X hf hb X.len (by omega)

end Zig

/-! ### Faces of iterated zigzags -/

namespace ZIter

variable {C : Type w} [Category.{w} C] {D : Type w} [Category.{w} D]

/-- **The face functors** `face n i ε : ZIter (n + 1) C ⥤ ZIter n C`: the endpoint `ε` in
dimension `i`, counted from the outside.  Dimension `0` is the outer zigzag (`Zig.face`); the
face in dimension `i + 1` is the face in dimension `i` applied to every slice (`Zig.map`). -/
noncomputable def face (n : ℕ) (i : Fin (n + 1)) (ε : Bool) : ZIter (n + 1) C ⥤ ZIter n C :=
  go i.1 n i.2
where
  /-- Recursion on the dimension first. -/
  go : (i n : ℕ) → i < n + 1 → (ZIter (n + 1) C ⥤ ZIter n C)
  | 0, _, _ => Zig.face ε
  | i + 1, n + 1, h => Zig.map (go i n (by omega))
  | _ + 1, 0, h => absurd h (by omega)

theorem face_zero (n : ℕ) (ε : Bool) : face n 0 ε = Zig.face (C := ZIter n C) ε := rfl

theorem face_succ (n : ℕ) (i : Fin (n + 1)) (ε : Bool) :
    face (n + 1) i.succ ε = Zig.map (C := ZIter (n + 1) C) (D := ZIter n C) (face n i ε) := rfl

/-- **The cubical identities**: faces in different dimensions commute, with the index shift of
the dimension order. -/
theorem face_face : (n : ℕ) → (i j : Fin (n + 1)) → i ≤ j → (ε δ : Bool) →
    face (C := C) (n + 1) i.castSucc ε ⋙ face n j δ = face (n + 1) j.succ δ ⋙ face n i ε
  | n, ⟨0, _⟩, ⟨j, hj⟩, _, ε, δ =>
    (Zig.map_comp_face (C := ZIter (n + 1) C) (D := ZIter n C) (face n ⟨j, hj⟩ δ) ε).symm
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij, ε, δ =>
    have h := congrArg (Zig.map (C := ZIter (n + 2) C) (D := ZIter n C))
      (face_face n ⟨i, by omega⟩ ⟨j, by omega⟩ (show i ≤ j from Nat.le_of_succ_le_succ hij) ε δ)
    h
  | _, ⟨_ + 1, _⟩, ⟨0, _⟩, hij, _, _ => absurd hij (by simp)
  | 0, ⟨_ + 1, h⟩, _, _, _, _ => absurd h (by omega)

/-- **Label naturality of faces**: change of labels commutes with every face. -/
theorem map_face (G : C ⥤ D) : (n : ℕ) → (i : Fin (n + 1)) → (ε : Bool) →
    map G (n + 1) ⋙ face n i ε = face n i ε ⋙ map G n
  | n, ⟨0, _⟩, ε => Zig.map_comp_face (map G n) ε
  | n + 1, ⟨i + 1, hi⟩, ε =>
    have h := congrArg (Zig.map (C := ZIter (n + 1) C) (D := ZIter n D))
      (map_face G n ⟨i, by omega⟩ ε)
    h
  | 0, ⟨_ + 1, h⟩, _ => absurd h (by omega)

/-! ### Restrictions commute with faces in the other dimensions -/

/-- Regular restriction in the outer dimension commutes with faces in the inner ones. -/
theorem face_succ_reg (n : ℕ) (i : Fin (n + 1)) (ε : Bool) (X : ZIter (n + 2) C)
    (p : Fin ((X : Zig (ZIter (n + 1) C)).len + 1)) :
    ((face (n + 1) i.succ ε).obj X : Zig (ZIter n C)).reg p =
      (face n i ε).obj ((X : Zig (ZIter (n + 1) C)).reg p) := rfl

/-- Singular restriction in the outer dimension commutes with faces in the inner ones. -/
theorem face_succ_sing (n : ℕ) (i : Fin (n + 1)) (ε : Bool) (X : ZIter (n + 2) C)
    (j : Fin (X : Zig (ZIter (n + 1) C)).len) :
    ((face (n + 1) i.succ ε).obj X : Zig (ZIter n C)).sing j =
      (face n i ε).obj ((X : Zig (ZIter (n + 1) C)).sing j) := rfl

/-- On morphisms: the regular slices of the inner face of `f` are the inner faces of the regular
slices of `f`. -/
theorem face_succ_rslice (n : ℕ) (i : Fin (n + 1)) (ε : Bool) {X Y : Zig (ZIter (n + 1) C)}
    (f : X ⟶ Y) (p : Fin (Y.len + 1)) :
    Zig.Hom.rslice ((face (n + 1) i.succ ε).map f) p = (face n i ε).map (Zig.Hom.rslice f p) :=
  Zig.Hom.rslice_map _ f p

theorem face_succ_sslice (n : ℕ) (i : Fin (n + 1)) (ε : Bool) {X Y : Zig (ZIter (n + 1) C)}
    (f : X ⟶ Y) (j : Fin X.len) :
    Zig.Hom.sslice ((face (n + 1) i.succ ε).map f) j = (face n i ε).map (Zig.Hom.sslice f j) :=
  Zig.Hom.sslice_map _ f j

/-! ### Explosion -/

/-- **The points of the explosion** of `X : ZIter n C`: coordinate vectors, outermost first
(the dimension order of `Diagram.Internal.Explode`): a point of `Open X.len` and a point of
the slice there. -/
def Pt : (n : ℕ) → ZIter n C → Type
  | 0, _ => PUnit
  | n + 1, X => Σ a : Open (X : Zig (ZIter n C)).len,
      Pt n ((X : Zig (ZIter n C)).label.obj a)

/-- The label of a point of the explosion. -/
def labelAt : (n : ℕ) → (X : ZIter n C) → Pt n X → C
  | 0, X, _ => X
  | n + 1, X, ⟨a, p⟩ => labelAt n ((X : Zig (ZIter n C)).label.obj a) p

/-- **Explosion commutes with change of labels**: the points of `map G X` are those of `X`. -/
def ptMap (G : C ⥤ D) : (n : ℕ) → (X : ZIter n C) → Pt n ((map G n).obj X) ≃ Pt n X
  | 0, _ => Equiv.refl _
  | n + 1, X => Equiv.sigmaCongrRight fun a => ptMap G n ((X : Zig (ZIter n C)).label.obj a)

theorem labelAt_ptMap (G : C ⥤ D) : (n : ℕ) → (X : ZIter n C) → (p : Pt n ((map G n).obj X)) →
    labelAt n ((map G n).obj X) p = G.obj (labelAt n X (ptMap G n X p))
  | 0, _, _ => rfl
  | n + 1, X, ⟨a, p⟩ => labelAt_ptMap G n ((X : Zig (ZIter n C)).label.obj a) p

/-- **Explosion commutes with faces**: a point of the face in dimension `i` is a point of `X`,
by inserting the endpoint coordinate in position `i`. -/
def faceIncl (ε : Bool) (n : ℕ) (i : Fin (n + 1)) (X : ZIter (n + 1) C) :
    Pt n ((face n i ε).obj X) → Pt (n + 1) X :=
  go i.1 n i.2 X
where
  /-- Recursion on the dimension first. -/
  go : (i n : ℕ) → (h : i < n + 1) → (X : ZIter (n + 1) C) →
      Pt n ((face n ⟨i, h⟩ ε).obj X) → Pt (n + 1) X
  | 0, _, _, X, p => ⟨Open.reg (Zig.endIdx (X : Zig _).len ε), p⟩
  | i + 1, n + 1, h, X, ⟨a, p⟩ =>
    ⟨a, go i n (by omega) ((X : Zig (ZIter (n + 1) C)).label.obj a) p⟩
  | _ + 1, 0, h, _, _ => absurd h (by omega)

theorem labelAt_faceIncl (ε : Bool) (n : ℕ) (i : Fin (n + 1)) (X : ZIter (n + 1) C)
    (p : Pt n ((face n i ε).obj X)) :
    labelAt (n + 1) X (faceIncl ε n i X p) = labelAt n ((face n i ε).obj X) p :=
  go i.1 n i.2 X p
where
  go : (i n : ℕ) → (h : i < n + 1) → (X : ZIter (n + 1) C) →
      (p : Pt n ((face n ⟨i, h⟩ ε).obj X)) →
      labelAt (n + 1) X (faceIncl.go ε i n h X p) = labelAt n ((face n ⟨i, h⟩ ε).obj X) p
  | 0, _, _, _, _ => rfl
  | i + 1, n + 1, h, X, ⟨a, p⟩ => go i n (by omega) ((X : Zig (ZIter (n + 1) C)).label.obj a) p
  | _ + 1, 0, h, _, _ => absurd h (by omega)

theorem faceIncl_injective (ε : Bool) (n : ℕ) (i : Fin (n + 1)) (X : ZIter (n + 1) C) :
    Function.Injective (faceIncl ε n i X) :=
  go i.1 n i.2 X
where
  go : (i n : ℕ) → (h : i < n + 1) → (X : ZIter (n + 1) C) →
      Function.Injective (faceIncl.go ε i n h X)
  | 0, _, _, _, p, q, h => eq_of_heq (Sigma.mk.inj h).2
  | i + 1, n + 1, hi, X, ⟨a, p⟩, ⟨b, q⟩, h => by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    rw [go i n (by omega) _ (eq_of_heq h)]
  | _ + 1, 0, h, _, _, _, _ => absurd h (by omega)

end ZIter

/-! ### Isomorphisms of labelled 1-trusses -/

namespace LTBord

variable {D : Type u₁} [Category.{v₁} D]

/-- The truss isomorphism underlying an isomorphism of labelled 1-trusses (DD Obs 2.1.63). -/
noncomputable def trussIso {P Q : LTBord.{u₂} D} (φ : P ≅ Q) : P.truss.str.Iso Q.truss.str :=
  TBord.trussIso (LTBord.forget.mapIso φ)

lemma iso_hom_fst {P Q : LTBord.{u₂} D} (φ : P ≅ Q) : φ.hom.1 = Bordism.ofIso (trussIso φ) :=
  TBord.hom_eq_ofIso (LTBord.forget.mapIso φ)

lemma iso_inv_fst {P Q : LTBord.{u₂} D} (φ : P ≅ Q) :
    φ.inv.1 = Bordism.ofIso (trussIso φ).symm :=
  congrArg Iso.inv (TBord.eq_isoOfIso_trussIso (LTBord.forget.mapIso φ))

/-- **An isomorphism of labelled 1-trusses is a truss isomorphism with isomorphisms of labels**:
the cross labels of `φ` and `φ⁻¹` at `(a, e a)`. -/
noncomputable def labelIso {P Q : LTBord.{u₂} D} (φ : P ≅ Q) (a : P.truss.carrier) :
    P.label.obj a ≅ Q.label.obj ((trussIso φ).toOrderIso a) :=
  have h₁ : φ.hom.1.rel a ((trussIso φ).toOrderIso a) := by
    rw [iso_hom_fst]; exact (Bordism.ofIso_rel _).2 le_rfl
  have h₂ : φ.inv.1.rel ((trussIso φ).toOrderIso a) a := by
    rw [iso_inv_fst]; exact (Bordism.ofIso_rel _).2 ((trussIso φ).symm_apply_apply a).le
  { hom := φ.hom.2.crossLabel h₁
    inv := φ.inv.2.crossLabel h₂
    hom_inv_id := by
      have h : (φ.hom ≫ φ.inv).1.rel a a := by rw [φ.hom_inv_id]; exact le_refl a
      refine (LBordism.comp_crossLabel φ.hom.2 φ.inv.2 h h₁ h₂).symm.trans ?_
      refine (crossLabel_congr φ.hom_inv_id h (show (𝟙 P : P ⟶ P).1.rel a a from le_refl a)).trans ?_
      rw [id_crossLabel, LBordism.map_homOfLE_self]
    inv_hom_id := by
      have h : (φ.inv ≫ φ.hom).1.rel ((trussIso φ).toOrderIso a) ((trussIso φ).toOrderIso a) := by
        rw [φ.inv_hom_id]; exact le_refl _
      refine (LBordism.comp_crossLabel φ.inv.2 φ.hom.2 h h₂ h₁).symm.trans ?_
      refine (crossLabel_congr φ.inv_hom_id h
        (show (𝟙 Q : Q ⟶ Q).1.rel ((trussIso φ).toOrderIso a) ((trussIso φ).toOrderIso a)
          from le_refl _)).trans ?_
      rw [id_crossLabel, LBordism.map_homOfLE_self] }

end LTBord

/-! ### Explosion commutes with classification -/

namespace OLTower

variable {C : Type w} [Category.{w} C]

/-- The lower tower of an open labelled `(n + 1)`-tower, over the first total poset. -/
def lower {n : ℕ} {B : PartOrd.{0}} (T : OLTower (n + 1) B C) : OLTower n T.tower.1 C :=
  ⟨T.tower.2.2, T.label, T.isOpen.2⟩

/-- **The outer level of the classifier**: read as labelled 1-trusses, the classifier of
`T` is the first bundle labelled by the classifier of the lower tower. -/
noncomputable def clInclIso (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) :
    cl (n + 1) T ⋙ Zig.incl ≅ T.tower.2.1.toLFunctor (cl n T.lower) :=
  Functor.isoWhiskerLeft ((LTBord.isOpen.{0} (ZIter n C)).lift
      (T.tower.2.1.toLFunctor (cl n T.lower)) T.isOpen.1)
    (Functor.isoWhiskerRight Zig.equivalence.counitIso (ObjectProperty.ι _))

/-- The coordinates of the classified zigzag over `x` are the points of the fibre over `x`. -/
noncomputable def clFibreIso (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B) :
    (str (2 * ((cl (n + 1) T).obj x : Zig (ZIter n C)).len + 1) 1).Iso (T.tower.2.1.fibre x) :=
  LTBord.trussIso ((clInclIso n T).app x)

/-- **Explosion commutes with classification**: the slice of the classified zigzag over `x` at
the coordinate `a` is the classifier of the lower tower at the corresponding point of the
fibre. -/
noncomputable def clSliceIso (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B)
    (a : Open ((cl (n + 1) T).obj x : Zig (ZIter n C)).len) :
    ((cl (n + 1) T).obj x : Zig (ZIter n C)).label.obj a ≅
      (cl n T.lower).obj ((clFibreIso n T x).toOrderIso a).1 :=
  LTBord.labelIso ((clInclIso n T).app x) a

/-- **Regular restriction commutes with classification**: the regular slice `r_i` of the
classified zigzag is the classifier of the lower tower at a regular point of the fibre. -/
noncomputable def clRegIso (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B)
    (i : Fin (((cl (n + 1) T).obj x : Zig (ZIter n C)).len + 1)) :
    ((cl (n + 1) T).obj x : Zig (ZIter n C)).reg i ≅
      (cl n T.lower).obj ((clFibreIso n T x).toOrderIso (Open.reg i)).1 :=
  clSliceIso n T x (Open.reg i)

theorem clReg_dim (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B)
    (i : Fin (((cl (n + 1) T).obj x : Zig (ZIter n C)).len + 1)) :
    (T.tower.2.1.fibre x).dim ((clFibreIso n T x).toOrderIso (Open.reg i)) = 1 :=
  ((clFibreIso n T x).dim_eq _).trans (Open.reg_dim i)

/-- **Singular restriction commutes with classification.** -/
noncomputable def clSingIso (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B)
    (j : Fin ((cl (n + 1) T).obj x : Zig (ZIter n C)).len) :
    ((cl (n + 1) T).obj x : Zig (ZIter n C)).sing j ≅
      (cl n T.lower).obj ((clFibreIso n T x).toOrderIso (Open.sing j)).1 :=
  clSliceIso n T x (Open.sing j)

theorem clSing_dim (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B)
    (j : Fin ((cl (n + 1) T).obj x : Zig (ZIter n C)).len) :
    (T.tower.2.1.fibre x).dim ((clFibreIso n T x).toOrderIso (Open.sing j)) = 0 :=
  ((clFibreIso n T x).dim_eq _).trans (Open.sing_dim j)

/-- **Endpoints commute with classification**: the outer face of the classified zigzag is the
classifier of the lower tower at an endpoint of the fibre. -/
noncomputable def clFaceIso (n : ℕ) {B : PartOrd.{0}} (T : OLTower (n + 1) B C) (x : B)
    (ε : Bool) :
    (ZIter.face n 0 ε).obj ((cl (n + 1) T).obj x) ≅
      (cl n T.lower).obj ((clFibreIso n T x).toOrderIso
        (Open.reg (Zig.endIdx ((cl (n + 1) T).obj x : Zig (ZIter n C)).len ε))).1 :=
  clRegIso n T x _

end OLTower

/-! ### Specialisation at a point -/

/-- Functors out of the one-point poset are objects. -/
noncomputable def pointEquiv (D : Type*) [Category D] : (PUnit.{1} ⥤ D) ≌ D where
  functor := (evaluation PUnit.{1} D).obj PUnit.unit
  inverse := Functor.const PUnit.{1}
  unitIso := NatIso.ofComponents (fun F => NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]; simp) fun α => by
      ext x; cases x; simp
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by simp

/-- **PLAN B2 at a point**: open labelled `n`-towers over a point, with concordances, are
`ZIter n C`. -/
noncomputable def OLTowers.pointEquivalence (n : ℕ) (C : Type w) [Category.{w} C] :
    OLTowers n PUnit.{1} C ≌ ZIter n C :=
  OLTowers.equivalence n PUnit C |>.trans (pointEquiv _)

/-- The point equivalence sends a tower to its classifier at the point. -/
theorem OLTowers.pointEquivalence_functor_obj (n : ℕ) (C : Type w) [Category.{w} C]
    (T : OLTowers n PUnit.{1} C) :
    (OLTowers.pointEquivalence n C).functor.obj T = (OLTower.cl n T.obj).obj PUnit.unit := rfl

section Checks

variable (C : Type w) [Category.{w} C]

noncomputable example : OLTowers 0 PUnit.{1} C ≌ C := OLTowers.pointEquivalence 0 C
noncomputable example : OLTowers 1 PUnit.{1} C ≌ Zig C := OLTowers.pointEquivalence 1 C
noncomputable example : OLTowers 2 PUnit.{1} C ≌ Zig (Zig C) := OLTowers.pointEquivalence 2 C

end Checks

end FCT.Truss
