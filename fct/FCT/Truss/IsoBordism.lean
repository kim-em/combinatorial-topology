module

public import FCT.Truss.SingMap

/-!
# Invertible bordisms are isomorphisms of 1-trusses (DD Obs 2.1.63)

Dorn–Douglas, *Framed combinatorial topology*, Obs 2.1.63 (`docs/ReferenceResults.md` row `BD8`):
every isomorphism `X ≅ Y` in `TBord` is the bordism `Bordism.ofIso e` of a balanced isomorphism of
1-trusses `e : X.Iso Y`, and `e` is unique (`OneTrussStr.Iso.ext'`).  Hence isomorphisms in `TBord`
are unique, and so are natural isomorphisms of functors into `TBord`.  DD Obs 2.1.98 states the last
fact as the uniqueness of 1-truss bundle isobordisms.

## Proof

Let `B : X ⇸ Y` and `C : Y ⇸ X` be mutually inverse.  The singular map of a composite is the
composite of singular maps and the regular map of a composite is the composite of regular maps in
the opposite order (both by definition of `Bordism.comp`), so `B.sing` and `C.sing` are inverse
bijections of singular elements, and `C.reg` and `B.reg` of regular elements.  Gluing `B.sing` on
singular elements and `C.reg` on regular elements gives a bijection `T → S` that preserves
dimension.  It is strictly frame-monotone: on singular elements by `Bordism.sing_mono`, on regular
elements by its dual `Bordism.reg_mono`, and across dimensions by bimonotonicity
(`Bordism.fLT_sing_of_fLT_reg`, `Bordism.fLT_reg_of_fLT_sing`).  A dimension-preserving frame
isomorphism is a 1-truss isomorphism (`OneTrussStr.Iso.ofFrameIso`), and its bordism has singular
map `B.sing`, so equals `B` by singular determination (`Bordism.ext_sing`).

## Main declarations

* `Bordism.isoOfComp`, `Bordism.eq_ofIso_isoOfComp`: an invertible bordism is `ofIso e`.
* `TBord.trussIso`, `TBord.hom_eq_ofIso`, `TBord.isoEquiv : (X ≅ Y) ≃ X.str.Iso Y.str`.
* `TBord.instSubsingletonIso`: isomorphisms in `TBord` are unique.
* `TBord.subsingleton_functor_iso`: natural isomorphisms of functors `B ⥤ TBord` are unique.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OneTrussStr

universe u v w

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

namespace OneTrussStr

/-- An order isomorphism of frame orders preserves frame adjacency. -/
lemma fAdj_apply_iff (e : X.Fr ≃o Y.Fr) (a b : T) : Y.FAdj (e a) (e b) ↔ X.FAdj a b :=
  or_congr (apply_covBy_apply_iff e) (apply_covBy_apply_iff e)

/-- **A dimension-preserving frame isomorphism is an isomorphism of 1-trusses**: the face order is
recovered from the frame order and the dimension (`OneTrussStr.le_iff`). -/
def Iso.ofFrameIso (e : X.Fr ≃o Y.Fr) (hdim : ∀ a, Y.dim (e a) = X.dim a) : X.Iso Y where
  toOrderIso :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} => by
        rw [Y.le_iff, X.le_iff]
        exact or_congr e.injective.eq_iff
          (and_congr (fAdj_apply_iff e a b) (Iff.of_eq (congrArg (· = 1) (hdim a)))) }
  frame_iff _ _ := e.le_iff_le
  dim_eq := hdim

end OneTrussStr

namespace Bordism

variable (B : Bordism X Y)

/-- The regular map of a bordism is frame-monotone (from bimonotonicity; dual to
`Bordism.sing_mono`). -/
theorem reg_mono (r r' : {b // Y.dim b = 1}) (h : Y.FLE r.1 r'.1) :
    X.FLE (B.reg r).1 (B.reg r').1 := by
  rcases X.fLT_or_fLE (B.reg r').1 (B.reg r).1 with h' | h'
  · rcases eq_or_ne r.1 r'.1 with e | e
    · obtain rfl : r = r' := Subtype.ext e
      exact absurd h' (X.fLT_irrefl _)
    · exact (B.isBordism.bimono h' (Y.fLT_of_fLE_of_ne h e) (B.rel_reg r') (B.rel_reg r)).elim
  · exact h'

/-- A singular element below the regular image `reg r` maps below `r`. -/
theorem fLT_sing_of_fLT_reg (s : {a // X.dim a = 0}) (r : {b // Y.dim b = 1})
    (h : X.FLT s.1 (B.reg r).1) : Y.FLT (B.sing s).1 r.1 := by
  rcases Y.fLT_or_fLE (B.sing s).1 r.1 with h' | h'
  · exact h'
  · exact (B.isBordism.bimono h (Y.fLT_of_fLE_of_ne h'
      (ne_of_dim_eq_zero_of_dim_eq_one (B.sing s).2 r.2).symm) (B.rel_sing s) (B.rel_reg r)).elim

/-- A singular element above the regular image `reg r` maps above `r`. -/
theorem fLT_reg_of_fLT_sing (s : {a // X.dim a = 0}) (r : {b // Y.dim b = 1})
    (h : X.FLT (B.reg r).1 s.1) : Y.FLT r.1 (B.sing s).1 := by
  rcases Y.fLT_or_fLE r.1 (B.sing s).1 with h' | h'
  · exact h'
  · exact (B.isBordism.bimono h (Y.fLT_of_fLE_of_ne h'
      (ne_of_dim_eq_zero_of_dim_eq_one (B.sing s).2 r.2)) (B.rel_reg r) (B.rel_sing s)).elim

/-! ### Mutually inverse bordisms -/

variable {B} {C : Bordism Y X}

/-- The candidate isomorphism of an inverse pair: `B.sing` on singular elements, `C.reg` on
regular elements. -/
def isoFun (B : Bordism X Y) (C : Bordism Y X) (a : T) : S :=
  if h : X.dim a = 0 then (B.sing ⟨a, h⟩).1 else (C.reg ⟨a, dim_eq_one_of_ne_zero h⟩).1

lemma isoFun_of_dim_eq_zero {a : T} (h : X.dim a = 0) : isoFun B C a = (B.sing ⟨a, h⟩).1 :=
  dite_eq_left_of_eq_true (eq_true h)

lemma isoFun_of_dim_eq_one {a : T} (h : X.dim a = 1) : isoFun B C a = (C.reg ⟨a, h⟩).1 :=
  dite_eq_right_of_eq_false (eq_false (by rw [h]; decide))

lemma dim_isoFun (a : T) : Y.dim (isoFun B C a) = X.dim a := by
  rcases fin2_eq_zero_or_one (X.dim a) with h | h
  · rw [isoFun_of_dim_eq_zero h, h]; exact (B.sing _).2
  · rw [isoFun_of_dim_eq_one h, h]; exact (C.reg _).2

variable (hBC : B.comp C = Bordism.id X)
include hBC

lemma sing_sing_of_comp_eq_id (a : {a // X.dim a = 0}) : C.sing (B.sing a) = a :=
  congrFun (congrArg Bordism.sing hBC) a

lemma reg_reg_of_comp_eq_id (a : {a // X.dim a = 1}) : B.reg (C.reg a) = a :=
  congrFun (congrArg Bordism.reg hBC) a

lemma isoFun_isoFun (a : T) : isoFun C B (isoFun B C a) = a := by
  rcases fin2_eq_zero_or_one (X.dim a) with h | h
  · rw [isoFun_of_dim_eq_zero h, isoFun_of_dim_eq_zero (B.sing _).2, Subtype.coe_eta,
      sing_sing_of_comp_eq_id hBC]
  · rw [isoFun_of_dim_eq_one h, isoFun_of_dim_eq_one (C.reg _).2, Subtype.coe_eta,
      reg_reg_of_comp_eq_id hBC]

/-- The glued map of an inverse pair is strictly frame-monotone. -/
theorem fLT_isoFun {a a' : T} (h : X.FLT a a') : Y.FLT (isoFun B C a) (isoFun B C a') := by
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha <;>
    rcases fin2_eq_zero_or_one (X.dim a') with ha' | ha'
  · rw [isoFun_of_dim_eq_zero ha, isoFun_of_dim_eq_zero ha']
    refine Y.fLT_of_fLE_of_ne (B.sing_mono _ _ (X.fLE_of_fLT h)) fun e => X.fLT_irrefl a ?_
    have := congrArg (fun s => (C.sing s).1) (Subtype.ext e)
    simp only [sing_sing_of_comp_eq_id hBC] at this
    exact this ▸ h
  · rw [isoFun_of_dim_eq_zero ha, isoFun_of_dim_eq_one ha']
    refine B.fLT_sing_of_fLT_reg _ _ ?_
    rw [reg_reg_of_comp_eq_id hBC]; exact h
  · rw [isoFun_of_dim_eq_one ha, isoFun_of_dim_eq_zero ha']
    refine B.fLT_reg_of_fLT_sing _ _ ?_
    rw [reg_reg_of_comp_eq_id hBC]; exact h
  · rw [isoFun_of_dim_eq_one ha, isoFun_of_dim_eq_one ha']
    refine Y.fLT_of_fLE_of_ne (C.reg_mono _ _ (X.fLE_of_fLT h)) fun e => X.fLT_irrefl a ?_
    have := congrArg (fun r => (B.reg r).1) (Subtype.ext e)
    simp only [reg_reg_of_comp_eq_id hBC] at this
    exact this ▸ h

theorem strictMono_isoFun :
    StrictMono (fun a : X.Fr => Y.toFr (isoFun B C (X.toFr.symm a))) :=
  fun _ _ h => fLT_isoFun hBC h

omit hBC in
/-- **An invertible bordism determines an isomorphism of 1-trusses** (DD Obs 2.1.63). -/
def isoOfComp (hBC : B.comp C = Bordism.id X) (hCB : C.comp B = Bordism.id Y) : X.Iso Y :=
  Iso.ofFrameIso
    { toFun := fun a => Y.toFr (isoFun B C (X.toFr.symm a))
      invFun := fun b => X.toFr (isoFun C B (Y.toFr.symm b))
      left_inv a := by
        change isoFun C B (isoFun B C a) = a
        exact isoFun_isoFun hBC a
      right_inv b := by
        change isoFun B C (isoFun C B b) = b
        exact isoFun_isoFun hCB b
      map_rel_iff' := fun {_ _} => (strictMono_isoFun hBC).le_iff_le }
    fun a => dim_isoFun (B := B) (C := C) a

omit hBC in
/-- **An invertible bordism is the bordism of an isomorphism of 1-trusses** (DD Obs 2.1.63). -/
theorem eq_ofIso_isoOfComp (hBC : B.comp C = Bordism.id X) (hCB : C.comp B = Bordism.id Y) :
    B = ofIso (isoOfComp hBC hCB) :=
  ext_sing <| funext fun s => Subtype.ext <| by
    change (B.sing s).1 = isoFun B C s.1
    rw [isoFun_of_dim_eq_zero s.2]

end Bordism

namespace TBord

variable {X Y : TBord.{u}}

/-- The isomorphism of 1-trusses underlying an isomorphism in `TBord`. -/
def trussIso (f : X ≅ Y) : X.str.Iso Y.str :=
  Bordism.isoOfComp (B := f.hom) (C := f.inv) f.hom_inv_id f.inv_hom_id

/-- **Every isomorphism in `TBord` is the graph of an isomorphism of 1-trusses** (DD Obs 2.1.63). -/
theorem hom_eq_ofIso (f : X ≅ Y) : f.hom = Bordism.ofIso (trussIso f) :=
  Bordism.eq_ofIso_isoOfComp _ _

theorem eq_isoOfIso_trussIso (f : X ≅ Y) : f = isoOfIso (trussIso f) :=
  Iso.ext (hom_eq_ofIso f)

/-- **Isomorphisms in `TBord` are unique** (DD Obs 2.1.63, from `OneTrussStr.Iso.ext'`). -/
instance instSubsingletonIso : Subsingleton (X ≅ Y) :=
  ⟨fun f g => by
    rw [eq_isoOfIso_trussIso f, eq_isoOfIso_trussIso g, Subsingleton.elim (trussIso f)]⟩

/-- Isomorphisms in `TBord` are exactly isomorphisms of 1-trusses. -/
def isoEquiv : (X ≅ Y) ≃ X.str.Iso Y.str where
  toFun := trussIso
  invFun := isoOfIso
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- A bordism is invertible iff it is the bordism of an isomorphism of 1-trusses. -/
theorem isIso_iff (B : X ⟶ Y) : IsIso B ↔ ∃ e : X.str.Iso Y.str, B = Bordism.ofIso e :=
  ⟨fun _ => ⟨trussIso (asIso B), hom_eq_ofIso (asIso B)⟩,
    fun ⟨e, h⟩ => h ▸ (isoOfIso e).isIso_hom⟩

/-- **Natural isomorphisms of functors into `TBord` are unique**: DD Obs 2.1.98 (1-truss bundle
isobordisms are unique). -/
instance subsingleton_functor_iso {J : Type w} [Category J] (F G : J ⥤ TBord.{u}) :
    Subsingleton (F ≅ G) :=
  ⟨fun α β => by
    ext x
    exact congrArg Iso.hom (Subsingleton.elim (α.app x) (β.app x))⟩

end TBord

end FCT.Truss
