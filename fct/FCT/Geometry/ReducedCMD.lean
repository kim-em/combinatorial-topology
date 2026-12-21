module

public import FCT.Geometry.ReducedBrace
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Iterated local braces and the reduced CMD (Wei Prop 3.33)

* `OrderIso.iicIic y : Iic y ≃o Iic y.1` for `y : Iic x`, and `STower.iicIicBase`.
* **`STower.isCoarsening_iterated`**: the local brace of `y` in the local brace of `x`, rebased
  along the flattening of its base, coarsens onto the local brace of `y.1` by the flattening of
  the total poset (an isomorphism).
* **`LSTower.tdimSig_localBraceOver`**: transverse signatures in a local brace are those in the
  tower (Wei `transverse_iterated_local_brace`), so local braces of CMDs and of `(m, n)`-CMDs are
  again such (`IsCMD.localBraceOver`, `IsCMDmn.localBraceOver`, Wei `local_cmd`).
* `STower.localBraceOver_cons`: local braces commute with putting a bundle underneath.
  **`LSTower.tdimSig_cons`**: a point-regular bundle underneath adds a regular entry to every
  transverse signature; `tdimSig_shift` for `k`-fold shifts.
* **`LSTower.exists_reducedBrace_isCMDmn`**: the combinatorial clauses of the marked half of Prop
  3.33.  At a cell of an `(m, n + k + 1)`-CMD with transverse signature of total dimension `k`,
  the normal form of the local brace is isomorphic to `U.shift k`, with `U` a normal
  `(m − k, n + 1)`-CMD over the same base whose apex is a singular top cell carrying the label of
  the cell (Wei `reduced_cmd`).  That `U` is a singularity needs Prop 3.28.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-- A principal down-set of a principal down-set is a principal down-set. -/
def _root_.OrderIso.iicIic {X : Type*} [Preorder X] {x : X} (y : Set.Iic x) :
    Set.Iic y ≃o Set.Iic y.1 where
  toFun z := ⟨z.1.1, z.2⟩
  invFun z := ⟨⟨z.1, z.2.trans y.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] lemma _root_.OrderIso.iicIic_apply_val {X : Type*} [Preorder X] {x : X} (y : Set.Iic x)
    (z : Set.Iic y) : (OrderIso.iicIic y z).1 = z.1.1 := rfl

namespace Bundle

variable {B E : Type u} [PartialOrder B] [PartialOrder E] (q : Bundle B E)

/-- The restriction of the restriction of `q` to `Iic x` at `y`, flattened, is a coarsening onto
the restriction of `q` at `y.1` over the flattening of the base. -/
def HomOver.iicIic (x : E) (y : Set.Iic x) :
    HomOver ((q.restrict x).restrict y) (q.restrict y.1)
      ⟨OrderIso.iicIic ((q.restrict x).proj y), (OrderIso.iicIic ((q.restrict x).proj y)).monotone⟩
    where
  toFun := ⟨OrderIso.iicIic y, (OrderIso.iicIic y).monotone⟩
  proj_toFun _ := rfl
  frame_mono _ _ _ h := h

lemma HomOver.isCoarsening_iicIic (x : E) (y : Set.Iic x) :
    (HomOver.iicIic q x y).IsCoarsening := by
  rw [isCoarsening_iff]
  refine ⟨fun _ h => h, fun w t ht => ⟨⟨⟨t.1, t.2.trans y.2⟩, t.2⟩, ?_, rfl⟩⟩
  have := congrArg Subtype.val ht
  exact Subtype.ext (Subtype.ext this)

/-- At the bottom level, the flattening is a map from the rebased restriction. -/
def HomOver.iicIicBase (x : E) (y : Set.Iic x)
    (h : Set.Iic ((q.restrict x).proj y).1 = Set.Iic (q.proj y.1)) :
    HomOver (((q.restrict x).restrict y).rebase
        ((OrderIso.iicIic ((q.restrict x).proj y)).trans (Set.orderIsoOfEq _ _ h)))
      (q.restrict y.1) OrderHom.id where
  toFun := ⟨OrderIso.iicIic y, (OrderIso.iicIic y).monotone⟩
  proj_toFun _ := rfl
  frame_mono _ _ _ h := h

lemma HomOver.isCoarsening_iicIicBase (x : E) (y : Set.Iic x)
    (h : Set.Iic ((q.restrict x).proj y).1 = Set.Iic (q.proj y.1)) :
    (HomOver.iicIicBase q x y h).IsCoarsening := by
  rw [isCoarsening_iff]
  refine ⟨fun _ h => by rw [rebase_dim] at h; exact h,
    fun w t ht => ⟨⟨⟨t.1, t.2.trans y.2⟩, t.2⟩, ?_, rfl⟩⟩
  have := congrArg Subtype.val ht
  exact Subtype.ext this

/-- Restrictions of point-regular bundles are point-regular. -/
lemma IsPointRegular.restrict {q : Bundle B E} (hq : q.IsPointRegular) (x : E) :
    (q.restrict x).IsPointRegular :=
  ⟨fun y => ⟨fun a b => by
      have h := (hq.subsingleton y.1).elim ⟨a.1.1, congrArg Subtype.val a.2⟩
        ⟨b.1.1, congrArg Subtype.val b.2⟩
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')⟩,
    fun a => hq.dim_eq_one a.1⟩

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- The base point of a local brace inside a local brace. -/
@[simp] lemma localBraceOver_proj_val {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) (b : B)
    (hb : T.proj x = b) (y : Set.Iic x) : ((T.localBraceOver x b hb).proj y).1 = T.proj y.1 := by
  induction T generalizing b with
  | base => cases hb; rfl
  | snoc T q ih => exact ih (q.proj x) b hb ((q.restrict x).proj y)

/-- The flattening of the base of an iterated local brace. -/
def iicIicBase {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) (y : Set.Iic x) :
    PartOrd.of (Set.Iic ((T.localBraceOver x _ rfl).proj y)) ≃o
      PartOrd.of (Set.Iic (T.proj y.1)) :=
  (OrderIso.iicIic ((T.localBraceOver x _ rfl).proj y)).trans
    (Set.orderIsoOfEq _ _ (congrArg Set.Iic (T.localBraceOver_proj_val x _ rfl y)))

/-- **The local brace of `y` in the local brace of `x` is the local brace of `y`** (Wei
`transverse_iterated_local_brace`): after rebasing along the flattening of the base, the
flattening of the total poset is a coarsening onto the local brace of `y` (indeed an
isomorphism). -/
theorem isCoarsening_iterated {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) (x : F)
    (y : Set.Iic x) :
    (rebase (T.iicIicBase x y) ((T.localBraceOver x _ rfl).localBraceOver y _ rfl)).IsCoarsening
      (T.localBraceOver y.1 _ rfl) ⟨OrderIso.iicIic y, (OrderIso.iicIic y).monotone⟩ := by
  induction n generalizing F with
  | zero =>
    cases T with | snoc T q =>
    cases T
    exact ⟨OrderHom.id, rfl, Bundle.HomOver.iicIicBase q x y _, rfl,
      Bundle.HomOver.isCoarsening_iicIicBase q x y _⟩
  | succ n ih =>
    cases T with | snoc T q =>
    exact ⟨_, ih T (q.proj x) ((q.restrict x).proj y), Bundle.HomOver.iicIic q x y, rfl,
      Bundle.HomOver.isCoarsening_iicIic q x y⟩

/-- **The local brace in a tower with a bundle underneath** is the local brace in the upper tower
with the restricted bundle underneath. -/
theorem localBraceOver_cons {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F) (y : F) (hb : (cons p T).proj y = p.proj (T.proj y)) :
    (cons p T).localBraceOver y _ hb = cons (p.restrict (T.proj y)) (T.localBraceOver y _ rfl) := by
  induction T with
  | base => rfl
  | snoc T q ih =>
    exact congrArg (fun X => snoc (F := PartOrd.of (Set.Iic y)) X (q.restrict y)) (ih (q.proj y) hb)

end STower

/-! ### Signatures -/

lemma totalDim_cons {m : ℕ} (a : Fin 2) (s : Fin m → Fin 2) :
    totalDim (Fin.cons (α := fun _ => Fin 2) a s) = a + totalDim s := by
  simp [totalDim, Fin.sum_univ_succ]

lemma IsTransversal.of_cons {m : ℕ} {s : Fin m → Fin 2}
    (h : IsTransversal (Fin.cons (α := fun _ => Fin 2) 1 s)) : IsTransversal s := fun i => by
  have := h i.succ
  rw [Fin.cons_succ, totalDim_cons] at this
  simpa [Nat.add_comm 1 (totalDim s)] using this

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-! ### The iterated local brace -/

lemma iicIic_functor_comp {X : Type u} [PartialOrder X] (L : X ⥤ C) (x : X) (y : Set.Iic x) :
    (⟨OrderIso.iicIic y, (OrderIso.iicIic y).monotone⟩ : Set.Iic y →o Set.Iic y.1).monotone.functor ⋙
      (OrderHom.iicVal y.1).monotone.functor ⋙ L =
    (OrderHom.iicVal y).monotone.functor ⋙ (OrderHom.iicVal x).monotone.functor ⋙ L := by
  have hfun : (⟨OrderIso.iicIic y, (OrderIso.iicIic y).monotone⟩ :
      Set.Iic y →o Set.Iic y.1).monotone.functor ⋙ (OrderHom.iicVal y.1).monotone.functor =
      (OrderHom.iicVal y).monotone.functor ⋙ (OrderHom.iicVal x).monotone.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  rw [← Functor.assoc, hfun, Functor.assoc]

/-- **The transverse signature in a local brace is the transverse signature in the tower** (Wei
`transverse_iterated_local_brace`). -/
theorem tdimSig_localBraceOver (A : LSTower B (n + 1) C) (x : A.top) (y : Set.Iic x) :
    (A.localBraceOver x _ rfl).tdimSig y = A.tdimSig y.1 := by
  set L := A.localBraceOver x _ rfl
  set Z := L.localBraceOver y _ rfl
  set Y := A.localBraceOver y.1 _ rfl
  set e := A.tower.iicIicBase x y
  let c : Coarsening (Z.rebase e) Y :=
    ⟨⟨OrderIso.iicIic y, (OrderIso.iicIic y).monotone⟩, A.tower.isCoarsening_iterated x y,
      iicIic_functor_comp A.label x y⟩
  let R : Out Z := ⟨Y.nf.tgt.rebase e.symm, Coarsening.unrebase e (c.comp Y.nf.map)⟩
  have hR : IsTop R := (isTop_iff_isNormal_tgt R).2 ((isNormal_tgt_of_isTop Y.isTop_nf).rebase _)
  rw [L.tdimSig_eq_of_isTop y rfl hR]
  exact STower.dimSig_rebase _ _ _

/-- **Local braces of CMDs are CMDs** (Wei `local_cmd`). -/
theorem IsCMD.localBraceOver {A : LSTower B (n + 1) C} (h : A.IsCMD) (x : A.top) :
    (A.localBraceOver x _ rfl).IsCMD := fun y =>
  (tdimSig_localBraceOver A x y).symm ▸ h y.1

/-- **Local braces of `(m, n)`-CMDs are `(m, n)`-CMDs** (Wei `local_cmd`). -/
theorem IsCMDmn.localBraceOver {m : ℕ} {A : LSTower B (n + 1) Bool} (h : A.IsCMDmn m)
    (x : A.top) : (A.localBraceOver x _ rfl).IsCMDmn m :=
  ⟨h.1, h.2.1.localBraceOver x, fun y hy => (tdimSig_localBraceOver A x y).symm ▸ h.2.2 _ hy⟩

/-! ### Transverse signatures of shifts -/

variable {E : PartOrd.{u}}

/-- **A point-regular bundle underneath adds a regular entry to every transverse signature.** -/
theorem tdimSig_cons {p : Bundle B E} (hp : p.IsPointRegular) (A : LSTower E (n + 1) C)
    (y : A.top) :
    (A.cons p).tdimSig y = Fin.cons (α := fun _ => Fin 2) 1 (A.tdimSig y) := by
  have hb : (STower.cons p A.tower).proj y = p.proj (A.tower.proj y) := by
    rw [STower.proj_cons]; rfl
  let p' : Bundle (PartOrd.of (Set.Iic (p.proj (A.tower.proj y))))
      (PartOrd.of (Set.Iic (A.tower.proj y))) := p.restrict (A.tower.proj y)
  set N := (A.localBraceOver y _ rfl).nf
  have hT := STower.localBraceOver_cons p A.tower y hb
  let i : Coarsening ((A.cons p).localBraceOver y _ hb) ((A.localBraceOver y _ rfl).cons p') :=
    ⟨OrderHom.id, by
      change (STower.cons p A.tower).localBraceOver y _ hb |>.IsCoarsening _ _
      rw [hT]; exact .id _, rfl⟩
  let R : Out ((A.cons p).localBraceOver y _ hb) := ⟨N.tgt.cons p', i.comp (N.map.cons p')⟩
  have hR : IsTop R := (isTop_iff_isNormal_tgt R).2
    ((isNormal_tgt_of_isTop (A.localBraceOver y _ rfl).isTop_nf).cons (hp.restrict _))
  rw [(A.cons p).tdimSig_eq_of_isTop y hb hR]
  have h₁ := STower.dimSig_cons p' N.tgt.tower (N.map.toFun (A.apex y))
  rw [(hp.restrict _).dim_eq_one] at h₁
  exact h₁

/-- The transverse signatures of a `k`-fold shift. -/
theorem tdimSig_shift (k : ℕ) (U : LSTower B (n + 1) C) (u : U.top) :
    IsTransversal ((U.shift k).tdimSig u) → IsTransversal (U.tdimSig u) ∧
      totalDim ((U.shift k).tdimSig u) = k + totalDim (U.tdimSig u) := by
  induction k with
  | zero => exact fun h => ⟨h, (Nat.zero_add _).symm⟩
  | succ k ih =>
    intro h
    have e : (U.shift (k + 1)).tdimSig u = Fin.cons (α := fun _ => Fin 2) 1 ((U.shift k).tdimSig u) :=
      tdimSig_cons (Bundle.isPointRegular_unit B) (U.shift k) u
    rw [e] at h ⊢
    obtain ⟨h₁, h₂⟩ := ih h.of_cons
    refine ⟨h₁, ?_⟩
    rw [totalDim_cons, h₂]
    simp; omega

/-! ### The reduced brace of a CMD -/

/-- **The marked half of Wei Prop 3.33, combinatorial clauses.**  At a cell `x` of an
`(m, n + k + 1)`-CMD whose transverse signature has total dimension `k`, the normal form of the
local brace is isomorphic to the `k`-fold shift of a normal `(m − k, n + 1)`-CMD `U` over the same
base, whose apex is a top cell, singular at every level, with the label of `x` (Wei
`reduced_cmd`, `marked_local_normal_form`; for tangles the singularity clause is
`LSTower.exists_reducedBrace_isSingularity`). -/
theorem exists_reducedBrace_isCMDmn {m k : ℕ} {A : LSTower B (n + k + 1) Bool} (hA : A.IsCMDmn m)
    (x : A.top) (hk : totalDim (A.tdimSig x) = k) :
    ∃ (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (n + 1) Bool)
      (c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (U.shift k)),
      c.IsIso ∧ U.IsNormal ∧ U.IsCMDmn (m - k) ∧
      IsTop (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) ∧
      (∀ i, U.tower.dimSig (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) i = 0) ∧
      U.label.obj (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) = A.label.obj x := by
  obtain ⟨U, c, hc, hU, htop, hsig, hlab⟩ := A.exists_reducedBrace x (hA.2.1 x) hk
  have key : ∀ u : U.top, ∃ z : Set.Iic x, (U.shift k).tdimSig u = A.tdimSig z.1 ∧
      U.label.obj u = A.label.obj z.1 := by
    intro u
    obtain ⟨a, rfl⟩ := c.surjective u
    obtain ⟨z, rfl⟩ := (A.localBraceOver x _ rfl).nf.map.surjective a
    refine ⟨z, ?_, ?_⟩
    · rw [c.tdimSig_map, (A.localBraceOver x _ rfl).nf.map.tdimSig_map]
      exact tdimSig_localBraceOver A x z
    · exact (c.label_obj _).trans ((A.localBraceOver x _ rfl).nf.map.label_obj z)
  refine ⟨U, c, hc, hU, ⟨by have := hA.1; omega, fun u => ?_, fun u hu => ?_⟩, htop, hsig, hlab⟩
  · obtain ⟨z, hz, -⟩ := key u
    exact (tdimSig_shift k U u (hz ▸ hA.2.1 z.1)).1
  · obtain ⟨z, hz, hl⟩ := key u
    have h := tdimSig_shift k U u (hz ▸ hA.2.1 z.1)
    have hm := hA.2.2 z.1 (hl ▸ hu)
    rw [← hz, h.2] at hm
    omega

end LSTower

/-! ### Checks -/

namespace Checks

open LSTower

/-- Transverse signatures of the empty tangle, read in a local brace. -/
example {B : PartOrd.{0}} (x : (empty B 2).top) (y : Set.Iic x) :
    ((empty B 2).localBraceOver x _ rfl).tdimSig y = fun _ => 1 := by
  rw [tdimSig_localBraceOver]; exact tdimSig_of_unmarked _ rfl

end Checks

end FCT.Truss
