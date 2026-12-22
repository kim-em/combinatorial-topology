module

public import FCT.Truss.DenseTowerComparisonTarget

/-!
# Tower presentations at every height (B4, PR 5 of `wt/briefs/N-fct-tower.md`)

A dense tower of height `n + 1` over a graph `G` is a valid dense bundle
`Z : ZBundle G ((catLevel C).iter n)`.  Its first level is the open bundle `Z.toO`, and its upper
levels are the dense tower `Z.unfold` of height `n` over the total graph `(Z.toO).total`
(`Diagram.Theory.Normalize.ZTotal`).  An FCT labelled tower of height `n + 1` is a snoc tower
`T : STower B (n + 1) F` with labels `L : F ⥤ C`.  Its first bundle and its upper tower over the
total poset of the first bundle are `T.uncons` (`STower.uncons`), and the top total poset `F`
and the labels `L` are shared by the tower and its upper tower.

**A presentation** of `(T, L)` by `Z` along a bijection `pt` of the vertices of `G` onto `B`
(`TPres n T L pt Z hZ`) follows this recursion.

* At height one, `T = snoc base p`, it is a dense presentation of `(p, L)`
  (`Bundle.DensePres`): coordinates of every fibre, and the labels of `Z` read off `L`.
* At height `n + 2` it is a shape of the first bundle over `Z.toO` (`Bundle.Shape`: fibre
  coordinates, singular maps and generation), together with a presentation of the upper tower
  by `Z.unfold` along the vertex bijection `Shape.totEquiv` of the total graph onto the total
  poset of the first bundle.

The recursion matches `unfold` and so diagram's tower coarsenings `TC` and normaliser `TC.N`
(`Diagram.Theory.Normalize.ZTower`).

## Main declarations

* `TPres n T L pt Z hZ`, with `TPres.shape` and `TPres.upper` at heights `n + 2`.
* `TPres.toZPres`: at height one, the presentation of `FCT.Truss.DenseTowerComparison`.
* **`TPres.eq`**: a presentation determines the dense tower.  If `Z` and `Z'` both present
  `(T, L)` along `pt`, then `Z = Z'`.  The fibre coordinates are unique (`Shape` is a
  subsingleton, and isomorphisms of 1-trusses are unique).  Lengths, singular maps and labels are
  therefore forced at every level, and `fold_unfold` reassembles the levels.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Casting coordinates along equal lengths -/

namespace Coord

/-- An open coordinate read along an equality of lengths. -/
def Open.cast {k k' : ℕ} (h : k = k') (c : Open k) : Open k' := ⟨Fin.cast (by rw [h]) c.idx⟩

@[simp] lemma Open.cast_idx {k k' : ℕ} (h : k = k') (c : Open k) :
    (Open.cast h c).idx.val = c.idx.val := rfl

lemma Open.cast_sing {k k' : ℕ} (h : k = k') (j : Fin k) :
    Open.cast h (Open.sing j) = Open.sing (Fin.cast h j) := Coord.ext rfl

lemma Open.cast_reg {k k' : ℕ} (h : k = k') (i : Fin (k + 1)) :
    Open.cast h (Open.reg i) = Open.reg (Fin.cast (by rw [h]) i) := Coord.ext rfl

lemma Open.cast_mk {k k' : ℕ} (h : k = k') (q : Pos k) :
    Open.cast h ⟨q⟩ = ⟨Fin.cast (by rw [h]) q⟩ := rfl

/-- Coordinate isomorphisms onto open coordinate 1-trusses agree along equal lengths. -/
lemma iso_symm_cast {T : Type*} [PartialOrder T] {X : OneTrussStr T} {k k' : ℕ} (h : k = k')
    (e : X.Iso (str (2 * k + 1) 1)) (e' : X.Iso (str (2 * k' + 1) 1)) (c : Open k) :
    e.toOrderIso.symm c = e'.toOrderIso.symm (Open.cast h c) := by
  subst h
  obtain rfl : e = e' := Subsingleton.elim _ _
  rfl

end Coord

/-! ### Shapes over two dense bundles on one graph -/

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {M M' : Level} {G : Graph}
  {p : Bundle B E} {pt : Fin G.n ≃ B} {Z : ZBundle G M} {Z' : ZBundle G M'} {hZ : Z.Typed}
  {hZ' : Z'.Typed}

namespace Shape

variable (S : p.Shape (Z.toO hZ) pt) (S' : p.Shape (Z'.toO hZ') pt)
include S S'

/-- The fibre lengths are forced: both count the singular elements of the fibre. -/
lemma len_eq (b : Fin G.n) : (Z.fib b).len = (Z'.fib b).len :=
  Fin.equiv_iff_eq.1 ⟨(S.sg b).trans (S'.sg b).symm⟩

/-- The fibre coordinates are forced. -/
lemma elt_eq (b : Fin G.n) (c : Open (Z.fib b).len) :
    S.elt b c = S'.elt b (Open.cast (S.len_eq S' b) c) :=
  iso_symm_cast _ _ _ c

lemma sg_eq (b : Fin G.n) (j : Fin (Z.fib b).len) :
    S.sg b j = S'.sg b (Fin.cast (S.len_eq S' b) j) :=
  Subtype.ext ((S.elt_eq S' b _).trans (congrArg _ (Open.cast_sing _ j)))

/-- The singular maps are forced. -/
lemma sing_val_eq (a : Fin G.na) (j : Fin (Z.fib (G.src a)).len) :
    ((Z.toO hZ).sing a j).val = ((Z'.toO hZ').sing a (Fin.cast (S.len_eq S' _) j)).val := by
  have h1 := S.sg_sing a j
  have h2 := S'.sg_sing a (Fin.cast (S.len_eq S' _) j)
  rw [← S.sg_eq S' (G.src a) j] at h2
  have h3 := (S.sg_eq S' (G.tgt a) ((Z.toO hZ).sing a j)).symm.trans (h1.trans h2.symm)
  exact congrArg Fin.val ((S'.sg _).injective h3)

end Shape

end Bundle

/-- Open bundles with the same base, equal lengths and equal singular maps are equal. -/
lemma OBundle.eq_of_len {n na : ℕ} {src tgt : Fin na → Fin n} {len len' : Fin n → ℕ}
    {sing : ∀ a, Fin (len (src a)) → Fin (len (tgt a))}
    {sing' : ∀ a, Fin (len' (src a)) → Fin (len' (tgt a))} (hl : ∀ b, len b = len' b)
    (hs : ∀ a j, (sing a j).val = (sing' a (Fin.cast (hl _) j)).val) :
    (⟨n, len, na, src, tgt, sing⟩ : OBundle) = ⟨n, len', na, src, tgt, sing'⟩ := by
  obtain rfl : len = len' := funext hl
  obtain rfl : sing = sing' := funext fun a => funext fun j => Fin.ext (hs a j)
  rfl

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {M M' : Level} {G : Graph}
  {p : Bundle B E} {pt : Fin G.n ≃ B} {Z : ZBundle G M} {Z' : ZBundle G M'} {hZ : Z.Typed}
  {hZ' : Z'.Typed}

/-- **The first level is forced**: two dense bundles on one graph with shapes of one bundle have
the same open bundle. -/
lemma toO_eq (S : p.Shape (Z.toO hZ) pt) (S' : p.Shape (Z'.toO hZ') pt) :
    Z.toO hZ = Z'.toO hZ' :=
  OBundle.eq_of_len (S.len_eq S') (S.sing_val_eq S')

end Bundle.Shape

/-! ### Dense presentations determine their dense bundle -/

namespace Bundle.DensePres

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {C : Type} [Category.{0} C]
  {p : Bundle B E} {L : E ⥤ C} {G : Graph} {pt : Fin G.n ≃ B} {Z Z' : ZBundle G (catLevel C)}

/-- **A dense presentation determines the dense bundle.** -/
theorem eq (hZ : Z.OK) (hZ' : Z'.OK) (D : p.DensePres L pt Z hZ.typed)
    (D' : p.DensePres L pt Z' hZ'.typed) : Z = Z' := by
  have hl := D.S.len_eq D'.S
  have he := D.S.elt_eq D'.S
  have hfib : ∀ b, Z.fib b = Z'.fib b := by
    intro b
    refine Relative.Zigzag.ext' (hl b) (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · have h1 := D.obj b (rPos i)
      have h2 := D'.obj b (rPos (Fin.cast (by rw [hl b]) i))
      rw [X, ofZigzag_obj_rPos] at h1
      rw [X, ofZigzag_obj_rPos] at h2
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg (fun x => L.obj x.1) ((he b _).trans (congrArg _ (Coord.ext rfl)))
    · have h1 := D.obj b (sPos j)
      have h2 := D'.obj b (sPos (Fin.cast (hl b) j))
      rw [X, ofZigzag_obj_sPos] at h1
      rw [X, ofZigzag_obj_sPos] at h2
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg (fun x => L.obj x.1) ((he b _).trans (congrArg _ (Coord.ext rfl)))
    · refine (D.fwd b j).trans (Eq.trans (lmor_congr _ _ _ ?_ ?_) (D'.fwd b _).symm)
      · exact congrArg Subtype.val ((he b _).trans (congrArg _ (Open.cast_reg _ _)))
      · exact congrArg Subtype.val ((he b _).trans (congrArg _ (Open.cast_sing _ _)))
    · refine (D.bwd b j).trans (Eq.trans (lmor_congr _ _ _ ?_ ?_) (D'.bwd b _).symm)
      · exact congrArg Subtype.val ((he b _).trans (congrArg _ (Open.cast_reg _ _)))
      · exact congrArg Subtype.val ((he b _).trans (congrArg _ (Open.cast_sing _ _)))
  have hs := D.S.sing_val_eq D'.S
  refine ZBundle.ext_of (funext hfib) (funext fun a => ?_)
  have hd : (Z.map a).dom = (Z'.map a).dom := (hZ.dom a).trans ((hfib _).trans (hZ'.dom a).symm)
  have hc : (Z.map a).cod = (Z'.map a).cod := (hZ.cod a).trans ((hfib _).trans (hZ'.cod a).symm)
  have hsv : ∀ j, ((Z.map a).sing j).val =
      ((Z'.map a).sing (Fin.cast (congrArg Zigzag.len hd) j)).val := fun j =>
    hs a (Fin.cast (congrArg Zigzag.len (hZ.dom a)) j)
  refine Relative.ZMap.ext' hd hc hsv (fun i => ?_) (fun j => ?_) (fun i => ?_)
  · rw [(hZ.map_ok a).reg_eq, (hZ'.map_ok a).reg_eq]
    exact regDual_val_congr _ _ (congrArg Zigzag.len hd) hsv _ _ rfl
  · have h1 := D.singC a (Fin.cast (congrArg Zigzag.len (hZ.dom a)) j)
    have h2 := D'.singC a (Fin.cast (hl _) (Fin.cast (congrArg Zigzag.len (hZ.dom a)) j))
    refine (Eq.trans (congrArg (Z.map a).singC (Fin.ext rfl)) h1).trans
      (Eq.trans (lmor_congr _ _ _ ?_ ?_) (h2.symm.trans (congrArg (Z'.map a).singC (Fin.ext rfl))))
    · exact congrArg Subtype.val ((he _ _).trans (congrArg _ (Open.cast_sing _ _)))
    · refine congrArg Subtype.val ((he _ _).trans (congrArg _ (Coord.ext (Fin.ext ?_))))
      have := hs a (Fin.cast (congrArg Zigzag.len (hZ.dom a)) j)
      simp only [Open.cast_idx, Open.sing, Fin.val_cast] at this ⊢
      omega
  · have h1 := D.regC a (Fin.cast (congrArg (fun Y => Y.len + 1) (hZ.cod a)) i)
    have h2 := D'.regC a (Fin.cast (by rw [hl]) (Fin.cast (congrArg (fun Y => Y.len + 1) (hZ.cod a)) i))
    refine (Eq.trans (congrArg (Z.map a).regC (Fin.ext rfl)) h1).trans
      (Eq.trans (lmor_congr _ _ _ ?_ ?_) (h2.symm.trans (congrArg (Z'.map a).regC (Fin.ext rfl))))
    · refine congrArg Subtype.val ((he _ _).trans (congrArg _ (Coord.ext (Fin.ext ?_))))
      have := regDual_val_congr _ _ (hl _) (hs a)
        (Fin.cast (congrArg (fun Y => Y.len + 1) (hZ.cod a)) i)
        (Fin.cast (by rw [hl]) (Fin.cast (congrArg (fun Y => Y.len + 1) (hZ.cod a)) i)) rfl
      simp only [Open.cast_idx, Open.reg] at this ⊢
      omega
    · exact congrArg Subtype.val ((he _ _).trans (congrArg _ (Open.cast_reg _ _)))

end Bundle.DensePres

/-! ### Presentations of towers -/

variable {C : Type} [Category.{0} C]

/-- **A presentation of an FCT labelled tower by a dense tower**, by recursion on the height:
at height one a dense presentation of the bundle, and at height `n + 2` a shape of the first
bundle over `Z.toO` with a presentation of the upper tower by `Z.unfold`. -/
def TPres : (n : ℕ) → {B F : PartOrd.{u}} → STower B (n + 1) F → (F ⥤ C) → {G : Graph} →
    (Fin G.n ≃ B) → (Z : ZBundle G ((catLevel C).iter n)) → Z.OK → Type u
  | 0, _, _, .snoc .base p, L, _, pt, Z, hZ => p.DensePres L pt Z hZ.typed
  | n + 1, _, _, T, L, _, pt, Z, hZ =>
    Σ S : T.uncons.2.1.Shape (Z.toO hZ.typed) pt,
      TPres n T.uncons.2.2 L S.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ)

namespace TPres

variable {B F : PartOrd.{u}} {G : Graph} {pt : Fin G.n ≃ B}

lemma zero_eq {E : PartOrd.{u}} (p : Bundle B E) (L : E ⥤ C)
    (Z : ZBundle G ((catLevel C).iter 0)) (hZ : Z.OK) :
    TPres 0 (.snoc .base p) L pt Z hZ = p.DensePres L pt Z hZ.typed := rfl

lemma succ_eq (n : ℕ) (T : STower B (n + 2) F) (L : F ⥤ C)
    (Z : ZBundle G ((catLevel C).iter (n + 1))) (hZ : Z.OK) :
    TPres (n + 1) T L pt Z hZ = Σ S : T.uncons.2.1.Shape (Z.toO hZ.typed) pt,
      TPres n T.uncons.2.2 L S.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ) := rfl

variable {n : ℕ} {T : STower B (n + 2) F} {L : F ⥤ C} {Z : ZBundle G ((catLevel C).iter (n + 1))}
  {hZ : Z.OK}

/-- The shape of the first bundle. -/
def shape (P : TPres (n + 1) T L pt Z hZ) : T.uncons.2.1.Shape (Z.toO hZ.typed) pt := P.1

/-- The presentation of the upper tower by the unfolding. -/
def upper (P : TPres (n + 1) T L pt Z hZ) :
    TPres n T.uncons.2.2 L P.shape.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ) := P.2

end TPres

section HeightOne

open scoped IterDec

variable [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor] {B : PartOrd.{u}}
  {E : Type u} [PartialOrder E] {p : Bundle B E} {L : E ⥤ C} {G : Graph} {pt : Fin G.n ≃ B}
  {Z : ZBundle G ((catLevel C).iter 0)} {hZ : Z.OK}

/-- At height one a tower presentation is the presentation of `FCT.Truss.DenseTowerComparison`,
so the order isomorphism `LSTower.Out.orderIso` and `LSTower.Out.isTop_iff_eq_N` apply. -/
noncomputable def TPres.toZPres (P : TPres 0 (LSTower.one p L).tower L pt Z hZ) :
    p.ZPresentation L Z hZ :=
  Bundle.DensePres.toZPres hZ P

end HeightOne

/-- **A presentation determines the dense tower**: two dense towers presenting the same labelled
tower along the same vertex bijection are equal. -/
theorem TPres.eq : ∀ (n : ℕ) {B F : PartOrd.{u}} (T : STower B (n + 1) F) (L : F ⥤ C)
    {G : Graph} (pt : Fin G.n ≃ B) (Z Z' : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK)
    (hZ' : Z'.OK), TPres n T L pt Z hZ → TPres n T L pt Z' hZ' → Z = Z'
  | 0, _, _, T, L, _, pt, Z, Z', hZ, hZ', P, P' => by
    cases T with | snoc T₀ p =>
    cases T₀
    exact Bundle.DensePres.eq hZ hZ' P P'
  | n + 1, B, _, T, L, _, pt, Z, Z', hZ, hZ', P, P' => by
    have key : ∀ (O O' : OBundle) (_ : O = O') (pt₁ : Fin O.n ≃ B) (pt₂ : Fin O'.n ≃ B)
        (_ : HEq pt₁ pt₂) (S : T.uncons.2.1.Shape O pt₁) (S' : T.uncons.2.1.Shape O' pt₂)
        (U : ZBundle O.total ((catLevel C).iter n)) (U' : ZBundle O'.total ((catLevel C).iter n))
        (hU : U.OK) (hU' : U'.OK),
        TPres n T.uncons.2.2 L S.totEquiv U hU → TPres n T.uncons.2.2 L S'.totEquiv U' hU' →
        HEq (fold O U) (fold O' U') := by
      rintro O _ rfl pt₁ pt₂ hpt S S' U U' hU hU' Q Q'
      obtain rfl : pt₁ = pt₂ := eq_of_heq hpt
      obtain rfl : S = S' := Subsingleton.elim _ _
      rw [TPres.eq n _ L _ U U' hU hU' Q Q']
    have := key _ _ (P.shape.toO_eq P'.shape) pt pt HEq.rfl P.shape P'.shape _ _ _ _ P.upper
      P'.upper
    exact eq_of_heq ((heq_of_eq (fold_unfold hZ).symm).trans (this.trans (heq_of_eq (fold_unfold hZ'))))

end FCT.Truss
