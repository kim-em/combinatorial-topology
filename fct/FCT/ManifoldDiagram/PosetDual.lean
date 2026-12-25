module

public import FCT.ManifoldDiagram.DegeneracyNormal
public import FCT.ManifoldDiagram.CompactInvariance

/-!
# Poset-labelled duals and stratified truss closures (MD arXiv:2208.13758, §2.4)

MD Defn. 2.4.1 dualises a stratified truss `(T, f)` to `(T†, fᵒᵖ)`, with `fᵒᵖ : T_nᵒᵖ → Entr(f)ᵒᵖ`.
`LSTower.dual` (`FCT.ManifoldDiagram.CellDiagram`) labels the dual in the opposite category
`Cᵒᵖ`, which carries no partial order.  Combinatorial manifold diagrams (`IsCombMDiag`) are
defined for labels in a partial order, so this file reads the dual with labels in the order dual
`Pᵒᵈ` and transfers the structure needed for MD Obs. 2.4.12.

* `LSTower.dualP A`: the dual tower `A.tower.dual` labelled by `toDual ∘ A.label ∘ ofDual`
  (MD Defn. 2.4.1 for poset labels); `LSTower.undualP` reads a tower over `Bᵒᵈ` labelled in `Pᵒᵈ`
  over `B` with labels in `P`.  The conversions between coarsenings and degeneracies of
  `DegeneracyNormal` carry over (`Degeneracy.dualP`, `Coarsening.undualDegP`, ...), as do the
  isomorphisms `A ≅ (A†)` read back over `B` and `E ≅ (E read over B)†`.
* **`LSTower.isDNormal_iff_isNormal_dualP`**, **`isNormal_iff_isDNormal_dualP`**: degeneracy
  normality of `A` is normality of `A†`, and conversely.  `isTop_dualP_dnf`: `DNF(A)†` is a normal
  form of `A†`.
* **`LSTower.isStrat_dualP_iff`**: `A†` is stratified iff `A` is (`IsCQuot.dual`: the dual of a
  connected-quotient map is one).
* **`LSTower.ccs_dualP`**: component splitting commutes with duality, up to the order isomorphism
  `Comp.dualIso : Comp gᵒᵈ ≃o (Comp g)ᵒᵈ` of strata.
* `LSTower.stratClosure A x`: **the stratified truss closure** `(T^{≥x}, f^{≥x})` of MD Term. 2.4.6,
  the component splitting of the labels restricted to the upper closure of `x`, built as the
  local brace of `x` in the dual read back over the upper closure `Set.Ici` of its base point.
  `stratClosure_tower`: its tower is the face block `STower.faceBlock` (DD Constr 2.230);
  `stratClosureTopIso`: its cells are `Set.Ici x`; `lbl_stratClosure_label`: its labels are those
  of `A`.  `STower.dual_eq_undual`: on towers over `Bᵒᵈ`, dualising and undualising agree.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OrderDual

universe u u₁ u₂

/-! ### Connected-quotient maps under duality -/

section CQuot

variable {α : Type*} {β : Type*} [PartialOrder α] [PartialOrder β]

lemma zigStep_dual_iff (s : Set α) (a b : αᵒᵈ) :
    ZigStep (α := αᵒᵈ) s a b ↔ ZigStep s (ofDual a) (ofDual b) :=
  and_congr Iff.rfl (and_congr Iff.rfl Or.comm)

lemma reflTransGen_zigStep_dual_iff (s : Set α) (a b : αᵒᵈ) :
    Relation.ReflTransGen (ZigStep (α := αᵒᵈ) s) a b ↔
      Relation.ReflTransGen (ZigStep s) (ofDual a) (ofDual b) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift ofDual (fun x y h => (zigStep_dual_iff s x y).1 h) _ _ h
  · intro h
    exact Relation.ReflTransGen.lift toDual (fun x y h => (zigStep_dual_iff s _ _).2 h) _ _ h

/-- **The dual of a connected-quotient map is a connected-quotient map**: complements exchange
lower and upper sets, and zigzags do not see the direction of the order. -/
theorem IsCQuot.dual {f : α → β} (h : IsCQuot f) :
    IsCQuot (fun a : αᵒᵈ => toDual (f (ofDual a))) where
  monotone _ _ hab := h.monotone hab
  surjective b := by
    obtain ⟨a, ha⟩ := h.surjective (ofDual b)
    exact ⟨toDual a, congrArg toDual ha⟩
  isLowerSet_of_preimage s hs := by
    have hup : IsUpperSet (f ⁻¹' (ofDual ⁻¹' s)) := fun a b hab ha => hs hab ha
    have hlow : IsLowerSet (f ⁻¹' (ofDual ⁻¹' s)ᶜ) := by
      rw [Set.preimage_compl]; exact hup.compl
    have := (h.isLowerSet_of_preimage _ hlow).compl
    rw [compl_compl] at this
    exact fun a b hab ha => this hab ha
  conn b := by
    obtain ⟨⟨a, ha⟩, hc⟩ := h.conn (ofDual b)
    refine ⟨⟨toDual a, congrArg toDual ha⟩, fun x hx y hy => ?_⟩
    exact (reflTransGen_zigStep_dual_iff _ x y).2 (hc _ (congrArg ofDual hx) _ (congrArg ofDual hy))

/-- **A map whose dual is a connected-quotient map is one.** -/
theorem IsCQuot.of_dual {f : α → β} (h : IsCQuot (fun a : αᵒᵈ => toDual (f (ofDual a)))) :
    IsCQuot f :=
  h.dual

end CQuot

/-! ### Strata of the dual labelling -/

namespace Comp

variable {X : PartOrd.{u}} {β : Type u₁} [PartialOrder β]

lemma sameComp_dual_iff {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) (a b : PartOrd.of Xᵒᵈ) :
    SameComp g' a b ↔ SameComp g (@ofDual X a) (@ofDual X b) := by
  have hs : {c : PartOrd.of Xᵒᵈ | g' c = g' a} = {c : X | g c = g (@ofDual X a)} := by
    ext c
    change g' c = g' a ↔ g c = g (@ofDual X a)
    rw [hg, hg]
    exact toDual.injective.eq_iff
  unfold SameComp
  rw [hs]
  exact reflTransGen_zigStep_dual_iff (α := X) _ a b

/-- The stratum map of the dual labelling, read in the dual of the strata. -/
def dualFun {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) (q : Comp g') : (Comp g)ᵒᵈ :=
  Quotient.lift (fun a => toDual (mk g (@ofDual X a)))
    (fun a b h => congrArg toDual (mk_eq_mk_iff.2 ((sameComp_dual_iff hg a b).1 h))) q

/-- The inverse of `dualFun`, read on the strata. -/
def undualFun' {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) (q : Comp g) : Comp g' :=
  Quotient.lift (fun a => mk g' (@toDual X a))
    (fun a b h => mk_eq_mk_iff.2 ((sameComp_dual_iff hg (@toDual X a) (@toDual X b)).2 h)) q

/-- The inverse of `dualFun`. -/
def undualFun {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) (q : (Comp g)ᵒᵈ) : Comp g' :=
  undualFun' hg (ofDual q)

lemma dualFun_mono {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) : Monotone (dualFun hg) := by
  intro q q' h
  induction h with
  | refl => exact le_rfl
  | @tail r r' _ hst ih =>
    obtain ⟨a, a', rfl, rfl, haa⟩ := hst
    refine le_trans ih (show dualFun hg (mk g' a) ≤ dualFun hg (mk g' a') from ?_)
    exact (mk g).monotone (show @ofDual X a' ≤ @ofDual X a from haa)

lemma undualFun'_anti {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) {q q' : Comp g} (h : q ≤ q') :
    undualFun' hg q' ≤ undualFun' hg q := by
  induction h with
  | refl => exact le_rfl
  | @tail r r' _ hst ih =>
    obtain ⟨a, a', rfl, rfl, haa⟩ := hst
    refine le_trans ?_ ih
    exact (mk g').monotone (show @toDual X a' ≤ @toDual X a from haa)

lemma undualFun_mono {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) : Monotone (undualFun hg) :=
  fun _ _ h => undualFun'_anti hg h

/-- **The strata of the dual labelling are the dual of the strata.** -/
def dualIso {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) : Comp g' ≃o (Comp g)ᵒᵈ :=
  OrderIso.ofHomInv ⟨dualFun hg, dualFun_mono hg⟩ ⟨undualFun hg, undualFun_mono hg⟩
    (OrderHom.ext _ _ (funext fun q => by
      obtain ⟨a, ha⟩ := (mk_surjective (g := g)) (ofDual q)
      rw [show q = toDual (mk g a) from congrArg toDual ha.symm]
      rfl))
    (OrderHom.ext _ _ (funext fun q => by
      obtain ⟨a, rfl⟩ := (mk_surjective (g := g')) q
      rfl))

lemma dualIso_mk {g : X →o β} {g' : PartOrd.of Xᵒᵈ →o βᵒᵈ}
    (hg : ∀ a, g' a = toDual (g (@ofDual X a))) (a : PartOrd.of Xᵒᵈ) :
    dualIso hg (mk g' a) = toDual (mk g (@ofDual X a)) := rfl

end Comp

/-! ### Dualising and undualising towers over a dual base -/

namespace STower

variable {B : PartOrd.{u}}

/-- **On towers over `Bᵒᵈ`, dualising and undualising agree** (the base `Bᵒᵈᵒᵈ` is `B` by
definition). -/
theorem dual_eq_undual : {n : ℕ} → {F : PartOrd.{u}} → (T : STower (PartOrd.of Bᵒᵈ) n F) →
    T.dual = T.undual
  | _, _, base => rfl
  | _, _, snoc T p => by
    unfold dual undual
    rw [dual_eq_undual T]
    rfl

/-- **Undualising swaps singular and regular at every level.** -/
theorem dimSig_undual {n : ℕ} {F : PartOrd.{u}} (T : STower (PartOrd.of Bᵒᵈ) n F) (e : Fᵒᵈ) :
    T.undual.dimSig e = fun i => 1 - T.dimSig (ofDual e) i := by
  induction T with
  | base => funext i; exact i.elim0
  | snoc T p ih =>
    funext i
    change Fin.snoc (α := fun _ => Fin 2) (T.undual.dimSig (p.dual.proj e)) (p.dual.dim e) i =
      1 - Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj (ofDual e))) (p.dim (ofDual e)) i
    rw [ih]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Bundle.dual_dim]
    · simp only [Fin.snoc_castSucc]
      rfl

theorem isFibClosed_undual_iff {n : ℕ} {F : PartOrd.{u}} (T : STower (PartOrd.of Bᵒᵈ) n F) :
    T.undual.IsFibClosed ↔ T.IsFibOpen := by
  induction T with
  | base => exact Iff.rfl
  | snoc T p ih =>
    change T.undual.IsFibClosed ∧ (∀ x, (p.dual.fibre x).IsClosed) ↔
      T.IsFibOpen ∧ ∀ x, (p.fibre x).IsOpen
    refine and_congr ih ⟨fun h x => ?_, fun h x => ?_⟩
    · exact (p.dual_fibre_isClosed_iff (toDual x)).1 (h _)
    · exact (p.dual_fibre_isClosed_iff x).2 (h _)

end STower

/-! ### Poset-labelled duals -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- The dual of a poset labelling: `toDual ∘ L ∘ ofDual`. -/
def dualLabel {X : PartOrd.{u}} (L : X ⥤ P) : PartOrd.of Xᵒᵈ ⥤ Pᵒᵈ :=
  (show Monotone fun a : PartOrd.of Xᵒᵈ => toDual (L.obj (@ofDual X a)) from
    fun a a' h => (L.map (homOfLE (show @ofDual X a' ≤ @ofDual X a from h))).le).functor

/-- A labelling in `Pᵒᵈ`, read on the order dual in `P`. -/
def undualLabel {X : PartOrd.{u}} (L : X ⥤ Pᵒᵈ) : PartOrd.of Xᵒᵈ ⥤ P :=
  (show Monotone fun a : PartOrd.of Xᵒᵈ => ofDual (L.obj (@ofDual X a)) from
    fun a a' h => (L.map (homOfLE (show @ofDual X a' ≤ @ofDual X a from h))).le).functor

@[simp] lemma dualLabel_obj {X : PartOrd.{u}} (L : X ⥤ P) (a : PartOrd.of Xᵒᵈ) :
    (dualLabel L).obj a = toDual (L.obj (@ofDual X a)) := rfl

@[simp] lemma undualLabel_obj {X : PartOrd.{u}} (L : X ⥤ Pᵒᵈ) (a : PartOrd.of Xᵒᵈ) :
    (undualLabel L).obj a = ofDual (L.obj (@ofDual X a)) := rfl

lemma dualLabel_undualLabel (K : PartOrd.of Bᵒᵈ ⥤ Pᵒᵈ) :
    dualLabel (X := B) (undualLabel K) = K :=
  StratCoarsening.functor_ext fun _ => rfl

/-- **The dual of a poset-labelled tower** (MD Defn. 2.4.1, `(T, f)† = (T†, fᵒᵖ)`), labelled in
the order dual `Pᵒᵈ`. -/
def dualP (A : LSTower B n P) : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ :=
  ⟨PartOrd.of A.topᵒᵈ, A.tower.dual, dualLabel A.label⟩

/-- **A tower over `Bᵒᵈ` labelled in `Pᵒᵈ`, read over `B` with labels in `P`.** -/
def undualP (E : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ) : LSTower B n P :=
  ⟨PartOrd.of E.topᵒᵈ, E.tower.undual, undualLabel E.label⟩

@[simp] lemma dualP_label_obj (A : LSTower B n P) (e : A.dualP.top) :
    A.dualP.label.obj e = toDual (A.label.obj (@ofDual A.top e)) := rfl

lemma dualP_tower (A : LSTower B n P) : A.dualP.tower = A.tower.dual := rfl

/-- A cell of `A`, as a cell of `A†`. -/
def toDualP (A : LSTower B n P) (x : A.top) : A.dualP.top := @toDual A.top x

/-- The label equation of a degeneracy on objects. -/
lemma Degeneracy.label_obj {C : Type*} [Category C] {A D : LSTower B n C} (d : Degeneracy A D)
    (e : A.top) : D.label.obj (d.toFun e) = A.label.obj e :=
  Functor.congr_obj d.label e

/-- Degeneracies in both directions are inverse isomorphisms. -/
lemma Degeneracy.isIso_of_degeneracy {C : Type*} [Category C] {A D : LSTower B n C}
    (c : Degeneracy A D) (d : Degeneracy D A) : c.IsIso :=
  Degeneracy.isIso_of_comp_eq_id (d := d) (Degeneracy.eq_id _)

section Conversions

variable {A D : LSTower B n P} {E : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ}

/-- The dual of a labelled degeneracy is a labelled coarsening. -/
def Degeneracy.dualP (d : Degeneracy A D) : Coarsening A.dualP D.dualP where
  toFun := Tower.dualMap d.toFun
  isCoarsening := (STower.isDegeneracy_iff_isCoarsening_dual _ _ _).1 d.isDegeneracy
  label := StratCoarsening.functor_ext fun e => congrArg toDual (d.label_obj (ofDual e))

/-- The dual of a labelled coarsening is a labelled degeneracy. -/
def Coarsening.dualDegP (c : Coarsening A D) : Degeneracy A.dualP D.dualP where
  toFun := Tower.dualMap c.toFun
  isDegeneracy := (STower.isCoarsening_iff_isDegeneracy_dual _ _ _).1 c.isCoarsening
  label := StratCoarsening.functor_ext fun e => congrArg toDual (label_obj_eq c (ofDual e))

/-- A labelled coarsening between duals comes from a labelled degeneracy. -/
def Degeneracy.ofDualCrsP (c : Coarsening A.dualP D.dualP) : Degeneracy A D where
  toFun := STower.undualMap c.toFun
  isDegeneracy := (STower.isDegeneracy_iff_isCoarsening_dual _ _ _).2 c.isCoarsening
  label := StratCoarsening.functor_ext fun e => congrArg ofDual (label_obj_eq c (toDual e))

/-- A labelled degeneracy between duals comes from a labelled coarsening. -/
def Coarsening.ofDualDegP (c : Degeneracy A.dualP D.dualP) : Coarsening A D where
  toFun := STower.undualMap c.toFun
  isCoarsening := (STower.isCoarsening_iff_isDegeneracy_dual _ _ _).2 c.isDegeneracy
  label := StratCoarsening.functor_ext fun e => congrArg ofDual (c.label_obj (toDual e))

/-- A coarsening out of `A†` is a degeneracy out of `A`. -/
def Coarsening.undualDegP (c : Coarsening A.dualP E) : Degeneracy A E.undualP where
  toFun := STower.flipMap c.toFun
  isDegeneracy := (STower.isCoarsening_dual_iff_isDegeneracy_undual _ _ _).1 c.isCoarsening
  label := StratCoarsening.functor_ext fun e => congrArg ofDual (label_obj_eq c (toDual e))

/-- A degeneracy out of `A†` is a coarsening out of `A`. -/
def Degeneracy.undualCrsP (c : Degeneracy A.dualP E) : Coarsening A E.undualP where
  toFun := STower.flipMap c.toFun
  isCoarsening := (STower.isDegeneracy_dual_iff_isCoarsening_undual _ _ _).1 c.isDegeneracy
  label := StratCoarsening.functor_ext fun e => congrArg ofDual (c.label_obj (toDual e))

/-- A degeneracy into `A` is a coarsening into `A†`. -/
def Degeneracy.toCrsDualP (c : Degeneracy E.undualP A) : Coarsening E A.dualP where
  toFun := STower.flipMap c.toFun
  isCoarsening := (STower.isCoarsening_dual_iff_isDegeneracy_undual' _ _ _).2 c.isDegeneracy
  label := StratCoarsening.functor_ext fun e => congrArg toDual (c.label_obj (toDual e))

/-- A coarsening into `A` is a degeneracy into `A†`. -/
def Coarsening.toDegDualP (c : Coarsening E.undualP A) : Degeneracy E A.dualP where
  toFun := STower.flipMap c.toFun
  isDegeneracy := (STower.isDegeneracy_dual_iff_isCoarsening_undual' _ _ _).2 c.isCoarsening
  label := StratCoarsening.functor_ext fun e => congrArg toDual (label_obj_eq c (toDual e))

/-- A coarsening into `A†` is a degeneracy out of the reading of its source over `B`. -/
def Coarsening.unToDegP (c : Coarsening E A.dualP) : Degeneracy E.undualP A where
  toFun := STower.unflipMap c.toFun
  isDegeneracy := (STower.isCoarsening_dual_iff_isDegeneracy_undual' _ _ _).1 c.isCoarsening
  label := StratCoarsening.functor_ext fun e => congrArg ofDual (label_obj_eq c (ofDual e))

end Conversions

/-! ### Dualising and undualising are inverse -/

/-- A tower over `Bᵒᵈ` coarsens to the dual of its reading over `B`. -/
def toUndualDualP (E : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ) : Coarsening E E.undualP.dualP where
  toFun := STower.flipMap OrderHom.id
  isCoarsening := (STower.isCoarsening_dual_iff_isDegeneracy_undual' _ _ _).2
    (STower.IsDegeneracy.id E.tower.undual)
  label := StratCoarsening.functor_ext fun _ => rfl

/-- The dual of the reading over `B` coarsens back to the tower over `Bᵒᵈ`. -/
def ofUndualDualP (E : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ) : Coarsening E.undualP.dualP E where
  toFun := STower.unflipMap OrderHom.id
  isCoarsening := (STower.isCoarsening_dual_iff_isDegeneracy_undual _ _ _).2
    (STower.IsDegeneracy.id E.tower.undual)
  label := StratCoarsening.functor_ext fun _ => rfl

/-- **A tower over `Bᵒᵈ` and the dual of its reading over `B` are isomorphic.** -/
theorem toUndualDualP_isIso (E : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ) : E.toUndualDualP.IsIso :=
  ⟨E.ofUndualDualP, Coarsening.ext fun _ => rfl, Coarsening.ext fun _ => rfl⟩

theorem ofUndualDualP_isIso (E : LSTower (PartOrd.of Bᵒᵈ) n Pᵒᵈ) : E.ofUndualDualP.IsIso :=
  ⟨E.toUndualDualP, Coarsening.ext fun _ => rfl, Coarsening.ext fun _ => rfl⟩

/-- `A` coarsens to `A†` read back over `B`. -/
def toDualUndualP (A : LSTower B n P) : Coarsening A A.dualP.undualP where
  toFun := STower.flipMap OrderHom.id
  isCoarsening := (STower.isDegeneracy_dual_iff_isCoarsening_undual _ _ _).1
    (STower.IsDegeneracy.id A.tower.dual)
  label := StratCoarsening.functor_ext fun _ => rfl

/-- `A†` read back over `B` coarsens to `A`. -/
def ofDualUndualP (A : LSTower B n P) : Coarsening A.dualP.undualP A where
  toFun := STower.unflipMap OrderHom.id
  isCoarsening := (STower.isDegeneracy_dual_iff_isCoarsening_undual' _ _ _).1
    (STower.IsDegeneracy.id A.tower.dual)
  label := StratCoarsening.functor_ext fun _ => rfl

/-- **`A` and `A†` read back over `B` are isomorphic.** -/
theorem toDualUndualP_isIso (A : LSTower B n P) : A.toDualUndualP.IsIso :=
  ⟨A.ofDualUndualP, Coarsening.ext fun _ => rfl, Coarsening.ext fun _ => rfl⟩

/-! ### Normality under duality -/

/-- **A poset-labelled tower is degeneracy-normal iff its dual is normal.** -/
theorem isDNormal_iff_isNormal_dualP (A : LSTower B n P) : A.IsDNormal ↔ A.dualP.IsNormal := by
  constructor
  · intro hA R
    obtain ⟨k, hk⟩ := hA ⟨R.tgt.undualP, R.map.undualDegP⟩
    refine ⟨k.toCrsDualP, Coarsening.ext fun e => ?_⟩
    have := congrArg (fun m : Degeneracy A A => m.toFun (ofDual e)) hk
    exact congrArg toDual this
  · intro hA R
    obtain ⟨h, hh⟩ := hA ⟨R.tgt.dualP, R.map.dualP⟩
    refine ⟨Degeneracy.ofDualCrsP h, Degeneracy.ext fun e => ?_⟩
    have := congrArg (fun m : Coarsening A.dualP A.dualP => m.toFun (toDual e)) hh
    exact congrArg ofDual this

/-- **A poset-labelled tower is normal iff its dual is degeneracy-normal.** -/
theorem isNormal_iff_isDNormal_dualP (A : LSTower B n P) : A.IsNormal ↔ A.dualP.IsDNormal := by
  constructor
  · intro hA R
    obtain ⟨k, hk⟩ := hA ⟨R.tgt.undualP, R.map.undualCrsP⟩
    refine ⟨k.toDegDualP, Degeneracy.ext fun e => ?_⟩
    have := congrArg (fun m : Coarsening A A => m.toFun (ofDual e)) hk
    exact congrArg toDual this
  · intro hA R
    obtain ⟨h, hh⟩ := hA ⟨R.tgt.dualP, R.map.dualDegP⟩
    refine ⟨Coarsening.ofDualDegP h, Coarsening.ext fun e => ?_⟩
    have := congrArg (fun m : Degeneracy A.dualP A.dualP => m.toFun (toDual e)) hh
    exact congrArg ofDual this

/-- **`DNF(A)†` is a normal form of `A†`.** -/
theorem isTop_dualP_dnf (A : LSTower B n P) :
    IsTop (⟨A.dnf.tgt.dualP, A.dnf.map.dualP⟩ : Out A.dualP) :=
  (isTop_iff_isNormal_tgt _).2
    ((isDNormal_iff_isNormal_dualP _).1 (isDNormal_tgt_of_isTopD A.isTopD_dnf))

/-- **`NF(A)†` is a degeneracy normal form of `A†`.** -/
theorem isTopD_dualP_nf (A : LSTower B n P) :
    IsTop (⟨A.nf.tgt.dualP, A.nf.map.dualDegP⟩ : DOut A.dualP) :=
  (isTopD_iff_isDNormal_tgt _).2
    ((isNormal_iff_isDNormal_dualP _).1 (isNormal_tgt_of_isTop A.isTop_nf))

/-! ### Stratifications under duality -/

/-- **The dual of a stratified tower is stratified**, and conversely. -/
theorem isStrat_dualP_iff (A : LSTower B n P) : A.dualP.IsStrat ↔ A.IsStrat :=
  ⟨fun h => IsCQuot.of_dual h, fun h => by
    have h' := IsCQuot.dual (α := A.top) (β := P) h
    exact h'⟩

/-- Fibrewise openness of the dual is fibrewise closedness. -/
theorem isFibOpen_dualP_iff (A : LSTower B n P) : A.dualP.tower.IsFibOpen ↔ A.tower.IsFibClosed :=
  STower.isFibOpen_dual_iff A.tower

/-! ### Component splitting commutes with duality -/

lemma dualP_labelHom (L : LSTower B n Q) (a : L.dualP.top) :
    L.dualP.labelHom a = toDual (L.labelHom (ofDual a)) := rfl

/-- The strata of the dual labelling, as the dual of the strata. -/
def compDualIso (L : LSTower B n Q) : Comp L.dualP.labelHom ≃o (Comp L.labelHom)ᵒᵈ :=
  Comp.dualIso (L.dualP_labelHom)

/-- **Component splitting commutes with duality**: the dual of the component splitting is the
component splitting of the dual, relabelled along the identification of strata. -/
theorem ccs_dualP (L : LSTower B n Q) :
    L.ccs.dualP = L.dualP.ccs.relabel L.compDualIso.toHom' := by
  change LSTower.mk _ _ _ = LSTower.mk _ _ _
  congr 1

/-! ### Stratified truss closures -/

/-- The local brace of `x` in the dual, over the dual of the upper closure of its base point. -/
def dualBrace (A : LSTower B n P) (x : A.top) :
    LSTower (PartOrd.of (PartOrd.of (Set.Ici (A.tower.proj x)))ᵒᵈ) n Pᵒᵈ :=
  A.dualP.localBraceOver (A.toDualP x) (toDual (A.tower.proj x)) (A.tower.proj_dual x)

/-- The restriction of the labels of `A` to the upper closure `T^{≥x}`, over the upper closure of
the base point of `x`. -/
def faceClosure (A : LSTower B n P) (x : A.top) :
    LSTower (PartOrd.of (Set.Ici (A.tower.proj x))) n P :=
  (A.dualBrace x).undualP

/-- **The stratified truss closure** `(T^{≥x}, f^{≥x})` (MD Term. 2.4.6): the component splitting
of the labels restricted to the upper closure of `x`.  It is dual to the stratified
neighbourhood `stratNbhd` (MD Defn. 2.2.2). -/
def stratClosure (A : LSTower B n P) (x : A.top) :=
  (A.faceClosure x).ccs

/-- **The tower of the stratified truss closure is the face block** `T^{≥x}` (DD Constr 2.230). -/
theorem stratClosure_tower (A : LSTower B n P) (x : A.top) :
    (A.stratClosure x).tower = A.tower.faceBlock x :=
  (STower.dual_eq_undual (A.dualBrace x).tower).symm

/-- The cells of the stratified truss closure are the cells above `x`. -/
def stratClosureTopIso (A : LSTower B n P) (x : A.top) : (A.stratClosure x).top ≃o Set.Ici x :=
  STower.faceBlockTopIso x

/-- **The labels of the stratified truss closure are those of `A`.** -/
theorem lbl_stratClosure_label (A : LSTower B n P) (x : A.top) (e : (A.stratClosure x).top) :
    Comp.lbl _ ((A.stratClosure x).label.obj e) = A.label.obj (A.stratClosureTopIso x e).1 :=
  rfl

end LSTower

end FCT.Truss
