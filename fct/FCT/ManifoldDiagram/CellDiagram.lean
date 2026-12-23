module

public import FCT.ManifoldDiagram.Basic
public import FCT.Realization.TowerDuality
public import FCT.Truss.LabelledDuality
public import FCT.Geometry.Completion

/-!
# Duals of stratified trusses and cell diagrams (MD arXiv:2208.13758, §2.4)

MD Defn. 2.4.1 dualises stratified trusses, `(T, f)† = (T†, fᵒᵖ)`, and §2.4 uses the duality to
define cell diagrams.

* On the dual tower `STower.dual T` (`FCT.Geometry.Blocks`; MD Defn. 1.4.5, levelwise MD
  Defn. 1.2.41): **`STower.dimSig_dual`**, the dual swaps singular and regular at every level;
  **`isFibOpen_dual_iff`**, **`isFibClosed_dual_iff`**: it exchanges fibrewise open and fibrewise
  closed towers.  The stratified truss closure `T^{≥x}` of MD Term. 2.4.6 is `STower.faceBlock`.
* `LSTower.dual A` (MD Defn. 2.4.1): the dual labelled tower, labelled by `Aᵒᵈ ⥤ Cᵒᵖ`.
* `Bundle.HomOver.IsDegeneracy`, `STower.IsDegeneracy`: fibrewise *singular* surjections, the dual
  notion of a coarsening (a fibrewise regular surjection; MD Eg. 1.2.40).
  **`isCoarsening_iff_isDegeneracy_dual`**, **`isDegeneracy_iff_isCoarsening_dual`**: duality
  exchanges coarsenings and degeneracies of towers.
* **Normalisation does not commute with duality.**  MD §2.4 (before Term. 2.4.6) bases its
  combinatorial cell diagrams on `NF((T, g)†) = NF(T, g)†`.
  **`LSTower.dimSig_eq_one_of_coarsening_nf_dual`**: if the labels lie in a thin category and factor
  through the base, a coarsening `NF(A†) → NF(A)†` exists only if every cell of `A` is regular at
  every level.  **`LSTower.not_nf_dual_rsrConst`**: for the unstratified open interval `r s r` there
  is no coarsening `NF(T†) → NF(T)†`, let alone an isomorphism.  The dual of a coarsening is a
  degeneracy, so the two sides are normalised over different classes of maps.  The same holds for
  MD's endpoint-preserving coarsenings (MD Alt. Defn. 1.3.41), under which `NF(T†) = T† = s r s`.
* `LSTower.IsClosedFacet` (MD Term. 2.4.7): a fibrewise closed tower with a bottom cell, regular
  at every level, that is its own stratum.  **`isClosedFacet_dual_iff`**,
  **`isStratOpenCone_dual_iff`**: closed facets are exactly the duals of stratified open cones
  (MD Defn. 2.2.4, 2.2.5), as MD Term. 2.4.7 states.  **`STower.dimSig_dual_unit`**: every cell of
  the dual of the open cube truss `O𝕋ⁿ` is singular at every level, so it is the closed truss
  point `C𝕋ⁿ` (MD Term. 2.4.8).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OrderDual

universe u u₁ v₁

/-! ### Duals of snoc towers -/

namespace STower

variable {B : PartOrd.{u}}

private lemma one_sub_one_sub (i : Fin 2) : 1 - (1 - i) = i := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> rfl

/-- **The dual swaps singular and regular at every level.** -/
@[simp] theorem dimSig_dual {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (e : Fᵒᵈ) :
    T.dual.dimSig e = fun i => 1 - T.dimSig (ofDual e) i := by
  induction T with
  | base => funext i; exact i.elim0
  | snoc T p ih =>
    funext i
    change Fin.snoc (α := fun _ => Fin 2) (T.dual.dimSig (p.dual.proj e)) (p.dual.dim e) i =
      1 - Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj (ofDual e))) (p.dim (ofDual e)) i
    rw [ih]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Bundle.dual_dim]
    · simp only [Fin.snoc_castSucc]
      rfl

/-- **The dual of a fibrewise closed tower is fibrewise open**, and conversely. -/
theorem isFibOpen_dual_iff {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.dual.IsFibOpen ↔ T.IsFibClosed := by
  induction T with
  | base => exact Iff.rfl
  | snoc T p ih =>
    change T.dual.IsFibOpen ∧ (∀ x, (p.dual.fibre x).IsOpen) ↔
      T.IsFibClosed ∧ ∀ x, (p.fibre x).IsClosed
    refine and_congr ih ⟨fun h x => ?_, fun h x => ?_⟩
    · exact (p.dual_fibre_isOpen_iff (toDual x)).1 (h _)
    · exact (p.dual_fibre_isOpen_iff x).2 (h _)

/-- **The dual of a fibrewise open tower is fibrewise closed**, and conversely. -/
theorem isFibClosed_dual_iff {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.dual.IsFibClosed ↔ T.IsFibOpen := by
  induction T with
  | base => exact Iff.rfl
  | snoc T p ih =>
    change T.dual.IsFibClosed ∧ (∀ x, (p.dual.fibre x).IsClosed) ↔
      T.IsFibOpen ∧ ∀ x, (p.fibre x).IsOpen
    refine and_congr ih ⟨fun h x => ?_, fun h x => ?_⟩
    · exact (p.dual_fibre_isClosed_iff (toDual x)).1 (h _)
    · exact (p.dual_fibre_isClosed_iff x).2 (h _)

end STower

/-! ### Degeneracies, the duals of coarsenings -/

namespace Bundle

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

private lemma fin2_one_sub_eq_zero_iff (i : Fin 2) : 1 - i = 0 ↔ i = 1 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

private lemma fin2_one_sub_eq_one_iff (i : Fin 2) : 1 - i = 1 ↔ i = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

/-- Dimensions in the fibres of the dual bundle. -/
lemma dual_fibre_dim (p : Bundle E F) (x : Eᵒᵈ) (s : {e : Fᵒᵈ // p.dual.proj e = x}) :
    (p.dual.fibre x).dim s = 1 - (p.fibre (ofDual x)).dim ⟨ofDual s.1, s.2⟩ := by
  rw [← Bundle.dim_val, ← Bundle.dim_val]
  rfl

namespace HomOver

/-- A map of bundles over a base map is a **degeneracy** if every fibre restriction is a
singular surjection (the dual of a coarsening, MD Eg. 1.2.40). -/
def IsDegeneracy (c : HomOver p p' a) : Prop :=
  ∀ x, (c.fib x).IsSingular ∧ Function.Surjective (c.fib x).toFun

/-- Surjectivity of fibre maps is unchanged by duality. -/
lemma surjective_dual_fib_iff (c : HomOver p p' a) (x : Eᵒᵈ) :
    Function.Surjective (c.dual.fib x).toFun ↔ Function.Surjective (c.fib (ofDual x)).toFun := by
  constructor
  · intro h t
    obtain ⟨s, hs⟩ := h ⟨toDual t.1, t.2⟩
    refine ⟨⟨ofDual s.1, s.2⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hs
    exact congrArg ofDual this
  · intro h t
    obtain ⟨s, hs⟩ := h ⟨ofDual t.1, t.2⟩
    refine ⟨⟨toDual s.1, s.2⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hs
    exact congrArg toDual this

/-- **Duality turns fibrewise singular maps into fibrewise regular maps.** -/
lemma isSingular_dual_fib_iff (c : HomOver p p' a) (x : Eᵒᵈ) :
    (c.dual.fib x).IsSingular ↔ (c.fib (ofDual x)).IsRegular := by
  constructor
  · intro h s hs
    have := h ⟨toDual s.1, s.2⟩ (by
      rw [dual_fibre_dim]; exact (fin2_one_sub_eq_zero_iff _).2 hs)
    rw [dual_fibre_dim] at this
    exact (fin2_one_sub_eq_zero_iff _).1 this
  · intro h s hs
    rw [dual_fibre_dim] at hs ⊢
    exact (fin2_one_sub_eq_zero_iff _).2 (h ⟨ofDual s.1, s.2⟩ ((fin2_one_sub_eq_zero_iff _).1 hs))

/-- **Duality turns fibrewise regular maps into fibrewise singular maps.** -/
lemma isRegular_dual_fib_iff (c : HomOver p p' a) (x : Eᵒᵈ) :
    (c.dual.fib x).IsRegular ↔ (c.fib (ofDual x)).IsSingular := by
  constructor
  · intro h s hs
    have := h ⟨toDual s.1, s.2⟩ (by
      rw [dual_fibre_dim]; exact (fin2_one_sub_eq_one_iff _).2 hs)
    rw [dual_fibre_dim] at this
    exact (fin2_one_sub_eq_one_iff _).1 this
  · intro h s hs
    rw [dual_fibre_dim] at hs ⊢
    exact (fin2_one_sub_eq_one_iff _).2 (h ⟨ofDual s.1, s.2⟩ ((fin2_one_sub_eq_one_iff _).1 hs))

/-- **The dual of a coarsening is a degeneracy**, and conversely. -/
theorem isDegeneracy_dual_iff (c : HomOver p p' a) : c.dual.IsDegeneracy ↔ c.IsCoarsening :=
  ⟨fun h x => ⟨(c.isSingular_dual_fib_iff (toDual x)).1 (h _).1,
      (c.surjective_dual_fib_iff (toDual x)).1 (h _).2⟩,
    fun h x => ⟨(c.isSingular_dual_fib_iff x).2 (h _).1, (c.surjective_dual_fib_iff x).2 (h _).2⟩⟩

/-- **The dual of a degeneracy is a coarsening**, and conversely. -/
theorem isCoarsening_dual_iff (c : HomOver p p' a) : c.dual.IsCoarsening ↔ c.IsDegeneracy :=
  ⟨fun h x => ⟨(c.isRegular_dual_fib_iff (toDual x)).1 (h _).1,
      (c.surjective_dual_fib_iff (toDual x)).1 (h _).2⟩,
    fun h x => ⟨(c.isRegular_dual_fib_iff x).2 (h _).1, (c.surjective_dual_fib_iff x).2 (h _).2⟩⟩

end HomOver

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **Degeneracies of towers**: like `IsCoarsening`, with fibrewise singular surjections in
place of fibrewise regular ones. -/
def IsDegeneracy : {n : ℕ} → {F F' : PartOrd.{u}} → STower B n F → STower B n F' →
    (F →o F') → Prop
  | 0, _, _, base, base, f => f = OrderHom.id
  | _ + 1, _, _, snoc T p, snoc T' p', f =>
    ∃ a, IsDegeneracy T T' a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsDegeneracy

/-- A monotone map of dual bundled posets, read on the original posets. -/
def undualMap {F F' : PartOrd.{u}} (g : PartOrd.of Fᵒᵈ →o PartOrd.of F'ᵒᵈ) : F →o F' :=
  ⟨fun e => ofDual (g (toDual e)), fun _ _ h => g.monotone h⟩

lemma dualMap_undualMap {F F' : PartOrd.{u}} (g : PartOrd.of Fᵒᵈ →o PartOrd.of F'ᵒᵈ) :
    Tower.dualMap (undualMap g) = g := rfl

lemma dualMap_eq_id_iff {F : PartOrd.{u}} (f : F →o F) :
    Tower.dualMap f = OrderHom.id ↔ f = OrderHom.id :=
  ⟨fun h => OrderHom.ext _ _ (funext fun e => congrArg ofDual (DFunLike.congr_fun h (toDual e))),
    fun h => h ▸ rfl⟩

/-- **Duality exchanges coarsenings and degeneracies of towers.** -/
theorem isCoarsening_iff_isDegeneracy_dual : {n : ℕ} → {F F' : PartOrd.{u}} →
    (T : STower B n F) → (T' : STower B n F') → (f : F →o F') →
    (T.IsCoarsening T' f ↔ T.dual.IsDegeneracy T'.dual (Tower.dualMap f))
  | 0, _, _, base, base, f => (dualMap_eq_id_iff f).symm
  | _ + 1, _, _, snoc T p, snoc T' p', f => by
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      exact ⟨Tower.dualMap a, (isCoarsening_iff_isDegeneracy_dual T T' a).1 ha, c.dual, rfl,
        c.isDegeneracy_dual_iff.2 hc⟩
    · rintro ⟨a', ha', c', hc'f, hc'⟩
      refine ⟨undualMap a', (isCoarsening_iff_isDegeneracy_dual T T' _).2 ha',
        Bundle.HomOver.undual (a := undualMap a') c', ?_,
        (Bundle.HomOver.isDegeneracy_dual_iff (Bundle.HomOver.undual (a := undualMap a') c')).1
          hc'⟩
      ext e
      exact congrArg ofDual (DFunLike.congr_fun hc'f (toDual e))

/-- **Duality exchanges degeneracies and coarsenings of towers.** -/
theorem isDegeneracy_iff_isCoarsening_dual : {n : ℕ} → {F F' : PartOrd.{u}} →
    (T : STower B n F) → (T' : STower B n F') → (f : F →o F') →
    (T.IsDegeneracy T' f ↔ T.dual.IsCoarsening T'.dual (Tower.dualMap f))
  | 0, _, _, base, base, f => (dualMap_eq_id_iff f).symm
  | _ + 1, _, _, snoc T p, snoc T' p', f => by
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      exact ⟨Tower.dualMap a, (isDegeneracy_iff_isCoarsening_dual T T' a).1 ha, c.dual, rfl,
        c.isCoarsening_dual_iff.2 hc⟩
    · rintro ⟨a', ha', c', hc'f, hc'⟩
      refine ⟨undualMap a', (isDegeneracy_iff_isCoarsening_dual T T' _).2 ha',
        Bundle.HomOver.undual (a := undualMap a') c', ?_,
        (Bundle.HomOver.isCoarsening_dual_iff (Bundle.HomOver.undual (a := undualMap a') c')).1
          hc'⟩
      ext e
      exact congrArg ofDual (DFunLike.congr_fun hc'f (toDual e))

end STower

/-! ### Duals of labelled towers -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **The dual of a labelled tower** (MD Defn. 2.4.1): the dual tower
with the opposite labelling `Aᵒᵈ ⥤ Cᵒᵖ` (for a stratification `f`, MD's `f† = fᵒᵖ`). -/
def dual (A : LSTower B n C) : LSTower (PartOrd.of Bᵒᵈ) n Cᵒᵖ where
  top := PartOrd.of A.topᵒᵈ
  tower := A.tower.dual
  label :=
    { obj a := Opposite.op (A.label.obj (@ofDual A.top a))
      map {a a'} f := by
        have h : @ofDual A.top a' ≤ @ofDual A.top a := leOfHom f
        exact (A.label.map (homOfLE h)).op
      map_id _ := by rw [← op_id, ← A.label.map_id]; rfl
      map_comp _ _ := by rw [← op_comp, ← A.label.map_comp]; rfl }

/-- A cell of `A`, as a cell of the dual. -/
def toDualCell (A : LSTower B n C) (x : A.top) : A.dual.top := @toDual A.top x

/-- A cell of the dual, as a cell of `A`. -/
def ofDualCell (A : LSTower B n C) (e : A.dual.top) : A.top := @ofDual A.top e

@[simp] lemma dual_label_obj (A : LSTower B n C) (e : A.dual.top) :
    A.dual.label.obj e = Opposite.op (A.label.obj (A.ofDualCell e)) := rfl

lemma dimSig_dual (A : LSTower B n C) (e : A.dual.top) :
    A.dual.tower.dimSig e = fun i => 1 - A.tower.dimSig (A.ofDualCell e) i :=
  STower.dimSig_dual A.tower e

/-- If the labels lie in a thin category and factor through the base, every cell of the normal
form is regular at every level. -/
theorem dimSig_nf_of_factor [Quiver.IsThin C] (A : LSTower B n C) (K : B ⥤ C)
    (hK : A.tower.proj.monotone.functor ⋙ K = A.label) (y : A.nf.tgt.top) :
    A.nf.tgt.tower.dimSig y = fun _ => 1 := by
  obtain ⟨h, -⟩ := isTop_nf A ⟨unitL B n K, A.collapse K hK⟩
  obtain ⟨b, rfl⟩ := h.surjective y
  have hle := h.dimSig_le b
  rw [show (unitL B n K).tower.dimSig b = fun _ => 1 from STower.dimSig_unit n b] at hle
  funext i
  exact le_antisymm (Fin.le_last _) (hle i)

/-- **Normalisation does not commute with duality.**  If the labels of `A` lie in a thin
category and factor through the base, a coarsening `NF(A†) → NF(A)†` exists only if every cell of
`A` is regular at every level.  (MD §2.4 states `NF((T, g)†) = NF(T, g)†`.) -/
theorem dimSig_eq_one_of_coarsening_nf_dual [Quiver.IsThin C] (A : LSTower B n C) (K : B ⥤ C)
    (hK : A.tower.proj.monotone.functor ⋙ K = A.label)
    (c : Coarsening A.dual.nf.tgt A.nf.tgt.dual) (x : A.top) :
    A.tower.dimSig x = fun _ => 1 := by
  have h₁ := A.dual.nf.map.dimSig_le (A.toDualCell x)
  have h₂ := c.dimSig_le (A.dual.nf.map.toFun (A.toDualCell x))
  have h₃ : A.nf.tgt.dual.tower.dimSig (c.toFun (A.dual.nf.map.toFun (A.toDualCell x))) =
      fun _ => 0 := by
    rw [dimSig_dual, A.dimSig_nf_of_factor K hK]
    rfl
  have h₄ := A.dimSig_dual (A.toDualCell x)
  funext i
  have hi := (h₁.trans h₂) i
  rw [h₃, h₄] at hi
  change 1 - A.tower.dimSig x i ≤ 0 at hi
  rcases OneTrussStr.fin2_eq_zero_or_one (A.tower.dimSig x i) with h | h
  · rw [h] at hi; exact absurd hi (by decide)
  · exact h

/-- The open interval `r s r`, unstratified: the open 1-truss with three elements over the
point, every cell labelled by the point. -/
def rsrConst : LSTower (PartOrd.of PUnit.{1}) 1 PUnit.{1} :=
  pointTower (Coord.str 3 1) ((Functor.const _).obj PUnit.unit)

/-- **The counterexample to `NF((T, g)†) = NF(T, g)†`.**  For the unstratified open interval
`r s r`, `NF(T)` is the open point `r` and `NF(T)†` the closed point, while `T† = s r s` has a
regular cell, which survives in `NF(T†)`.  There is no coarsening `NF(T†) → NF(T)†`. -/
theorem not_nf_dual_rsrConst : IsEmpty (Coarsening rsrConst.dual.nf.tgt rsrConst.nf.tgt.dual) := by
  refine ⟨fun c => ?_⟩
  have h := rsrConst.dimSig_eq_one_of_coarsening_nf_dual ((Functor.const _).obj PUnit.unit)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _) c
    (⟨1⟩ : Coord 3 1)
  have := congrFun h 0
  exact absurd this (by decide)

/-! ### Open cones and closed facets -/

/-- **A closed facet truss** (MD Term. 2.4.7): a fibrewise closed tower with
a bottom cell, regular at every level, that is its own stratum. -/
def IsClosedFacet {D : Type*} [Category D] (U : LSTower B n D) : Prop :=
  U.tower.IsFibClosed ∧ ∃ t, IsBot t ∧ (∀ i, U.tower.dimSig t i = 1) ∧ U.IsOwnStratum t

private lemma fin2_one_sub_eq_one_iff' (i : Fin 2) : 1 - i = 1 ↔ i = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

private lemma fin2_one_sub_eq_zero_iff' (i : Fin 2) : 1 - i = 0 ↔ i = 1 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

lemma isOwnStratum_dual_iff (A : LSTower B n C) (t : A.top) :
    A.dual.IsOwnStratum (A.toDualCell t) ↔ A.IsOwnStratum t :=
  ⟨fun h y hy => congrArg A.ofDualCell (h (A.toDualCell y) (congrArg Opposite.op hy)),
    fun h y hy => congrArg A.toDualCell (h (A.ofDualCell y) (congrArg Opposite.unop hy))⟩

/-- **Closed facets are the duals of stratified open cones** (MD Term. 2.4.7: "this is dual to the
notion of open cone trusses"). -/
theorem isClosedFacet_dual_iff (U : LSTower B n C) : U.dual.IsClosedFacet ↔ U.IsStratOpenCone := by
  refine and_congr (STower.isFibClosed_dual_iff U.tower) ⟨?_, ?_⟩
  · rintro ⟨t, ht, hs, ho⟩
    refine ⟨U.ofDualCell t, fun y => ht (U.toDualCell y), fun i => ?_, (U.isOwnStratum_dual_iff _).1 ho⟩
    have := hs i
    rw [dimSig_dual] at this
    exact (fin2_one_sub_eq_one_iff' _).1 this
  · rintro ⟨t, ht, hs, ho⟩
    refine ⟨U.toDualCell t, fun y => ht (U.ofDualCell y), fun i => ?_, (U.isOwnStratum_dual_iff _).2 ho⟩
    rw [dimSig_dual]
    exact (fin2_one_sub_eq_one_iff' _).2 (hs i)

/-- **Stratified open cones are the duals of closed facets.** -/
theorem isStratOpenCone_dual_iff (U : LSTower B n C) :
    U.dual.IsStratOpenCone ↔ U.IsClosedFacet := by
  refine and_congr (STower.isFibOpen_dual_iff U.tower) ⟨?_, ?_⟩
  · rintro ⟨t, ht, hs, ho⟩
    refine ⟨U.ofDualCell t, fun y => ht (U.toDualCell y), fun i => ?_, (U.isOwnStratum_dual_iff _).1 ho⟩
    have := hs i
    rw [dimSig_dual] at this
    exact (fin2_one_sub_eq_zero_iff' _).1 this
  · rintro ⟨t, ht, hs, ho⟩
    refine ⟨U.toDualCell t, fun y => ht (U.ofDualCell y), fun i => ?_, (U.isOwnStratum_dual_iff _).2 ho⟩
    rw [dimSig_dual]
    exact (fin2_one_sub_eq_zero_iff' _).2 (hs i)

end LSTower

/-! ### The open cube and the closed point -/

namespace STower

variable (B : PartOrd.{u})

/-- **The dual of the open cube truss is the closed truss point** (MD Term. 2.4.8,
`(C𝕋ⁿ)† = O𝕋ⁿ`): every cell of the dual of the unit tower is singular at every level. -/
theorem dimSig_dual_unit (n : ℕ) (e : (PartOrd.of Bᵒᵈ : PartOrd.{u})) :
    (unit B n).dual.dimSig e = fun _ => 0 := by
  rw [dimSig_dual, dimSig_unit]
  rfl

end STower

end FCT.Truss
