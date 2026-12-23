module

public import FCT.Realization.HomSpec
public import FCT.Geometry.Rigidity
public import FCT.Realization.CrsMshGen

/-!
# The entrance path truss functor on degeneracies and coarsenings

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Prop 4.82: the entrance path truss
functor is continuous on degeneracies and on coarsenings, into the discrete sets of truss
degeneracies and truss coarsenings. As in DD, this follows from the continuity into the
specialization topology (Prop 4.80, `MeshTower.continuous_etrsSp`) and the rigidity of natural
transformations between truss degeneracies and between truss coarsenings (Lemma 2.224).

* `Tower.Hom.IsDegeneracy` (fibrewise singular surjections between 1-trusses of the same
  endpoint type at every level, DD Term 2.214, Term 2.217; `OneTrussStr.Hom.SameEnds`), with
  `OneTrussStr.Hom.sameEnds_iff` (for surjections: endpoints keep their dimensions). Truss
  coarsenings are `Tower.Hom.IsCoarsening` (CrsMsh.lean), with endpoint preservation
  `Tower.Hom.IsEndPres` (CrsMshGen.lean) for DD's endpoint condition.
* **`Tower.Hom.eqv_of_le_of_isCoarsening`**, **`Tower.Hom.eqv_of_le_of_isDegeneracy`** and
  `Tower.Hom.eq_of_le_of_isCoarsening`, `eq_of_le_of_isDegeneracy`: in the hom preorder of maps of
  truss towers, comparable coarsenings (degeneracies) are equal (DD Lemma 2.224, cases (3) and
  (4), with every level compared).
* `isLocallyConstant_of_rigid`: a map into a preorder, continuous for the lower set topology, is
  locally constant on the preimage of a set of pairwise incomparable elements.
* **`MeshTower.isLocallyConstant_etrsCrs`**, **`MeshTower.isLocallyConstant_etrsDeg`**: on the
  subspace of maps of mesh towers whose entrance path truss maps are endpoint-preserving
  coarsenings (degeneracies),
  over bases with finitely many strata, the entrance path truss functor is locally constant (DD
  Prop 4.82), with `continuous_etrsCrs`, `continuous_etrsDeg` into the discrete topology.

The mesh side is the space of maps whose entrance path truss map is a coarsening (degeneracy).
That it contains the mesh coarsenings and degeneracies of DD Term 4.59 is
`MeshTower.mem_crsHomSp` and `MeshTower.mem_degHomSp` (HomCrsMsh.lean).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Truss

universe u

namespace OneTrussStr.Hom

variable {T : Type u} [PartialOrder T] {T' : Type u} [PartialOrder T'] {X : OneTrussStr T}
  {Y : OneTrussStr T'}

/-- A map of 1-trusses between 1-trusses of the **same endpoint type** (DD Term 2.214): the lower
ends are both regular or both singular, and likewise the upper ends. -/
def SameEnds (_ : Hom X Y) : Prop := (X.LOpen ↔ Y.LOpen) ∧ (X.ROpen ↔ Y.ROpen)

/-- For a surjection, the same endpoint type means that **endpoints keep their dimensions**. -/
theorem sameEnds_iff (F : Hom X Y) (hs : Function.Surjective F.toFun) :
    F.SameEnds ↔ ∀ a, X.IsEnd a → Y.dim (F.toFun a) = X.dim a := by
  have key : ∀ i j : Fin 2, (i = 1 ↔ j = 1) ↔ j = i := by decide
  unfold SameEnds
  rw [X.lOpen_iff_dim_fmin, Y.lOpen_iff_dim_fmin, X.rOpen_iff_dim_fmax, Y.rOpen_iff_dim_fmax,
    ← map_fmin hs, ← map_fmax hs, key, key]
  constructor
  · rintro ⟨h₁, h₂⟩ a (ha | ha)
    · rw [eq_fmin ha]; exact h₁
    · rw [eq_fmax ha]; exact h₂
  · exact fun h ↦ ⟨h _ (.inl X.fmin_fLE), h _ (.inr X.fLE_fmax)⟩

end OneTrussStr.Hom

namespace Tower

/-- A map of towers is a **degeneracy** if each of its levels is fibrewise a singular surjection
between 1-trusses of the same endpoint type (DD Term 2.214, Term 2.217). -/
def Hom.IsDegeneracy : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ =>
    (∀ x, (c.fib x).IsSingular ∧ Function.Surjective (c.fib x).toFun ∧ (c.fib x).SameEnds) ∧
      Hom.IsDegeneracy h

/-- **Rigidity for coarsenings of towers** (DD Lemma 2.224 (3)): coarsenings over equal base maps
compared on every level agree on every level. -/
theorem Hom.eqv_of_le_of_isCoarsening : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) → a = b →
    h.LE k → h.IsCoarsening → k.IsCoarsening → h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hab, ⟨hcd, hhk⟩, ⟨hc, hh⟩,
    ⟨hd, hk⟩ => by
    subst hab
    have key : ∀ e, c.toFun e = d.toFun e := fun e ↦ by
      have := OneTrussStr.Hom.eq_of_le_of_isCoarsening (hc (p.proj e)).2 (hd (p.proj e))
        (fun s ↦ (hcd s.1 : c.toFun s.1 ≤ d.toFun s.1))
      exact congrArg Subtype.val (congrFun this ⟨e, rfl⟩)
    exact ⟨key, Hom.eqv_of_le_of_isCoarsening h k (OrderHom.ext _ _ (funext key)) hhk hh hk⟩

/-- **Rigidity for degeneracies of towers** (DD Lemma 2.224 (4)). -/
theorem Hom.eqv_of_le_of_isDegeneracy : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) → a = b →
    h.LE k → h.IsDegeneracy → k.IsDegeneracy → h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hab, ⟨hcd, hhk⟩, ⟨hc, hh⟩,
    ⟨hd, hk⟩ => by
    subst hab
    have key : ∀ e, c.toFun e = d.toFun e := fun e ↦ by
      have := OneTrussStr.Hom.eq_of_le_of_isDegeneracy (hc (p.proj e)).1 (hc (p.proj e)).2.1
        (hd (p.proj e)).2.1 (fun s ↦ (hcd s.1 : c.toFun s.1 ≤ d.toFun s.1))
      exact congrArg Subtype.val (congrFun this ⟨e, rfl⟩)
    exact ⟨key, Hom.eqv_of_le_of_isDegeneracy h k (OrderHom.ext _ _ (funext key)) hhk hh hk⟩

theorem Hom.eq_of_le_of_isCoarsening {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B}
    {T' : Tower n B'} {α : B →o B'} {h k : T.Hom T' α} (hle : h ≤ k) (hh : h.IsCoarsening)
    (hk : k.IsCoarsening) : h = k :=
  Hom.eq_of_eqv _ _ (Hom.eqv_of_le_of_isCoarsening h k rfl hle hh hk)

theorem Hom.eq_of_le_of_isDegeneracy {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B}
    {T' : Tower n B'} {α : B →o B'} {h k : T.Hom T' α} (hle : h ≤ k) (hh : h.IsDegeneracy)
    (hk : k.IsDegeneracy) : h = k :=
  Hom.eq_of_eqv _ _ (Hom.eqv_of_le_of_isDegeneracy h k rfl hle hh hk)

end Tower

end FCT.Truss

namespace FCT.Mesh

open FCT.Truss

universe u v w

/-- **Rigid sets are discrete for the specialization topology**: if near every point the values of
`φ` lie below its value, then on the preimage of a set `S` of elements comparable only when equal,
`φ` is locally constant. -/
theorem isLocallyConstant_of_rigid {X : Type u} [TopologicalSpace X] {P : Type w} [Preorder P]
    (φ : X → P) (hφ : ∀ x, ∀ᶠ y in 𝓝 x, φ y ≤ φ x) (S : Set P)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a = b) :
    IsLocallyConstant fun x : φ ⁻¹' S ↦ φ x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually (hφ x.1)] with y hy
  exact hS _ y.2 _ x.2 hy

namespace MeshTower

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- The maps of mesh towers whose entrance path truss maps are endpoint-preserving coarsenings
(DD Term 2.214, Term 2.217). -/
def CrsHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) : Set (HomSp T T' f) :=
  etrsSp hT hT' ⁻¹' {c | c.IsCoarsening ∧ c.IsEndPres}

/-- The maps of mesh towers whose entrance path truss maps are degeneracies. -/
def DegHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) : Set (HomSp T T' f) :=
  etrsSp hT hT' ⁻¹' {c | c.IsDegeneracy}

/-- **The entrance path truss functor is locally constant on coarsenings** (DD Prop 4.82). -/
theorem isLocallyConstant_etrsCrs [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) :
    IsLocallyConstant fun e : CrsHomSp (f := f) hT hT' ↦ etrsSp hT hT' e.1 :=
  isLocallyConstant_of_rigid _ (eventually_etrsSp_le hT hT') _
    fun _ ha _ hb hab ↦ Tower.Hom.eq_of_le_of_isCoarsening hab ha.1 hb.1

/-- **The entrance path truss functor is locally constant on degeneracies** (DD Prop 4.82). -/
theorem isLocallyConstant_etrsDeg [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) :
    IsLocallyConstant fun e : DegHomSp (f := f) hT hT' ↦ etrsSp hT hT' e.1 :=
  isLocallyConstant_of_rigid _ (eventually_etrsSp_le hT hT') _
    fun _ ha _ hb hab ↦ Tower.Hom.eq_of_le_of_isDegeneracy hab ha hb

/-- **`ETrs` is continuous on coarsenings into the discrete truss maps** (DD Prop 4.82). -/
theorem continuous_etrsCrs [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) :
    @Continuous _ _ _ ⊥ fun e : CrsHomSp (f := f) hT hT' ↦ etrsSp hT hT' e.1 :=
  @IsLocallyConstant.continuous _ _ _ ⊥ _ (isLocallyConstant_etrsCrs hT hT')

/-- **`ETrs` is continuous on degeneracies into the discrete truss maps** (DD Prop 4.82). -/
theorem continuous_etrsDeg [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) :
    @Continuous _ _ _ ⊥ fun e : DegHomSp (f := f) hT hT' ↦ etrsSp hT hT' e.1 :=
  @IsLocallyConstant.continuous _ _ _ ⊥ _ (isLocallyConstant_etrsDeg hT hT')

end MeshTower

end FCT.Mesh
