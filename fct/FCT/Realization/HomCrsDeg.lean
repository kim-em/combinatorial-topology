module

public import FCT.Realization.HomSpec
public import FCT.Geometry.Rigidity

/-!
# The entrance path truss functor on degeneracies and coarsenings

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Prop 4.82: the entrance path truss
functor is continuous on degeneracies and on coarsenings, into the discrete sets of truss
degeneracies and truss coarsenings. As in DD, this follows from the continuity into the
specialization topology (Prop 4.80, `MeshTower.continuous_etrsSp`) and the rigidity of natural
transformations between truss degeneracies and between truss coarsenings (Lemma 2.224).

* `Tower.Hom.IsCoarsening` (fibrewise coarsenings at every level, DD Term 2.214) and
  `Tower.Hom.IsDegeneracy` (fibrewise singular surjections at every level).
* **`Tower.Hom.eqv_of_le_of_isCoarsening`**, **`Tower.Hom.eqv_of_le_of_isDegeneracy`** and
  `Tower.Hom.eq_of_le_of_isCoarsening`, `eq_of_le_of_isDegeneracy`: in the hom preorder of maps of
  truss towers, comparable coarsenings (degeneracies) are equal (DD Lemma 2.224, cases (3) and
  (4), with every level compared).
* `isLocallyConstant_of_rigid`: a map into a preorder, continuous for the lower set topology, is
  locally constant on the preimage of a set of pairwise incomparable elements.
* **`MeshTower.isLocallyConstant_etrsCrs`**, **`MeshTower.isLocallyConstant_etrsDeg`**: on the
  subspace of maps of mesh towers whose entrance path truss maps are coarsenings (degeneracies),
  over bases with finitely many strata, the entrance path truss functor is locally constant (DD
  Prop 4.82), with `continuous_etrsCrs`, `continuous_etrsDeg` into the discrete topology.

Degeneracies are taken without DD's endpoint condition (the rigidity does not use it). The mesh side
is the space of maps whose entrance path truss map is a coarsening (degeneracy), which contains the
mesh coarsenings (degeneracies) of DD Term 4.59; that `ETrs` sends mesh coarsenings and mesh
degeneracies to truss coarsenings and degeneracies is not formalized here.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Truss

universe u

namespace Tower

/-- A map of towers is a **coarsening** if each of its levels is fibrewise a coarsening. -/
def Hom.IsCoarsening : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => c.IsCoarsening ∧ Hom.IsCoarsening h

/-- A map of towers is a **degeneracy** if each of its levels is fibrewise a singular surjection.
-/
def Hom.IsDegeneracy : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ =>
    (∀ x, (c.fib x).IsSingular ∧ Function.Surjective (c.fib x).toFun) ∧ Hom.IsDegeneracy h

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
      have := OneTrussStr.Hom.eq_of_le_of_isDegeneracy (hc (p.proj e)).1 (hc (p.proj e)).2
        (hd (p.proj e)).2 (fun s ↦ (hcd s.1 : c.toFun s.1 ≤ d.toFun s.1))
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

/-- The maps of mesh towers whose entrance path truss maps are coarsenings. -/
def CrsHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) : Set (HomSp T T' f) :=
  etrsSp hT hT' ⁻¹' {c | c.IsCoarsening}

/-- The maps of mesh towers whose entrance path truss maps are degeneracies. -/
def DegHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) : Set (HomSp T T' f) :=
  etrsSp hT hT' ⁻¹' {c | c.IsDegeneracy}

/-- **The entrance path truss functor is locally constant on coarsenings** (DD Prop 4.82). -/
theorem isLocallyConstant_etrsCrs [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) :
    IsLocallyConstant fun e : CrsHomSp (f := f) hT hT' ↦ etrsSp hT hT' e.1 :=
  isLocallyConstant_of_rigid _ (eventually_etrsSp_le hT hT') _
    fun _ ha _ hb hab ↦ Tower.Hom.eq_of_le_of_isCoarsening hab ha hb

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
