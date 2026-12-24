module

public import FCT.ManifoldDiagram.FramedConical
public import FCT.ManifoldDiagram.Basic
public import FCT.Tangle.Globular
public import FCT.Truss.DenseTowerComparisonClass
public import FCT.Realization.MeshDuality

/-!
# Compact manifold diagrams (MD arXiv:2208.13758, §2.1 to §2.3): definitions and first steps

MD defines *compact* combinatorial manifold diagrams (MD Defn. 2.2.15, Defn. 2.2.16): normalized
**closed** stratified trusses whose stratified neighbourhoods normalize to a product `𝕋^σ × C_x`
of a *corner truss* `𝕋^σ` (MD Term. 2.2.14, a product of the 1-trusses `{0}`, `{- ← 0}`,
`{0 → +}`) with a stratified open cone.  MD Thm. 2.3.8, the compact case of MD Thm. 2.3.3,
compares them with the compact framed conical tame stratifications of the closed cube (MD
Defn. 2.1.11, Defn. 2.1.12), whose neighbourhoods are corners `𝕀^σ × (𝕀ᵐ, cone(l))` (MD
Term. 2.1.10).

Closed trusses need MD's endpoint-preserving coarsenings (MD Alt. Defn. 1.3.41, DD
arXiv:2112.14700 Term. 2.214): native coarsenings (`STower.IsCoarsening`) may turn a singular
endpoint into a regular one, so no closed point is natively normal (`Tests.point_not_isNormal`).
This file therefore normalizes with the **terminal endpoint-preserving coarsening** `LSTower.epnf`
(`exists_isEPTop`), and asks for DD-normality `IsEPNormal`.  On fibrewise-open towers this agrees
with the native normal form, so the open case of MD Thm. 2.3.3 is the special case `σ = ∅`.

## Combinatorial side

* `OneTrussStr.Hom.IsCoarsening.isClosed_of_isEndPres`, **`STower.IsEPCoarsening.isFibClosed`**,
  `LSTower.Coarsening.IsEP.isFibClosed`: endpoint-preserving coarsenings keep fibrewise-closed
  towers fibrewise closed (native ones do not).
* `LSTower.epnf`, `isEPTop_epnf`, `isEPNormal_epnf`, **`LSTower.IsEPTop.isTop_of_isFibOpen`**: the
  endpoint-preserving normal form, which is a native normal form on fibrewise-open towers.
* `Corner` (`mid`, `lo`, `hi` for MD's `∅`, `-`, `+`), `halfBundle d B` (the constant bundle with
  fibre `s r` for `d = 0`, `r s` for `d = 1`), `LSTower.cornerCons`, **`LSTower.cornerShift`**
  (`𝕋^σ × U`, the corner on the bottom levels), `LSTower.cornerUnit` (`𝕋^σ` labelled from the
  base).  For `σ = ∅` these are the shift and the unit tower (`cornerShift_mid`, `cornerUnit_mid`).
* **`LSTower.IsCornerCone`** (MD's `NF(T^{≤x}) = 𝕋^σ × C_x`), **`IsCompactCombConicalAt`** (MD
  Defn. 2.2.15), **`IsCompactCombMDiag`** (MD Defn. 2.2.16, with `IsEPNormal`).
* **`LSTower.IsCornerCone.isCubeCone_of_isFibOpen`**, `IsCubeCone.isCornerCone`, and
  **`LSTower.isCompactCombConicalAt_iff_of_isFibOpen`**: on fibrewise-open towers compact
  combinatorial conicality is combinatorial conicality (MD Defn. 2.2.9).

## Mesh side

* **`NMesh.IsClosedNormalizedOf Z f N`**: `N` is a normalized stratified truss of `f` with respect
  to a *closed* refining mesh (DD arXiv:2112.14700 Def 5.2, 5.3, endpoint-preserving);
  `exists_isClosedNormalizedOf`, `IsClosedNormalizedOf.isNormalizedOf`, and
  **`IsClosedNormalizedOf.isFibClosed`**, so `N` satisfies every clause of `IsCompactCombMDiag`
  except conicality (`IsClosedNormalizedOf.isCompactCombMDiag_iff`).
* `Corner.interval`, `cornerCube`, `NMesh.FramedCornerEmb`, **`NMesh.CompactFramedConicalAt`**
  (MD Defn. 2.1.11, the corner on the bottom coordinates), and
  `NMesh.FramedConicalAt.compactFramedConicalAt` (`σ = ∅`).

The comparison itself (MD Thm. 2.3.8: `N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z`
for `IsClosedNormalizedOf Z f N`) is not proved here.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Endpoint-preserving coarsenings keep closed fibres closed -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type u} [PartialOrder S]

/-- **Endpoint-preserving coarsenings of closed 1-trusses are closed**: the frame ends of a closed
1-truss are singular, so their images are singular and bound every regular element. -/
theorem Hom.IsCoarsening.isClosed_of_isEndPres {X : OneTrussStr T} {Y : OneTrussStr S}
    {F : Hom X Y} (hF : F.IsCoarsening) (hE : F.IsEndPres) (hX : X.IsClosed) : Y.IsClosed := by
  intro b hb
  obtain ⟨a, rfl⟩ := hF.2 b
  have hsing : ∀ m, X.IsEnd m → Y.dim (F.toFun m) = 0 := fun m hm => by
    refine hE m ⟨hm, ?_⟩
    rcases OneTrussStr.fin2_eq_zero_or_one (X.dim m) with h | h
    · exact h
    · obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hX m h
      rcases hm with hm | hm
      · exact absurd (hm c) (not_le_of_gt (α := X.Fr) hc)
      · exact absurd (hm c') (not_le_of_gt (α := X.Fr) hc')
  have hne : ∀ m, Y.dim (F.toFun m) = 0 → F.toFun m ≠ F.toFun a := fun m hm h => by
    rw [h, hb] at hm
    exact absurd hm (by decide)
  obtain ⟨m, hm⟩ := X.exists_fMin
  obtain ⟨M, hM⟩ := X.exists_fMax
  exact ⟨⟨F.toFun m, lt_of_le_of_ne (α := Y.Fr) (F.frame_mono (hm a)) (hne m (hsing m (.inl hm)))⟩,
    ⟨F.toFun M, lt_of_le_of_ne (α := Y.Fr) (F.frame_mono (hM a))
      (hne M (hsing M (.inr hM))).symm⟩⟩

end OneTrussStr

namespace STower

variable {B : PartOrd.{u}}

/-- **Endpoint-preserving coarsenings of fibrewise-closed towers are fibrewise closed.** -/
theorem IsEPCoarsening.isFibClosed {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsEPCoarsening T' f) (hT : T.IsFibClosed) :
    T'.IsFibClosed := by
  induction T generalizing F' with
  | base => cases T'; trivial
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc, he⟩ := h
    refine ⟨ih ha hT.1, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := ha.isCoarsening.surjective y
    exact (hc x).isClosed_of_isEndPres (he x) (hT.2 x)

/-- The unit bundle underneath the unit tower is the unit tower. -/
theorem cons_unit_unit_univ : (n : ℕ) → cons (Bundle.unit B) (unit B n) = unit B (n + 1)
  | 0 => rfl
  | n + 1 => by
    change snoc (cons (Bundle.unit B) (unit B n)) (Bundle.unit B) = _
    rw [cons_unit_unit_univ n]
    rfl

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

lemma Coarsening.IsEP.isFibClosed {A D : LSTower B n C} {c : Coarsening A D} (hc : c.IsEP)
    (hA : A.tower.IsFibClosed) : D.tower.IsFibClosed :=
  STower.IsEPCoarsening.isFibClosed hc hA

/-! ### The endpoint-preserving normal form -/

/-- **The endpoint-preserving normal form**: a chosen terminal endpoint-preserving coarsening (DD
arXiv:2112.14700 Prop. 5.69, MD Alt. Defn. 1.3.41). -/
noncomputable def epnf (A : LSTower B n C) : Out A := (exists_isEPTop A).choose

lemma isEPTop_epnf (A : LSTower B n C) : IsEPTop A.epnf := (exists_isEPTop A).choose_spec

lemma isEPNormal_epnf (A : LSTower B n C) : A.epnf.tgt.IsEPNormal :=
  (isEPTop_epnf A).isEPNormal_tgt

/-- **On fibrewise-open towers a terminal endpoint-preserving coarsening is a normal form**: every
coarsening out of a fibrewise-open tower is endpoint-preserving. -/
theorem IsEPTop.isTop_of_isFibOpen {A : LSTower B n C} (hA : A.tower.IsFibOpen) {R : Out A}
    (hR : IsEPTop R) : IsTop R :=
  fun R' => hR.2 R' (R'.map.isEP_of_isFibOpen hA)

end LSTower

/-! ### Corner trusses -/

/-- **Corner types** (MD Term. 2.2.14, `𝒫 = {∅, -, +}`): the open 1-truss `{0}`
(`mid`), and the half-open 1-trusses `{- ← 0}` (`lo`, singular lower end) and `{0 → +}` (`hi`). -/
inductive Corner
  | mid
  | lo
  | hi
deriving DecidableEq

/-- The identification of a lifted type with the type. -/
def uliftOrderIso (α : Type) [PartialOrder α] : ULift.{u} α ≃o α :=
  ⟨Equiv.ulift, Iff.rfl⟩

/-- **The half-open 1-truss** with two elements: `s r` for `d = 0`, `r s` for `d = 1`. -/
def halfTruss (d : Fin 2) : OneTrussStr (ULift.{u} (Coord 2 d)) :=
  (Coord.str 2 d).ofOrderIso (uliftOrderIso (Coord 2 d))

/-- The total poset of the constant half-open bundle over `B`. -/
abbrev halfTot (d : Fin 2) (B : PartOrd.{u}) : PartOrd.{u} :=
  PartOrd.of
    (Bundle.PullTotal (LSTower.pointBundle (halfTruss.{u} d)) (OrderHom.const B PUnit.unit))

/-- **The constant half-open bundle** over `B`: the half-open 1-truss over every point. -/
def halfBundle (d : Fin 2) (B : PartOrd.{u}) : Bundle B (halfTot d B) :=
  (LSTower.pointBundle (halfTruss.{u} d)).pullback (OrderHom.const B PUnit.unit)

/-- The projection of the constant half-open bundle. -/
def halfProj (d : Fin 2) (B : PartOrd.{u}) : halfTot d B →o B := (halfBundle d B).proj

lemma not_isOpen_str_two (d : Fin 2) : ¬ (Coord.str 2 d).IsOpen := by
  unfold OneTrussStr.IsOpen
  revert d
  decide

/-- The fibres of the half-open bundle are not open. -/
lemma not_isOpen_halfBundle_fibre (d : Fin 2) {B : PartOrd.{u}} (b : B) :
    ¬ ((halfBundle d B).fibre b).IsOpen := by
  intro h
  have h₁ := (OneTrussStr.isOpen_ofOrderIso _).1 h
  have h₂ := (OneTrussStr.isOpen_ofOrderIso _).1 h₁
  exact not_isOpen_str_two d ((OneTrussStr.isOpen_ofOrderIso _).1 h₂)

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]

/-- **One corner level underneath**: the open corner is the unit bundle; a half-open corner is the
constant half-open bundle, with the tower above pulled back to it (the product `𝕋^c × A`). -/
def cornerCons {m : ℕ} : Corner → LSTower B m C → LSTower B (m + 1) C
  | .mid, A => A.cons (Bundle.unit B)
  | .lo, A => LSTower.cons (E := halfTot 0 B) (halfBundle 0 B) (A.pull (halfProj 0 B))
  | .hi, A => LSTower.cons (E := halfTot 1 B) (halfBundle 1 B) (A.pull (halfProj 1 B))

/-- **The product `𝕋^σ × U` with a corner truss**, the corner on the bottom `k` levels (MD
Term. 2.2.14, Defn. 2.2.7). -/
def cornerShift {m : ℕ} (U : LSTower B (m + 1) C) : (k : ℕ) → (Fin k → Corner) →
    LSTower B (m + k + 1) C
  | 0, _ => U
  | k + 1, σ => cornerCons (σ 0) (cornerShift U k (Fin.tail σ))

/-- **The corner truss `𝕋^σ`** over `B`, labelled through the projection to the base. -/
def cornerUnit (K : B ⥤ C) : (k : ℕ) → (Fin k → Corner) → LSTower B k C
  | 0, _ => unitL B 0 K
  | k + 1, σ => cornerCons (σ 0) (cornerUnit K k (Fin.tail σ))

/-- The open corner gives the shift. -/
theorem cornerShift_mid {m : ℕ} (U : LSTower B (m + 1) C) :
    (k : ℕ) → U.cornerShift k (fun _ => .mid) = U.shift k
  | 0 => rfl
  | k + 1 => by
    change cornerCons .mid (U.cornerShift k fun _ => .mid) = (U.shift k).cons (Bundle.unit B)
    rw [cornerShift_mid U k]
    rfl

/-- The open corner gives the unit tower. -/
theorem cornerUnit_mid (K : B ⥤ C) : (k : ℕ) → cornerUnit K k (fun _ => .mid) = unitL B k K
  | 0 => rfl
  | k + 1 => by
    change cornerCons .mid (cornerUnit K k fun _ => .mid) = _
    rw [cornerUnit_mid K k]
    change (⟨B, STower.cons (Bundle.unit B) (STower.unit B k), K⟩ : LSTower B (k + 1) C) = _
    rw [STower.cons_unit_unit_univ]
    rfl

/-- **A fibrewise-open corner level is the open one.** -/
theorem cornerCons_isFibOpen {m : ℕ} (b : B) {c : Corner} {A : LSTower B m C}
    (h : (cornerCons c A).tower.IsFibOpen) : c = .mid ∧ A.tower.IsFibOpen := by
  cases c with
  | mid => exact ⟨rfl, ((STower.isFibOpen_cons _ _).1 h).2⟩
  | lo => exact absurd (((STower.isFibOpen_cons _ _).1 h).1 b) (not_isOpen_halfBundle_fibre 0 b)
  | hi => exact absurd (((STower.isFibOpen_cons _ _).1 h).1 b) (not_isOpen_halfBundle_fibre 1 b)

lemma eq_mid_of_cons {k : ℕ} {σ : Fin (k + 1) → Corner} (h0 : σ 0 = .mid)
    (ht : Fin.tail σ = fun _ => .mid) : σ = fun _ => .mid := by
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun ht j

/-- **Fibrewise-open corner products have the open corner.** -/
theorem cornerShift_isFibOpen {m : ℕ} (b : B) (U : LSTower B (m + 1) C) :
    (k : ℕ) → (σ : Fin k → Corner) → (U.cornerShift k σ).tower.IsFibOpen → σ = fun _ => .mid
  | 0, _, _ => funext fun i => i.elim0
  | k + 1, σ, h => by
    obtain ⟨h0, h'⟩ := cornerCons_isFibOpen b h
    exact eq_mid_of_cons h0 (cornerShift_isFibOpen b U k _ h')

/-- **Fibrewise-open corner trusses are open cubes.** -/
theorem cornerUnit_isFibOpen (b : B) (K : B ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) → (cornerUnit K k σ).tower.IsFibOpen → σ = fun _ => .mid
  | 0, _, _ => funext fun i => i.elim0
  | k + 1, σ, h => by
    obtain ⟨h0, h'⟩ := cornerCons_isFibOpen b h
    exact eq_mid_of_cons h0 (cornerUnit_isFibOpen b K k _ h')

/-! ### Corner cones and compact combinatorial manifold diagrams -/

variable {n : ℕ}

/-- **`N` is a corner times a cone** (MD Defn. 2.2.15,
`NF(T^{≤x}, f^{≤x}) = 𝕋^σ × (C_x, c_x)`): either `N` is isomorphic to a corner truss labelled by a
point cone on the base (`k = n`), or to the product of a corner truss on the bottom `k` levels
with a stratified open cone of height `m + 1`, `m + k + 1 = n`. -/
def IsCornerCone (N : LSTower B n C) : Prop :=
  (∃ (σ : Fin n → Corner) (K : B ⥤ C), IsPointCone K ∧
      ∃ c : Coarsening N (cornerUnit K n σ), c.IsIso) ∨
    ∃ (m k : ℕ) (h : m + k + 1 = n) (σ : Fin k → Corner) (U : LSTower B (m + 1) C),
      U.IsStratOpenCone ∧ ∃ c : Coarsening N (h ▸ U.cornerShift k σ), c.IsIso

/-- Being isomorphic to a tower only depends on the tower. -/
lemma exists_isIso_congr {N A A' : LSTower B n C} (e : A = A') :
    (∃ c : Coarsening N A, c.IsIso) ↔ ∃ c : Coarsening N A', c.IsIso := by
  subst e; rfl

/-- Cube cones are corner cones with the open corner. -/
theorem IsCubeCone.isCornerCone {N : LSTower B n C} (h : N.IsCubeCone) : N.IsCornerCone := by
  rcases h with ⟨K, hK, c, hc⟩ | ⟨m, k, rfl, U, hU, c, hc⟩
  · exact .inl ⟨fun _ => .mid, K, hK, (exists_isIso_congr (cornerUnit_mid K n)).2 ⟨c, hc⟩⟩
  · exact .inr ⟨m, k, rfl, fun _ => .mid, U, hU,
      (exists_isIso_congr (cornerShift_mid U k)).2 ⟨c, hc⟩⟩

/-- **Fibrewise-open corner cones are cube cones.** -/
theorem IsCornerCone.isCubeCone_of_isFibOpen (b : B) {N : LSTower B n C} (h : N.IsCornerCone)
    (hO : N.tower.IsFibOpen) : N.IsCubeCone := by
  rcases h with ⟨σ, K, hK, c, hc⟩ | ⟨m, k, rfl, σ, U, hU, c, hc⟩
  · obtain rfl := cornerUnit_isFibOpen b K n σ (c.isCoarsening.isFibOpen hO)
    obtain ⟨c', hc'⟩ := (exists_isIso_congr (cornerUnit_mid K n)).1 ⟨c, hc⟩
    exact .inl ⟨K, hK, c', hc'⟩
  · obtain rfl := cornerShift_isFibOpen b U k σ (c.isCoarsening.isFibOpen hO)
    obtain ⟨c', hc'⟩ := (exists_isIso_congr (cornerShift_mid U k)).1 ⟨c, hc⟩
    exact .inr ⟨m, k, rfl, U, hU, c', hc'⟩

/-- Cube cones are invariant under isomorphism. -/
theorem IsCubeCone.of_isIso {N N' : LSTower B n C} {c : Coarsening N N'} (hc : c.IsIso)
    (h : N'.IsCubeCone) : N.IsCubeCone := by
  rcases h with ⟨K, hK, d, hd⟩ | ⟨m, k, rfl, U, hU, d, hd⟩
  · exact .inl ⟨K, hK, c.comp d, hc.comp hd⟩
  · exact .inr ⟨m, k, rfl, U, hU, c.comp d, hc.comp hd⟩

/-- Corner cones are invariant under isomorphism. -/
theorem IsCornerCone.of_isIso {N N' : LSTower B n C} {c : Coarsening N N'} (hc : c.IsIso)
    (h : N'.IsCornerCone) : N.IsCornerCone := by
  rcases h with ⟨σ, K, hK, d, hd⟩ | ⟨m, k, rfl, σ, U, hU, d, hd⟩
  · exact .inl ⟨σ, K, hK, c.comp d, hc.comp hd⟩
  · exact .inr ⟨m, k, rfl, σ, U, hU, c.comp d, hc.comp hd⟩

variable {P : Type u₁} [PartialOrder P]

/-- **`A` is compact combinatorially conical at `x`** (MD Defn. 2.2.15): the
endpoint-preserving normal form of the stratified neighbourhood of `x` is a corner times a cone. -/
def IsCompactCombConicalAt (A : LSTower B n P) (x : A.top) : Prop :=
  (A.stratNbhd x).epnf.tgt.IsCornerCone

/-- **A compact combinatorial manifold diagram** (MD Defn. 2.2.16): a normalized closed stratified
tower, compact combinatorially conical at every cell.  Normalized means DD-normalized
(`IsEPNormal`: for endpoint-preserving coarsenings, MD Alt. Defn. 1.3.41). -/
def IsCompactCombMDiag (A : LSTower B n P) : Prop :=
  A.IsStrat ∧ A.tower.IsFibClosed ∧ A.IsEPNormal ∧ ∀ x, A.IsCompactCombConicalAt x

/-- **On fibrewise-open towers, compact combinatorial conicality is combinatorial conicality**
(MD Defn. 2.2.9): the endpoint-preserving normal form of the stratified neighbourhood is its
normal form, and a fibrewise-open corner cone has the open corner. -/
theorem isCompactCombConicalAt_iff_of_isFibOpen (A : LSTower B n P) (hA : A.tower.IsFibOpen)
    (x : A.top) : A.IsCompactCombConicalAt x ↔ A.IsCombConicalAt x := by
  set S := A.stratNbhd x
  have hS : S.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hE : IsTop S.epnf := (isEPTop_epnf S).isTop_of_isFibOpen hS
  have hEO : S.epnf.tgt.tower.IsFibOpen := S.epnf.map.isCoarsening.isFibOpen hS
  obtain ⟨h, ⟨-, hh⟩, -⟩ := existsUnique_iso_of_isTop hE (isTop_nf S)
  obtain ⟨k, ⟨-, hk⟩, -⟩ := existsUnique_iso_of_isTop (isTop_nf S) hE
  constructor
  · intro hc
    exact (hc.isCubeCone_of_isFibOpen (⟨A.tower.proj x, le_rfl⟩ : Set.Iic (A.tower.proj x))
      hEO).of_isIso hk
  · intro hc
    exact (hc.of_isIso hh).isCornerCone

end LSTower

end FCT.Truss

/-! ### Closed refining meshes -/

namespace FCT.Mesh

open FCT.Truss

universe u

namespace NMesh

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
  {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)]

/-- **Normalized stratified trusses with respect to closed meshes** (DD arXiv:2112.14700, Def 5.2,
Def 5.3, the closed case of Thm 5.4): `N` is stratified, DD-normalized, and receives a
label-preserving endpoint-preserving coarsening from the stratified entrance path truss of a
closed refining `n`-mesh. -/
def IsClosedNormalizedOf (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (f : Z (Fin.last n) → I)
    [Fact (IsEntrAntisymm f)] (N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)) :
    Prop :=
  N.IsStrat ∧ N.IsEPNormal ∧ ∃ (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f),
    M.IsBundleTower ∧ M.IsClosedTower ∧ ∃ c : LSTower.Coarsening (M.strTruss hM hR) N, c.IsEP

variable {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}

/-- Closed normalized trusses are normalized trusses for the class of all meshes. -/
theorem IsClosedNormalizedOf.isNormalizedOf (h : IsClosedNormalizedOf Z f N) :
    IsNormalizedOf False Z f N := by
  obtain ⟨hS, hN, M, hM, hR, hMB, -, c, hc⟩ := h
  exact ⟨hS, hN, M, hM, hR, hMB, False.elim, c, hc⟩

/-- **Existence of normalized stratified trusses for closed meshes** (DD arXiv:2112.14700,
Thm 5.4, existence): the endpoint-preserving normal form of `ETrs (M, f)`. -/
theorem exists_isClosedNormalizedOf (hconn : ∀ i, _root_.IsPreconnected (f ⁻¹' {i}))
    {M : NMesh n} (hMB : M.IsBundleTower) (hMc : M.IsClosedTower) (hM : M.HasEntrBundles)
    (hR : M.Refines Z f) : ∃ N, IsClosedNormalizedOf Z f N := by
  obtain ⟨R, hR₁, hR₂, hR₃, -⟩ := LSTower.strat_confluence_ep _ (M.isStrat_strTruss hM hR hconn)
  exact ⟨R.tgt, hR₂, hR₃, M, hM, hR, hMB, hMc, R.map, hR₁⟩

/-- **Normalized stratified trusses of closed meshes are fibrewise closed.** -/
theorem IsClosedNormalizedOf.isFibClosed (h : IsClosedNormalizedOf Z f N) :
    N.tower.IsFibClosed := by
  obtain ⟨-, -, M, hM, hR, -, hMc, c, hc⟩ := h
  exact hc.isFibClosed ((Tower.isFibClosed_toSnoc _).2 (isClosed_ETrsGen M hMc))

/-- **A normalized stratified truss of a closed mesh is a compact combinatorial manifold diagram
iff it is compact combinatorially conical**: the other clauses hold. -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_iff (h : IsClosedNormalizedOf Z f N) :
    N.IsCompactCombMDiag ↔ ∀ x, N.IsCompactCombConicalAt x :=
  ⟨fun h' => h'.2.2.2, fun h' => ⟨h.1, h.isFibClosed, h.2.1, h'⟩⟩

end NMesh

/-! ### Compact framed conicality -/

open Set Topology

/-- The interval of a corner type: `(-1, 1)`, `[-1, 1)` or `(-1, 1]` (MD Term. 2.1.10, corner
neighbourhoods `𝕀^σ`). -/
def _root_.FCT.Truss.Corner.interval : Corner → Set ℝ
  | .mid => Ioo (-1) 1
  | .lo => Ico (-1) 1
  | .hi => Ioc (-1) 1

/-- **The corner `𝕀^σ`** (MD Term. 2.1.10): the product of the corner intervals. -/
def cornerCube {k : ℕ} (σ : Fin k → Corner) : Set (Fin k → ℝ) := {v | ∀ i, (v i) ∈ (σ i).interval}

/-- The first `k` corner types. -/
def _root_.FCT.Truss.Corner.restr {n : ℕ} (σ : Fin n → Corner) (k : Fin (n + 1)) : Fin k → Corner :=
  fun i => σ ⟨i, lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.1 k.isLt)⟩

lemma init_mem_cornerCube {n : ℕ} {σ : Fin n → Corner} {k : ℕ} (hk : k < n)
    {v : Fin (k + 1) → ℝ} (h : v ∈ cornerCube (Corner.restr σ ⟨k + 1, by omega⟩)) :
    Fin.init v ∈ cornerCube (Corner.restr σ ⟨k, by omega⟩) := fun i =>
  (show ∀ j, v j ∈ (Corner.restr σ ⟨k + 1, by omega⟩ j).interval from h) i.castSucc

namespace NMesh

variable {n : ℕ}

/-- **A framed open embedding of a corner** `𝕀^σ` into flat framed stages `Z`: maps on all
coordinate projections, commuting with forgetting the last coordinate, whose top map is an open
embedding (MD Term. 1.3.44). -/
structure FramedCornerEmb (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (σ : Fin n → Corner) where
  /-- The maps on the coordinate projections. -/
  φ : ∀ k : Fin (n + 1), cornerCube (Corner.restr σ k) → Z k
  framed : ∀ (k : ℕ) (hk : k < n) (p : cornerCube (Corner.restr σ ⟨k + 1, by omega⟩)),
    Fin.init (φ ⟨k + 1, by omega⟩ p).1 =
      (φ ⟨k, by omega⟩ ⟨Fin.init p.1, init_mem_cornerCube hk p.2⟩).1
  isOpenEmbedding : IsOpenEmbedding (φ (Fin.last n))

/-- The labels of `𝕀^σ × cone(g)`: the cone label of the last `m` coordinates. -/
def cornerConeLabel {J : Type*} {σ : Fin n → Corner} (k m : ℕ) (h : k + m = n)
    (g : (Fin m → ℝ) → Option J) (p : cornerCube (Corner.restr σ (Fin.last n))) : Option J :=
  g fun i => p.1 ⟨k + i, by rw [Fin.val_last]; omega⟩

/-- **Compact framed conicality at a point** (MD Defn. 2.1.11):
there are a corner type `σ`, open on the top `m` coordinates, a cone stratification `g` of `ℝᵐ`
and a framed open embedding `U` of `𝕀^σ × (𝕀ᵐ, g)` into `(Z, f)`, `k + m = n`, which is a
substratification, with `z` in the image of `𝕀^σ × 0`. -/
def CompactFramedConicalAt (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) (z : Z (Fin.last n)) : Prop :=
  ∃ (k m : ℕ) (h : k + m = n) (σ : Fin n → Corner) (J : Type) (g : (Fin m → ℝ) → Option J)
    (U : FramedCornerEmb Z σ), (∀ j : Fin n, k ≤ j.val → σ j = .mid) ∧ IsConeStrat g ∧
    (∀ p q, cornerConeLabel k m h g p = cornerConeLabel k m h g q →
      f (U.φ _ p) = f (U.φ _ q)) ∧
    (∀ p q, p ∈ closure {r | cornerConeLabel k m h g r = cornerConeLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → cornerConeLabel k m h g p = cornerConeLabel k m h g q) ∧
    ∃ p : cornerCube (Corner.restr σ (Fin.last n)), (∀ j : Fin n, k ≤ j.val → p.1 j = 0) ∧
      U.φ _ p = z

/-- **Framed conical points are compact framed conical**, with the open corner. -/
theorem FramedConicalAt.compactFramedConicalAt {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {I : Type*} {f : Z (Fin.last n) → I} {z : Z (Fin.last n)} (h : FramedConicalAt Z f z) :
    CompactFramedConicalAt Z f z := by
  obtain ⟨k, m, hkm, J, g, U, hg, hs, hcons, p, hp0, hpz⟩ := h
  exact ⟨k, m, hkm, fun _ => .mid, J, g, ⟨U.φ, U.framed, U.isOpenEmbedding⟩, fun _ _ => rfl, hg,
    hs, hcons, p, hp0, hpz⟩

end NMesh

end FCT.Mesh
