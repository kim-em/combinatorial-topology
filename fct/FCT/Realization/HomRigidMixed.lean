module

public import FCT.Realization.HomStraightOpen

/-!
# `ETrs` on maps of mixed meshes: rigid subspaces

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Thm 4.69, Prop 4.80,
Prop 4.81, Prop 4.99, Lemma 2.223 and Lemma 2.224, for meshes that are neither closed nor open.

DD Thm 4.69 is stated for closed meshes with singular maps and for open meshes with regular
maps. For those, `ETrs` is locally constant on the hom spaces (DD Prop 4.81), because truss maps of
that kind admit no non-identity natural transformations (DD Lemma 2.223). For mixed meshes, and for
all maps, this fails, whatever the local compactness of the stage totals:

* **All maps, even of closed 1-meshes.** Let both meshes be the closed 1-mesh `[0, 1]` with strata
  `{0}`, `(0, 1)`, `{1}`. The maps `y ↦ t * y`, `t ∈ [0, 1]`, form a path in the hom space from the
  constant map at `0` to the identity. For `0 < t < 1` the stratum `{1}` goes to `(0, 1)`, so `ETrs`
  takes three values along a path. So `ETrs` is not constant on path components: it is not
  continuous into the discrete set of truss maps and does not descend to π₀.
* **Regular maps of mixed 1-meshes.** Let both meshes be `[0, 1)` with strata `{0}`, `(0, 1)`. The
  maps `y ↦ t + (1 - t) * y`, `t ∈ [0, 1)`, are regular. At `t = 0` the closed end `{0}` goes to
  `{0}`, for `t > 0` it goes to `(0, 1)`. Again `ETrs` is not constant on a path component.
* **Singular maps of mixed 1-meshes.** On the same `[0, 1)`, the maps `y ↦ t * y`, `t ∈ [0, 1)`, are
  singular. At `t = 0` the open stratum `(0, 1)` goes to `{0}`, for `t > 0` it goes to `(0, 1)`.

These three are formalized in `FCT/Realization/HomRigidCex.lean`:
**`FCT.Mesh.Tests.RigidCex.not_isLocallyConstant_etrsSp_closedI`**,
**`FCT.Mesh.Tests.RigidCex.not_isLocallyConstant_etrsReg_halfI`** and
**`FCT.Mesh.Tests.RigidCex.not_isLocallyConstant_etrsSing_halfI`** (there the mixed paths run over
`t ∈ [0, 1/2]`, and each compares the two ends of a path).

All three are 1-meshes, which have locally compact totals (`NMesh.hasLCTotals_one`): the failure is
not about `HasLCTotals`. It happens at the **frame ends** of the fibres, which the frame-neighbour
argument of DD Lemma 2.223 cannot pin. The exact condition is therefore an endpoint condition:

* `OneTrussStr.Hom.IsEndReg`: regular frame ends (the open ends of the fibre) go to regular
  elements; automatic out of closed 1-trusses (`OneTrussStr.Hom.isEndReg_of_isClosed`).
* `OneTrussStr.Hom.IsEndSing`: singular frame ends (the closed ends of the fibre) go to singular
  elements; automatic out of open 1-trusses (`OneTrussStr.Hom.isEndSing_of_isOpen`).
* **`OneTrussStr.Hom.eq_of_le_of_isSingular_isEndReg`** and
  **`OneTrussStr.Hom.eq_of_le_of_isEndSing_isRegular`**: rigidity (the mixed form of DD
  Lemma 2.223). Their tower forms (DD Lemma 2.224) are `Tower.Hom.eqv_of_le_of_isSingular_isEndReg`,
  `Tower.Hom.eqv_of_le_of_isEndSing_isRegular` and `Tower.Hom.eqv_of_le_of_isBalanced`, with
  `Tower.Hom.IsEndReg`, `Tower.Hom.IsEndSing` and `Tower.Hom.IsBalanced` levelwise, and
  `Bundle.HomOver.isRegular_iff_fib`.
* Truss degeneracies are singular with regular open ends (`Tower.Hom.IsDegeneracy.isEndReg`), so the
  spaces of mesh degeneracies, in the old sense and in DD's strict sense, lie in the space of
  singular maps with regular open ends (`MeshTower.mem_predHomSp_of_degMsh`,
  `MeshTower.mem_predHomSp_of_strictDegMsh`).

The mesh side is generic in a predicate `R` on truss maps:

* `MeshTower.PredHomSp` (the maps whose `ETrs` satisfies `R`), `MeshTower.PredFib`,
  **`MeshTower.isLocallyConstant_etrsPred`** (for `R` rigid: comparable maps satisfying `R` are
  equal; DD Prop 4.80 with Lemma 2.224), **`MeshTower.nonempty_homotopyRel_predFib_lc`** and
  `MeshTower.contractibleSpace_predFib_lc` (DD Prop 4.99 via the based form of Prop 4.102; the
  source may be mixed, with locally compact stage totals).
* `n`-meshes: `NMesh.PredTrussHom` (discrete), `NMesh.etrsPredMap`,
  **`NMesh.contractibleSpace_predFib_mixed_full`**, **`NMesh.etrsPredMap_homotopyEquiv`**,
  `NMesh.zerothHomotopyPredEquiv`, `NMesh.subsingleton_homotopyGroup_pred`, bundled as
  `NMesh.PredWeakEquivMixed` with **`NMesh.predWeakEquivMixed`** (monotone regular ends of the
  entrance path trusses below the top, `HasLCTotals`), **`NMesh.predWeakEquivMixed_of_allRegEndsMono`**
  (no local compactness hypothesis) and **`NMesh.predWeakEquivMixed_one`** (all 1-meshes).
* The three rigid classes: singular maps with regular open ends (`NMesh.rigid_singEndReg`), regular
  maps with singular closed ends (`NMesh.rigid_regEndSing`), balanced maps (`NMesh.rigid_balanced`).
  Bundled: **`meshMixedWeakEquiv`**, **`meshMixedWeakEquivMono`** and **`meshMixedWeakEquivOne`**.
  For closed sources the first class is all singular maps (`NMesh.isEndReg_of_isClosedTower`), for
  open sources the second class is all regular maps (`NMesh.isEndSing_of_isOpenTower`), so these
  recover the shape of DD Thm 4.69 in both cases.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Truss

universe u v

/-! ### Endpoint conditions and rigidity for 1-truss maps -/

namespace OneTrussStr.Hom

variable {T : Type u} [PartialOrder T] {S : Type u} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S}

/-- A 1-truss map **sends regular ends to regular elements**: each frame end of the source that is
regular (an open end of the fibre) goes to a regular element. -/
def IsEndReg (F : Hom X Y) : Prop := ∀ a, X.IsEnd a → X.dim a = 1 → Y.dim (F.toFun a) = 1

/-- A 1-truss map **sends singular ends to singular elements**: each frame end of the source that is
singular (a closed end of the fibre) goes to a singular element. -/
def IsEndSing (F : Hom X Y) : Prop := ∀ a, X.IsEnd a → X.dim a = 0 → Y.dim (F.toFun a) = 0

theorem IsRegular.isEndReg {F : Hom X Y} (hF : F.IsRegular) : F.IsEndReg := fun a _ ha ↦ hF a ha

theorem IsSingular.isEndSing {F : Hom X Y} (hF : F.IsSingular) : F.IsEndSing :=
  fun a _ ha ↦ hF a ha

/-- Out of a closed 1-truss every map sends regular ends to regular elements: there are none. -/
theorem isEndReg_of_isClosed (hX : X.IsClosed) (F : Hom X Y) : F.IsEndReg := by
  rintro a (ha | ha) h1
  · obtain ⟨b, hb⟩ := (hX a h1).1
    exact absurd (ha b) ((lt_iff_not_ge (α := X.Fr)).1 hb)
  · obtain ⟨b, hb⟩ := (hX a h1).2
    exact absurd (ha b) ((lt_iff_not_ge (α := X.Fr)).1 hb)

/-- Out of an open 1-truss every map sends singular ends to singular elements: there are none. -/
theorem isEndSing_of_isOpen (hX : X.IsOpen) (F : Hom X Y) : F.IsEndSing := by
  rintro a (ha | ha) h0
  · obtain ⟨b, hb⟩ := (hX a h0).1
    exact absurd (ha b) ((lt_iff_not_ge (α := X.Fr)).1 hb)
  · obtain ⟨b, hb⟩ := (hX a h0).2
    exact absurd (ha b) ((lt_iff_not_ge (α := X.Fr)).1 hb)

/-- A surjection between 1-trusses of the same endpoint type (for instance a degeneracy) sends
regular ends to regular elements. -/
theorem isEndReg_of_sameEnds {F : Hom X Y} (hs : Function.Surjective F.toFun)
    (he : F.SameEnds) : F.IsEndReg :=
  fun a ha h1 ↦ ((sameEnds_iff F hs).1 he a ha).trans h1

/-- **Rigidity for singular maps with regular ends** (DD Lemma 2.223, mixed form): a natural
transformation from a singular map to a map sending regular ends to regular elements is an
identity. The regular elements with frame neighbours on both sides are pinned by those neighbours,
and the others are regular frame ends. -/
theorem eq_of_le_of_isSingular_isEndReg {F G : Hom X Y} (hF : F.IsSingular) (hG : G.IsEndReg)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · exact Y.eq_of_le_of_dim_eq_zero (h b) (hF b hb)
  · by_cases hn : (∃ c, X.FLT c b) ∧ ∃ d, X.FLT b d
    · exact eq_at_of_isSingular hF h hb hn.1 hn.2
    · exact Y.eq_of_le_of_dim_eq_one (h b) (hG b (fEnd_of_not hn) hb)

/-- **Rigidity for regular maps with singular ends** (DD Lemma 2.223, mixed form): a natural
transformation from a map sending singular ends to singular elements to a regular map is an
identity. -/
theorem eq_of_le_of_isEndSing_isRegular {F G : Hom X Y} (hF : F.IsEndSing) (hG : G.IsRegular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · by_cases hn : (∃ c, X.FLT c b) ∧ ∃ d, X.FLT b d
    · exact eq_at_of_isRegular hG h hb hn.1 hn.2
    · exact Y.eq_of_le_of_dim_eq_zero (h b) (hF b (fEnd_of_not hn) hb)
  · exact Y.eq_of_le_of_dim_eq_one (h b) (hG b hb)

end OneTrussStr.Hom

/-! ### Towers -/

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- Regularity of a map over a base map is regularity of every fibre restriction. -/
theorem isRegular_iff_fib (c : HomOver p p' a) : c.IsRegular ↔ ∀ x, (c.fib x).IsRegular := by
  refine ⟨fun h x s hs ↦ ?_, fun h e ↦ ?_⟩
  · have key := h s.1
    rw [Bundle.dim_mk (p := p) s, hs] at key
    rw [← Bundle.dim_mk (p := p') ((c.fib x).toFun s)]
    rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim (c.toFun s.1)) with h0 | h1
    · rw [h0] at key; exact absurd key (by decide)
    · exact h1
  · rcases OneTrussStr.fin2_eq_zero_or_one (p.dim e) with he | he
    · rw [he]; exact Fin.zero_le _
    · have := h (p.proj e) ⟨e, rfl⟩ (by rw [← Bundle.dim_mk (p := p) ⟨e, rfl⟩]; exact he)
      rw [he, ← Bundle.dim_mk (p := p') ((c.fib (p.proj e)).toFun ⟨e, rfl⟩)] at *
      exact this.ge

end Bundle.HomOver

namespace Tower

/-- A map of truss towers **sends regular ends to regular elements** if each of its levels does so
fibrewise. -/
def Hom.IsEndReg : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => (∀ x, (c.fib x).IsEndReg) ∧ Hom.IsEndReg h

/-- A map of truss towers **sends singular ends to singular elements** if each of its levels does
so fibrewise. -/
def Hom.IsEndSing : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => (∀ x, (c.fib x).IsEndSing) ∧ Hom.IsEndSing h

/-- A map of truss towers is **balanced** if it is singular and regular. -/
def Hom.IsBalanced {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'} {α : B →o B'}
    (c : T.Hom T' α) : Prop :=
  c.IsSingular ∧ c.IsRegular

/-- Truss degeneracies send regular ends to regular elements. -/
theorem Hom.IsDegeneracy.isEndReg : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → {c : T.Hom T' α} → c.IsDegeneracy → c.IsEndReg
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨_, _⟩, ⟨hc, hh⟩ =>
    ⟨fun x ↦ OneTrussStr.Hom.isEndReg_of_sameEnds (hc x).2.1 (hc x).2.2,
      Hom.IsDegeneracy.isEndReg hh⟩

/-- Out of a closed truss tower every map sends regular ends to regular elements. -/
theorem Hom.isEndReg_of_isClosed : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → T.IsClosed → (c : T.Hom T' α) → c.IsEndReg
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨hp, ht⟩, ⟨c, h⟩ =>
    ⟨fun x ↦ OneTrussStr.Hom.isEndReg_of_isClosed (hp x) (c.fib x),
      Hom.isEndReg_of_isClosed ht h⟩

/-- Out of an open truss tower every map sends singular ends to singular elements. -/
theorem Hom.isEndSing_of_isOpen : {n : ℕ} → {B B' : PartOrd.{0}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → T.IsOpen → (c : T.Hom T' α) → c.IsEndSing
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨hp, ht⟩, ⟨c, h⟩ =>
    ⟨fun x ↦ OneTrussStr.Hom.isEndSing_of_isOpen (hp x) (c.fib x),
      Hom.isEndSing_of_isOpen ht h⟩

/-- **Rigidity for singular maps with regular ends of towers** (DD Lemma 2.224, mixed form):
compared on every level, a singular map and a map sending regular ends to regular elements over
equal base maps agree on every level. -/
theorem Hom.eqv_of_le_of_isSingular_isEndReg : {n : ℕ} → {B B' : PartOrd.{u}} →
    {T : Tower n B} → {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) →
    a = b → h.LE k → h.IsSingular → k.IsEndReg → h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hab, ⟨hcd, hhk⟩, ⟨hc, hh⟩,
    ⟨hd, hk⟩ => by
    subst hab
    have hc' := (Bundle.HomOver.isSingular_iff_fib c).1 hc
    have key : ∀ e, c.toFun e = d.toFun e := fun e ↦ by
      have := OneTrussStr.Hom.eq_of_le_of_isSingular_isEndReg (hc' (p.proj e)) (hd (p.proj e))
        (fun s ↦ (hcd s.1 : c.toFun s.1 ≤ d.toFun s.1))
      exact congrArg Subtype.val (congrFun this ⟨e, rfl⟩)
    exact ⟨key, Hom.eqv_of_le_of_isSingular_isEndReg h k (OrderHom.ext _ _ (funext key)) hhk hh
      hk⟩

/-- **Rigidity for regular maps with singular ends of towers** (DD Lemma 2.224, mixed form). -/
theorem Hom.eqv_of_le_of_isEndSing_isRegular : {n : ℕ} → {B B' : PartOrd.{u}} →
    {T : Tower n B} → {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) →
    a = b → h.LE k → h.IsEndSing → k.IsRegular → h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hab, ⟨hcd, hhk⟩, ⟨hc, hh⟩,
    ⟨hd, hk⟩ => by
    subst hab
    have hd' := (Bundle.HomOver.isRegular_iff_fib d).1 hd
    have key : ∀ e, c.toFun e = d.toFun e := fun e ↦ by
      have := OneTrussStr.Hom.eq_of_le_of_isEndSing_isRegular (hc (p.proj e)) (hd' (p.proj e))
        (fun s ↦ (hcd s.1 : c.toFun s.1 ≤ d.toFun s.1))
      exact congrArg Subtype.val (congrFun this ⟨e, rfl⟩)
    exact ⟨key, Hom.eqv_of_le_of_isEndSing_isRegular h k (OrderHom.ext _ _ (funext key)) hhk hh
      hk⟩

/-- **Rigidity for balanced maps of towers** (DD Lemma 2.224, balanced case; only the singularity
of the smaller map and the regularity of the larger one are used). -/
theorem Hom.eqv_of_le_of_isBalanced : {n : ℕ} → {B B' : PartOrd.{u}} →
    {T : Tower n B} → {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) →
    a = b → h.LE k → h.IsSingular → k.IsRegular → h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hab, ⟨hcd, hhk⟩, ⟨hc, hh⟩,
    ⟨hd, hk⟩ => by
    subst hab
    have hc' := (Bundle.HomOver.isSingular_iff_fib c).1 hc
    have hd' := (Bundle.HomOver.isRegular_iff_fib d).1 hd
    have key : ∀ e, c.toFun e = d.toFun e := fun e ↦ by
      have := OneTrussStr.Hom.eq_of_le_of_isBalanced (hc' (p.proj e)) (hd' (p.proj e))
        (fun s ↦ (hcd s.1 : c.toFun s.1 ≤ d.toFun s.1))
      exact congrArg Subtype.val (congrFun this ⟨e, rfl⟩)
    exact ⟨key, Hom.eqv_of_le_of_isBalanced h k (OrderHom.ext _ _ (funext key)) hhk hh hk⟩

theorem Hom.eq_of_le_of_isSingular_isEndReg {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B}
    {T' : Tower n B'} {α : B →o B'} {h k : T.Hom T' α} (hle : h ≤ k) (hh : h.IsSingular)
    (hk : k.IsEndReg) : h = k :=
  Hom.eq_of_eqv _ _ (Hom.eqv_of_le_of_isSingular_isEndReg h k rfl hle hh hk)

theorem Hom.eq_of_le_of_isEndSing_isRegular {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B}
    {T' : Tower n B'} {α : B →o B'} {h k : T.Hom T' α} (hle : h ≤ k) (hh : h.IsEndSing)
    (hk : k.IsRegular) : h = k :=
  Hom.eq_of_eqv _ _ (Hom.eqv_of_le_of_isEndSing_isRegular h k rfl hle hh hk)

theorem Hom.eq_of_le_of_isBalanced {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B}
    {T' : Tower n B'} {α : B →o B'} {h k : T.Hom T' α} (hle : h ≤ k) (hh : h.IsBalanced)
    (hk : k.IsBalanced) : h = k :=
  Hom.eq_of_eqv _ _ (Hom.eqv_of_le_of_isBalanced h k rfl hle hh.1 hk.2)

end Tower

end FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Maps of mesh towers whose entrance path truss maps satisfy a predicate -/

namespace MeshTower

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- The maps of mesh towers whose entrance path truss maps satisfy `R`. -/
def PredHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (R : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos → Prop) : Set (HomSp T T' f) :=
  etrsSp hT hT' ⁻¹' {c | R c}

/-- The fibre of the entrance path truss functor on `PredHomSp` over a truss map. -/
def PredFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (R : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos → Prop)
    (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) : Set (PredHomSp hT hT' R) :=
  {e | etrsSp hT hT' e.1 = c}

/-- **The entrance path truss functor is locally constant on maps whose entrance path truss maps
lie in a rigid class** (DD Prop 4.80 with Lemma 2.224): comparable truss maps satisfying `R` are
equal. -/
theorem isLocallyConstant_etrsPred [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) (R : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos → Prop)
    (hR : ∀ a b, R a → R b → a ≤ b → a = b) :
    IsLocallyConstant fun e : PredHomSp (f := f) hT hT' R ↦ etrsSp hT hT' e.1 :=
  isLocallyConstant_of_rigid _ (eventually_etrsSp_le hT hT') _
    fun a ha b hb hab ↦ hR a b ha hb hab

/-- Mesh degeneracies have entrance path truss maps that are singular with regular ends. -/
theorem mem_predHomSp_of_degMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (e : DegMshHomSp T T' f) :
    (⟨e.1, degMshHomSp_subset T T' f e.2⟩ : HomSp T T' f) ∈
      PredHomSp hT hT' fun c ↦ c.IsSingular ∧ c.IsEndReg :=
  ⟨(etrsDegMsh_isDegeneracy hT hT' e).isSingular, (etrsDegMsh_isDegeneracy hT hT' e).isEndReg⟩

/-- Mesh degeneracies in DD's sense (with the interval-strata clause) have entrance path truss
maps that are singular with regular ends. -/
theorem mem_predHomSp_of_strictDegMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (e : StrictDegMshHomSp T T' f) :
    (⟨e.1, degMshHomSp_subset T T' f (strictDegMshHomSp_subset T T' f e.2)⟩ : HomSp T T' f) ∈
      PredHomSp hT hT' fun c ↦ c.IsSingular ∧ c.IsEndReg :=
  mem_predHomSp_of_degMsh hT hT' ⟨e.1, strictDegMshHomSp_subset T T' f e.2⟩

/-- **The fibres of the entrance path truss functor on `PredHomSp` contract onto each of their
points, fixing that point** (DD Prop 4.99 via the based form of Prop 4.102), when the source has
locally compact stage totals and partial cellular models of its bases by lower sets and the target
is a mesh bundle tower with singular limits. The source may be mixed, and `R` is arbitrary: the
lift keeps the stratum of every image point, hence the entrance path truss map. -/
theorem nonempty_homotopyRel_predFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (R : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos → Prop)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) :
    ∀ x₀ : PredFib hTf hT'f R c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := PredFib hTf hT'f R c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsSp_eq _ _ x.1.1 (wit x) (hwit x)).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1.1 := funext fun x ↦ hwit x
    rw [this]
    exact continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hk := Hom.isContFam_of_continuous_lc hT wit hcont
  have hf : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hf' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -⟩ := exists_liftP_rel hC hB' hL' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hf (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hf' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hR₀ : R c := by
    have h := x₀.1.2
    change R (etrsSp hTf hT'f x₀.1.1) at h
    rwa [show etrsSp hTf hT'f x₀.1.1 = c from x₀.2] at h
  have hmem : ∀ p, (H p).data ∈ HomSp T T' f := fun p ↦ ⟨H p, rfl⟩
  have hetrs : ∀ p, etrsSp hTf hT'f ⟨_, hmem p⟩ = c := fun p ↦
    (etrsSp_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  have hmemR : ∀ p, (⟨_, hmem p⟩ : HomSp T T' f) ∈ PredHomSp hTf hT'f R := fun p ↦ by
    change R (etrsSp hTf hT'f ⟨_, hmem p⟩)
    rw [hetrs p]
    exact hR₀
  let G : X × unitInterval → X := fun p ↦ ⟨⟨⟨_, hmem p⟩, hmemR p⟩, hetrs p⟩
  have hG : Continuous G :=
    (((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x))))
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀))))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).trans (congrArg (fun y : X ↦ y.1.1.1) hx.symm)))))

/-- **Nonempty fibres of the entrance path truss functor on `PredHomSp` are contractible**, under
the hypotheses of `nonempty_homotopyRel_predFib_lc`. -/
theorem contractibleSpace_predFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (R : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos → Prop)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) (hne : (PredFib hTf hT'f R c).Nonempty) :
    ContractibleSpace (PredFib hTf hT'f R c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_predFib_lc hT hC hB' hL' hTf hT'f R c ⟨x₀, hx₀⟩
  have : Nonempty (PredFib hTf hT'f R c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

end MeshTower

/-! ### `n`-meshes -/

namespace NMesh

universe w'

variable {n : ℕ}

section Pred

variable (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
  (R : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id → Prop)
  (hR : ∀ a b, R a → R b → a ≤ b → a = b)

/-- The maps `M → M'` of `n`-meshes with singular limits whose entrance path truss maps satisfy
`R`. -/
abbrev PredHomSp : Set (MeshTower.HomSp M M' (StratMap.id pointStrat)) :=
  MeshTower.PredHomSp (f := StratMap.id pointStrat)
    (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
    (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') R

/-- The maps of entrance path trusses satisfying `R`, as a discrete space. -/
def PredTrussHom : Type :=
  {c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id // R c}

instance : TopologicalSpace (PredTrussHom M M' hM hM' hL hL' R) := ⊥

instance : DiscreteTopology (PredTrussHom M M' hM hM' hL hL' R) := ⟨rfl⟩

include hR in
/-- `ETrs` is locally constant on `PredHomSp` for `R` rigid. -/
theorem isLocallyConstant_etrsPred :
    IsLocallyConstant fun e : PredHomSp M M' hM hM' hL hL' R ↦
      MeshTower.etrsSp (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
        (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') e.1 :=
  MeshTower.isLocallyConstant_etrsPred _ _ (f := StratMap.id pointStrat) R hR

include hR in
/-- The entrance path truss functor on `PredHomSp`, into the discrete space of truss maps
satisfying `R`; continuous for `R` rigid (`MeshTower.isLocallyConstant_etrsPred`). -/
def etrsPredMap : C(PredHomSp M M' hM hM' hL hL' R, PredTrussHom M M' hM hM' hL hL' R) where
  toFun e := ⟨MeshTower.etrsSp _ _ e.1, e.2⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (isLocallyConstant_etrsPred M M' hM hM' hL hL' R hR).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsPredMap (d : PredTrussHom M M' hM hM' hL hL' R) :
    etrsPredMap M M' hM hM' hL hL' R hR ⁻¹' {d} =
      MeshTower.PredFib (f := StratMap.id pointStrat) _ _ R d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

variable (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
  (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
  (hLC : M.HasLCTotals)

include hU hU' hLC in
/-- **Weak faithfulness and fullness of `ETrs` on `PredHomSp` for mixed `n`-meshes** (DD Prop 4.99
via Prop 4.102, with the fullness of `etrsFull_of_regEndsMono`): over every truss map satisfying
`R`, the fibre is nonempty and contractible. -/
theorem contractibleSpace_predFib_mixed_full
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : R c) :
    (MeshTower.PredFib (f := StratMap.id pointStrat) _ _ R c).Nonempty ∧
      ContractibleSpace (MeshTower.PredFib (f := StratMap.id pointStrat) _ _ R c) := by
  obtain ⟨h, he⟩ := etrsFull_of_regEndsMono M M' hM hM' hL hL' hU hU' c
  have h1 : MeshTower.etrsSp (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
      (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')
      (⟨h.data, h, rfl⟩ : MeshTower.HomSp M M' (StratMap.id pointStrat)) = c :=
    (MeshTower.etrsSp_eq _ _ _ h rfl).trans he
  have hmem : (⟨h.data, h, rfl⟩ : MeshTower.HomSp M M' (StratMap.id pointStrat)) ∈
      PredHomSp M M' hM hM' hL hL' R := by
    change R (MeshTower.etrsSp _ _ _)
    rw [h1]
    exact hc
  have hne : (MeshTower.PredFib (f := StratMap.id pointStrat) _ _ R c).Nonempty :=
    ⟨⟨_, hmem⟩, h1⟩
  exact ⟨hne, MeshTower.contractibleSpace_predFib_lc hLC (M.hasPCells_of_regEndsMono hM hL hU)
    hM' hL' _ _ R c hne⟩

include hU hU' hLC in
/-- **`PredHomSp` is homotopy equivalent, through `ETrs`, to the discrete set of truss maps
satisfying `R`**, for `R` rigid, under the hypotheses of `contractibleSpace_predFib_mixed_full`. -/
theorem etrsPredMap_homotopyEquiv : ∃ g : C(PredTrussHom M M' hM hM' hL hL' R,
      PredHomSp M M' hM hM' hL hL' R),
    (g.comp (etrsPredMap M M' hM hM' hL hL' R hR)).Homotopic (ContinuousMap.id _) ∧
      ((etrsPredMap M M' hM hM' hL hL' R hR).comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_predFib_mixed_full M M' hM hM' hL hL' R hU hU' hLC d.1 d.2).2
    exact (Homeomorph.setCongr
      (preimage_etrsPredMap M M' hM hM' hL hL' R hR d)).contractibleSpace

/-- **The path components of `PredHomSp` are the truss maps satisfying `R`**, for `R` rigid, under
the hypotheses of `contractibleSpace_predFib_mixed_full`. -/
def zerothHomotopyPredEquiv :
    ZerothHomotopy (PredHomSp M M' hM hM' hL hL' R) ≃ PredTrussHom M M' hM hM' hL hL' R :=
  zerothHomotopyEquivOfFibres (etrsPredMap M M' hM hM' hL hL' R hR)
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ :=
        contractibleSpace_predFib_mixed_full M M' hM hM' hL hL' R hU hU' hLC d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_predFib_mixed_full M M' hM hM' hL hL' R hU hU' hLC _
        (etrsPredMap M M' hM hM' hL hL' R hR b).2).2
      have ha : a ∈ MeshTower.PredFib (f := StratMap.id pointStrat) _ _ R
          (etrsPredMap M M' hM hM' hL hL' R hR b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.PredFib _ _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyPredEquiv_mk (e : PredHomSp M M' hM hM' hL hL' R) :
    zerothHomotopyPredEquiv M M' hM hM' hL hL' R hR hU hU' hLC (ZerothHomotopy.mk e) =
      etrsPredMap M M' hM hM' hL hL' R hR e := rfl

include hR hU hLC in
/-- **All homotopy groups of `PredHomSp` vanish**, at every base point and in every positive
dimension, for `R` rigid, when the source has monotone regular ends and locally compact stage
totals. -/
theorem subsingleton_homotopyGroup_pred (N : Type w') [Nonempty N]
    (e : PredHomSp M M' hM hM' hL hL' R) :
    Subsingleton (HomotopyGroup N (PredHomSp M M' hM hM' hL hL' R) e) := by
  have hx : e ∈ MeshTower.PredFib (f := StratMap.id pointStrat) _ _ R
      (MeshTower.etrsSp (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
        (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') e.1) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_predFib_lc hLC
    (M.hasPCells_of_regEndsMono hM hL hU) hM' hL' _ _ R _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsPredMap M M' hM hM' hL hL' R hR).continuous
    hx (fun y hy ↦ congrArg Subtype.val hy) N

/-- **`ETrs` on `PredHomSp` is a weak equivalence onto the truss maps satisfying `R`**: the map
`ETrs` into the discrete set of truss maps satisfying `R` is a homotopy equivalence and a bijection
on path components, and all homotopy groups of positive dimension vanish. -/
def PredWeakEquivMixed : Prop :=
  (∃ g : C(PredTrussHom M M' hM hM' hL hL' R, PredHomSp M M' hM hM' hL hL' R),
    (g.comp (etrsPredMap M M' hM hM' hL hL' R hR)).Homotopic (ContinuousMap.id _) ∧
      ((etrsPredMap M M' hM hM' hL hL' R hR).comp g).Homotopic (ContinuousMap.id _)) ∧
  (∃ E : ZerothHomotopy (PredHomSp M M' hM hM' hL hL' R) ≃ PredTrussHom M M' hM hM' hL hL' R,
    ∀ e, E (ZerothHomotopy.mk e) = etrsPredMap M M' hM hM' hL hL' R hR e) ∧
  ∀ (N : Type) [Nonempty N] (e : PredHomSp M M' hM hM' hL hL' R),
    Subsingleton (HomotopyGroup N (PredHomSp M M' hM hM' hL hL' R) e)

include hU hU' hLC in
/-- **`ETrs` on maps of mixed `n`-meshes whose entrance path truss maps lie in a rigid class is a
weak equivalence onto that class**, when the entrance path trusses have monotone regular ends below
the top and the source has locally compact stage totals. -/
theorem predWeakEquivMixed : PredWeakEquivMixed M M' hM hM' hL hL' R hR :=
  ⟨etrsPredMap_homotopyEquiv M M' hM hM' hL hL' R hR hU hU' hLC,
    ⟨zerothHomotopyPredEquiv M M' hM hM' hL hL' R hR hU hU' hLC, fun _ ↦ rfl⟩,
    fun N _ e ↦ subsingleton_homotopyGroup_pred M M' hM hM' hL hL' R hR hU hLC N e⟩

omit hU in
include hU' in
/-- **`ETrs` on maps in a rigid class is a weak equivalence for mixed `n`-meshes whose source has
monotone open ends at every stage**: no local compactness hypothesis. -/
theorem predWeakEquivMixed_of_allRegEndsMono (hRm : M.AllRegEndsMono) :
    PredWeakEquivMixed M M' hM hM' hL hL' R hR :=
  predWeakEquivMixed M M' hM hM' hL hL' R hR (regEndsMono_etrs_of_allRegEndsMono M hM hL hRm) hU'
    (M.hasLCTotals_of_allRegEndsMono hM hRm)

/-- Singular maps sending regular ends to regular elements form a rigid class. -/
theorem rigid_singEndReg :
    ∀ a b : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id,
      (a.IsSingular ∧ a.IsEndReg) → (b.IsSingular ∧ b.IsEndReg) → a ≤ b → a = b :=
  fun _ _ ha hb hab ↦ Tower.Hom.eq_of_le_of_isSingular_isEndReg hab ha.1 hb.2

/-- Regular maps sending singular ends to singular elements form a rigid class. -/
theorem rigid_regEndSing :
    ∀ a b : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id,
      (a.IsRegular ∧ a.IsEndSing) → (b.IsRegular ∧ b.IsEndSing) → a ≤ b → a = b :=
  fun _ _ ha hb hab ↦ Tower.Hom.eq_of_le_of_isEndSing_isRegular hab ha.2 hb.1

/-- Balanced maps form a rigid class. -/
theorem rigid_balanced :
    ∀ a b : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id,
      a.IsBalanced → b.IsBalanced → a ≤ b → a = b :=
  fun _ _ ha hb hab ↦ Tower.Hom.eq_of_le_of_isBalanced hab ha hb

/-- **For a closed source, the first rigid class is all singular maps**: every map out of the
entrance path truss of a closed `n`-mesh sends regular ends to regular elements. -/
theorem isEndReg_of_isClosedTower (hc : M.IsClosedTower)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    c.IsEndReg :=
  Tower.Hom.isEndReg_of_isClosed (isClosed_ETrsGen M hc) c

/-- **For an open source, the second rigid class is all regular maps**: every map out of the
entrance path truss of an open `n`-mesh sends singular ends to singular elements. -/
theorem isEndSing_of_isOpenTower (ho : M.IsOpenTower)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    c.IsEndSing :=
  Tower.Hom.isEndSing_of_isOpen (isOpen_ETrsGen M ho _) c

end Pred

section One

variable (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
  (R : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id → Prop)
  (hR : ∀ a b, R a → R b → a ≤ b → a = b)

/-- **`ETrs` on maps of 1-meshes of any end types in a rigid class is a weak equivalence onto that
class.** -/
theorem predWeakEquivMixed_one : PredWeakEquivMixed M M' hM hM' hL hL' R hR :=
  predWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' R hR (Tower.regEndsMono_one _)
    M.allRegEndsMono_one

end One

end NMesh

/-- **`ETrs` on maps of mixed `n`-meshes is a weak equivalence on the three rigid classes**: for
`n`-meshes `M`, `M'` with singular limits whose entrance path trusses have monotone regular ends
below the top, when the stage totals of `M` are locally compact, the map `ETrs` from the space of
maps `M → M'` whose entrance path truss maps are (1) singular and send regular ends to regular
elements, (2) regular and send singular ends to singular elements, or (3) balanced, to the discrete
set of such truss maps, is a homotopy equivalence and a bijection on path components, and all
homotopy groups of positive dimension vanish. For closed `M`, class (1) is all singular maps; for
open `M`, class (2) is all regular maps. -/
def MeshMixedWeakEquiv (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    M.HasLCTotals →
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_singEndReg M M' hM hM' hL hL') ∧
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_regEndSing M M' hM hM' hL hL') ∧
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_balanced M M' hM hM' hL hL')

/-- `ETrs` on maps of mixed `n`-meshes is a weak equivalence on the three rigid classes. -/
theorem meshMixedWeakEquiv (n : ℕ) : MeshMixedWeakEquiv n := fun M M' hM hM' hL hL' hU hU' hLC ↦
  ⟨NMesh.predWeakEquivMixed M M' hM hM' hL hL' _ _ hU hU' hLC,
    NMesh.predWeakEquivMixed M M' hM hM' hL hL' _ _ hU hU' hLC,
    NMesh.predWeakEquivMixed M M' hM hM' hL hL' _ _ hU hU' hLC⟩

/-- **`ETrs` on maps of mixed `n`-meshes is a weak equivalence on the three rigid classes when the
source has monotone open ends at every stage**, with no local compactness hypothesis. -/
def MeshMixedWeakEquivMono (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), M.AllRegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_singEndReg M M' hM hM' hL hL') ∧
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_regEndSing M M' hM hM' hL hL') ∧
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_balanced M M' hM hM' hL hL')

/-- `ETrs` on maps of mixed `n`-meshes with monotone open ends is a weak equivalence on the three
rigid classes. -/
theorem meshMixedWeakEquivMono (n : ℕ) : MeshMixedWeakEquivMono n :=
  fun M M' hM hM' hL hL' hRm hU' ↦
    ⟨NMesh.predWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' _ _ hU' hRm,
      NMesh.predWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' _ _ hU' hRm,
      NMesh.predWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' _ _ hU' hRm⟩

/-- **`ETrs` on maps of 1-meshes of any end types is a weak equivalence on the three rigid
classes.** -/
def MeshMixedWeakEquivOne : Prop :=
  ∀ (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_singEndReg M M' hM hM' hL hL') ∧
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_regEndSing M M' hM hM' hL hL') ∧
    NMesh.PredWeakEquivMixed M M' hM hM' hL hL' _ (NMesh.rigid_balanced M M' hM hM' hL hL')

/-- `ETrs` on maps of 1-meshes is a weak equivalence on the three rigid classes. -/
theorem meshMixedWeakEquivOne : MeshMixedWeakEquivOne := fun M M' hM hM' hL hL' ↦
  ⟨NMesh.predWeakEquivMixed_one M M' hM hM' hL hL' _ _,
    NMesh.predWeakEquivMixed_one M M' hM hM' hL hL' _ _,
    NMesh.predWeakEquivMixed_one M M' hM hM' hL hL' _ _⟩

end FCT.Mesh
