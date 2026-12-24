module

public import FCT.ManifoldDiagram.CornerCone
public import FCT.ManifoldDiagram.BraceBridge
public import FCT.ManifoldDiagram.CellConical

/-!
# Corner star charts from star meshes

Rebasing corner cones, endpoint-preserving coarsenings of local braces, and the assembly of
corner star charts (MD arXiv:2208.13758, Thm. 2.3.8, "compact combinatorially conical ⇒ compact
framed conical").

The stratified neighbourhood of a cell `y` lives over `Iic (proj y)`, while corner charts
(`NMesh.HasCornerStarChart`) take corner cones over the point.  Rebasing is pulling back along an
order isomorphism, and corner trusses commute with pullbacks:

* `OneTrussStr.ofOrderIsoIso`, `Bundle.IsPointRegular.pullback`, `Bundle.IsHalfOpen.pullback`,
  **`Bundle.IsCorner.pullback`**: corner bundles pull back to corner bundles.
* **`LSTower.exists_isIso_cornerCons_pull`**, **`exists_isIso_cornerShift_pull`**,
  **`exists_isIso_cornerUnit_pull`**: `(𝕋^σ × U).pull G ≅ 𝕋^σ × U.pull G` and
  `(𝕋^σ_K).pull G ≅ 𝕋^σ_{K ∘ G}`, for any monotone `G`.
* `STower.isFibOpen_pull`, `IsStratOpenCone.pull`, `IsPointCone.comp`: along an
  order-reflecting surjection (an order isomorphism, say).
* **`LSTower.IsCornerCone.pull`**: corner cones pull back to corner cones along
  order-reflecting surjections.

The closed analogue of the coarsening of a star onto the normal form of the local brace needs the
restriction of an endpoint-preserving coarsening to local braces to stay endpoint-preserving:

* **`Bundle.isSE_of_isSE_restrict`**: a singular end of a fibre of the local brace is a singular
  end of the ambient fibre (the regular neighbours of a singular element lie below it).
* `Bundle.HomOver.IsEndPres.restrict`, `STower.IsEPCoarsening.localBraceOver`, and
  **`LSTower.Coarsening.IsEP.localBraceOver`**.
* `STower.IsEPCOver.lift`, **`Tower.exists_isEPCoarsening_pull_of_braceIso`**: a coarsening of a
  labelled local brace transports to any tower isomorphic to the brace.

The labels of the stratified neighbourhood are components of strata, which refine the labels of
the diagram without matching them exactly; so the charts are taken with refining labels:

* `CompactFramedConicalAt.of_refines`, **`NMesh.HasRefinedCornerStarChart`** (refinement plus
  conservativity along the cell order), `exists_cellOf_le_of_mem_closure`, and
  **`compactFramedConicalAt_of_hasRefinedCornerStarChart`**.

Assembly.  The analytic input, a star mesh of the cell of a point, is isolated as the explicit
hypothesis **`NMesh.HasStarMesh`**:

* **`hasRefinedCornerStarChart_of_hasStarMesh`**: a star mesh at a compact combinatorially
  conical cell gives a corner star chart with refining labels.
* **`IsClosedNormalizedOf.compactFramedConicalAt_of_hasStarMesh`**: compact combinatorial manifold
  diagrams are compact framed conical (MD Thm. 2.3.8), given star meshes of closed bundle meshes.
* `hasStarMesh_of_isOpenTower`, `compactFramedConicalAt_of_isOpenTower_of_hasRefinedChart`: open
  meshes have star meshes (the shrunk star `starMesh`), so the hypothesis holds there.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Corner bundles pull back to corner bundles -/

/-- A 1-truss is isomorphic to its transport along an order isomorphism. -/
def OneTrussStr.ofOrderIsoIso {T T' : Type*} [PartialOrder T] [PartialOrder T']
    (X : OneTrussStr T) (e : T' ≃o T) : (X.ofOrderIso e).Iso X where
  toOrderIso := e
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

namespace Bundle

variable {B B' E : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E]

/-- Dimensions in a pullback are dimensions in the bundle. -/
lemma pullback_dim (p : Bundle B E) (G : B' →o B) (z : PullTotal p G) :
    (p.pullback G).dim z = p.dim z.1.2 :=
  p.dim_eq_fibre ⟨z.1.2, z.2.symm⟩

/-- **Point-regular bundles pull back to point-regular bundles.** -/
lemma IsPointRegular.pullback {p : Bundle B E} (hp : p.IsPointRegular) (G : B' →o B) :
    (p.pullback G).IsPointRegular := by
  refine ⟨fun x' => ⟨fun a b => ?_⟩, fun z => ?_⟩
  · exact (pullFibreIso G p x').injective
      ((hp.subsingleton (G x')).elim (pullFibreIso G p x' a) (pullFibreIso G p x' b))
  · rw [pullback_dim]
    exact hp.dim_eq_one _

/-- **Half-open bundles pull back to half-open bundles.** -/
lemma IsHalfOpen.pullback {d : Fin 2} {p : Bundle B E} (hp : p.IsHalfOpen d) (G : B' →o B) :
    (p.pullback G).IsHalfOpen d := fun x' => by
  obtain ⟨φ⟩ := hp (G x')
  exact ⟨(OneTrussStr.ofOrderIsoIso _ _).trans φ⟩

/-- **Corner bundles pull back to corner bundles.** -/
lemma IsCorner.pullback {B B' : PartOrd.{u}} {c : Corner} {p : Bundle B E} (hp : p.IsCorner c)
    (G : B' →o B) :
    (p.pullback G).IsCorner c := by
  cases c with
  | mid => exact IsPointRegular.pullback hp G
  | lo => exact IsHalfOpen.pullback hp G
  | hi => exact IsHalfOpen.pullback hp G

end Bundle

/-! ### Corner trusses commute with pullbacks -/

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Pullbacks keep fibrewise openness.** -/
theorem isFibOpen_pull : ∀ {k : ℕ} {F : PartOrd.{u}} (U : STower B k F) (G : B' →o B),
    U.IsFibOpen → (U.pull G).IsFibOpen
  | 0, _, base, _, _ => trivial
  | _ + 1, _, snoc U _, G, h =>
    And.intro (isFibOpen_pull U G (And.left h))
      fun _ => (OneTrussStr.isOpen_ofOrderIso _).2 ((And.right h) _)

end STower

namespace LSTower

variable {B B' : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {m n : ℕ}

/-- Pullbacks along equal maps are isomorphic. -/
lemma exists_isIso_pull_congr (A : LSTower B m C) {G G' : B' →o B} (h : G = G') :
    ∃ c : Coarsening (A.pull G) (A.pull G'), c.IsIso := by
  subst h
  exact ⟨Coarsening.id _, Coarsening.isIso_id _⟩

/-- **Pullbacks keep isomorphisms.** -/
lemma Coarsening.IsIso.exists_pull {A D : LSTower B m C} {c : Coarsening A D} (hc : c.IsIso)
    (G : B' →o B) : ∃ c' : Coarsening (A.pull G) (D.pull G), c'.IsIso := by
  obtain ⟨d, -, -⟩ := hc
  obtain ⟨c', -⟩ := c.exists_pull G
  obtain ⟨d', -⟩ := d.exists_pull G
  exact exists_isIso_of_nonempty ⟨c'⟩ ⟨d'⟩

/-- `A.pull (G ∘ H) ≅ (A.pull G).pull H`. -/
lemma exists_isIso_pullComp_symm {B'' : PartOrd.{u}} (A : LSTower B m C) (G : B' →o B)
    (H : B'' →o B') : ∃ c : Coarsening (A.pull (G.comp H)) ((A.pull G).pull H), c.IsIso := by
  obtain ⟨c, hc⟩ := exists_pullComp A G H
  exact hc.exists_inv

/-- **Corner levels commute with pullbacks**: `(𝕋^c × A).pull G ≅ 𝕋^c × A.pull G`. -/
theorem exists_isIso_cornerCons_pull (c : Corner) (A : LSTower B m C) (G : B' →o B) :
    ∃ g : Coarsening ((cornerCons c A).pull G) (cornerCons c (A.pull G)), g.IsIso := by
  cases c with
  | mid =>
    obtain ⟨g₁, hg₁⟩ := exists_isIso_pull_cons (Bundle.unit B) A G
    have hp : ((Bundle.unit B).pullback G).IsCorner .mid :=
      (Bundle.isPointRegular_unit B).pullback G
    obtain ⟨k₁, hk₁⟩ := A.exists_isIso_pull_congr (G := (Bundle.unit B).pullSndP G)
      (G' := G.comp ((Bundle.unit B).pullback G).proj)
      (OrderHom.ext _ _ (funext fun z => z.2.symm))
    obtain ⟨k₂, hk₂⟩ := exists_isIso_pullComp_symm (B'' := PartOrd.of (Bundle.PullTotal (Bundle.unit B) G)) A G
      ((Bundle.unit B).pullback G).proj
    obtain ⟨g₂, hg₂⟩ := exists_isIso_cornerCons hp ⟨k₁.comp k₂, hk₁.comp hk₂⟩
    exact ⟨g₁.comp g₂, hg₁.comp hg₂⟩
  | lo =>
    obtain ⟨g₁, hg₁⟩ := exists_isIso_pull_cons (halfBundle 0 B) (A.pull (halfProj 0 B)) G
    have hp : ((halfBundle 0 B).pullback G).IsCorner .lo :=
      (Bundle.isHalfOpen_halfBundle (B := B) 0).pullback G
    obtain ⟨k₀, hk₀⟩ := exists_pullComp (E'' := PartOrd.of (Bundle.PullTotal (halfBundle 0 B) G)) A
      (halfProj 0 B) ((halfBundle 0 B).pullSndP G)
    obtain ⟨k₁, hk₁⟩ := A.exists_isIso_pull_congr
      (G := (halfProj 0 B).comp ((halfBundle 0 B).pullSndP G))
      (G' := G.comp ((halfBundle 0 B).pullback G).proj)
      (OrderHom.ext _ _ (funext fun z => z.2.symm))
    obtain ⟨k₂, hk₂⟩ := exists_isIso_pullComp_symm (B'' := PartOrd.of (Bundle.PullTotal (halfBundle 0 B) G)) A G
      ((halfBundle 0 B).pullback G).proj
    obtain ⟨g₂, hg₂⟩ := exists_isIso_cornerCons hp ⟨k₀.comp (k₁.comp k₂), hk₀.comp (hk₁.comp hk₂)⟩
    exact ⟨g₁.comp g₂, hg₁.comp hg₂⟩
  | hi =>
    obtain ⟨g₁, hg₁⟩ := exists_isIso_pull_cons (halfBundle 1 B) (A.pull (halfProj 1 B)) G
    have hp : ((halfBundle 1 B).pullback G).IsCorner .hi :=
      (Bundle.isHalfOpen_halfBundle (B := B) 1).pullback G
    obtain ⟨k₀, hk₀⟩ := exists_pullComp (E'' := PartOrd.of (Bundle.PullTotal (halfBundle 1 B) G)) A
      (halfProj 1 B) ((halfBundle 1 B).pullSndP G)
    obtain ⟨k₁, hk₁⟩ := A.exists_isIso_pull_congr
      (G := (halfProj 1 B).comp ((halfBundle 1 B).pullSndP G))
      (G' := G.comp ((halfBundle 1 B).pullback G).proj)
      (OrderHom.ext _ _ (funext fun z => z.2.symm))
    obtain ⟨k₂, hk₂⟩ := exists_isIso_pullComp_symm (B'' := PartOrd.of (Bundle.PullTotal (halfBundle 1 B) G)) A G
      ((halfBundle 1 B).pullback G).proj
    obtain ⟨g₂, hg₂⟩ := exists_isIso_cornerCons hp ⟨k₀.comp (k₁.comp k₂), hk₀.comp (hk₁.comp hk₂)⟩
    exact ⟨g₁.comp g₂, hg₁.comp hg₂⟩

/-- **Corner products commute with pullbacks**: `(𝕋^σ × U).pull G ≅ 𝕋^σ × U.pull G`. -/
theorem exists_isIso_cornerShift_pull (U : LSTower B (m + 1) C) (G : B' →o B) :
    (k : ℕ) → (σ : Fin k → Corner) →
      ∃ g : Coarsening ((U.cornerShift k σ).pull G) ((U.pull G).cornerShift k σ), g.IsIso
  | 0, _ => ⟨Coarsening.id _, Coarsening.isIso_id _⟩
  | k + 1, σ => by
    obtain ⟨g₁, hg₁⟩ := exists_isIso_cornerCons_pull (σ 0) (U.cornerShift k (Fin.tail σ)) G
    obtain ⟨g₂, hg₂⟩ := exists_isIso_cornerShift_pull U G k (Fin.tail σ)
    obtain ⟨g₃, hg₃⟩ := exists_isIso_cornerCons_of_isIso (σ 0) hg₂
    exact ⟨g₁.comp g₃, hg₁.comp hg₃⟩

/-- **Corner trusses commute with pullbacks**: `(𝕋^σ_K).pull G ≅ 𝕋^σ_{K ∘ G}`. -/
theorem exists_isIso_cornerUnit_pull (K : B ⥤ C) (G : B' →o B) :
    (k : ℕ) → (σ : Fin k → Corner) →
      ∃ g : Coarsening ((cornerUnit K k σ).pull G) (cornerUnit (G.monotone.functor ⋙ K) k σ),
        g.IsIso
  | 0, _ => ⟨⟨OrderHom.id, rfl, rfl⟩, Coarsening.isIso_of_comp_eq_id
      (d := ⟨OrderHom.id, rfl, rfl⟩) (Coarsening.eq_id _)⟩
  | k + 1, σ => by
    obtain ⟨g₁, hg₁⟩ := exists_isIso_cornerCons_pull (σ 0) (cornerUnit K k (Fin.tail σ)) G
    obtain ⟨g₂, hg₂⟩ := exists_isIso_cornerUnit_pull K G k (Fin.tail σ)
    obtain ⟨g₃, hg₃⟩ := exists_isIso_cornerCons_of_isIso (σ 0) hg₂
    exact ⟨g₁.comp g₃, hg₁.comp hg₃⟩

variable {G : B' →o B} (hGr : ∀ a b, G a ≤ G b ↔ a ≤ b) (hGs : Function.Surjective G)
include hGr hGs

/-- **Stratified open cones pull back to stratified open cones** along order-reflecting
surjections. -/
theorem IsStratOpenCone.pull {U : LSTower B m C} (hU : U.IsStratOpenCone) :
    (U.pull G).IsStratOpenCone := by
  obtain ⟨hO, t, ht, h0, hown⟩ := hU
  obtain ⟨t', rfl⟩ := STower.pullMap_surjective U.tower G hGs t
  have hle := STower.pullMap_le_pullMap_iff U.tower G hGr
  refine ⟨STower.isFibOpen_pull _ G hO, t', fun e => (hle _ _).1 (ht _), ?_, fun e he => ?_⟩
  · intro i
    exact (congrFun (STower.dimSig_pull U.tower G t') i).trans (h0 i)
  · have := hown _ he
    exact le_antisymm ((hle _ _).1 this.le) ((hle _ _).1 this.ge)

omit hGr in
/-- **Point cones pull back to point cones** along order-reflecting surjections. -/
theorem IsPointCone.comp {K : B ⥤ C} (hK : IsPointCone K) (hGr : ∀ a b, G a ≤ G b ↔ a ≤ b) :
    IsPointCone (G.monotone.functor ⋙ K) := by
  obtain ⟨b, hb, hown⟩ := hK
  obtain ⟨b', rfl⟩ := hGs b
  refine ⟨b', fun b'' => (hGr _ _).1 (hb _), fun b'' h => ?_⟩
  have := hown _ h
  exact le_antisymm ((hGr _ _).1 this.le) ((hGr _ _).1 this.ge)

/-- **Corner cones pull back to corner cones** along order-reflecting surjections (rebasing
along order isomorphisms, in particular). -/
theorem IsCornerCone.pull {N : LSTower B n C} (hN : N.IsCornerCone) : (N.pull G).IsCornerCone := by
  rcases hN with ⟨σ, K, hK, c, hc⟩ | ⟨m, k, rfl, σ, U, hU, c, hc⟩
  · obtain ⟨c₁, hc₁⟩ := hc.exists_pull G
    obtain ⟨c₂, hc₂⟩ := exists_isIso_cornerUnit_pull K G n σ
    exact .inl ⟨σ, _, hK.comp hGs hGr, c₁.comp c₂, hc₁.comp hc₂⟩
  · obtain ⟨c₁, hc₁⟩ := hc.exists_pull G
    obtain ⟨c₂, hc₂⟩ := exists_isIso_cornerShift_pull U G k σ
    exact .inr ⟨m, k, rfl, σ, _, hU.pull hGr hGs, c₁.comp c₂, hc₁.comp hc₂⟩

end LSTower

/-! ### Endpoint-preserving coarsenings restrict to local braces -/

namespace OneTrussStr

variable {T : Type*} [PartialOrder T]

/-- **A singular element is a frame end as soon as it is one among the elements below it**: its
frame neighbours are regular, hence below it. -/
lemma isEnd_of_lt (X : OneTrussStr T) {a : T} (ha : X.dim a = 0)
    (h : (∀ b, b < a → X.FLE a b) ∨ ∀ b, b < a → X.FLE b a) : X.IsEnd a := by
  have hlt : ∀ d, X.FAdj d a → d < a := fun d hd => by
    have hd1 : X.dim d = 1 := by
      rcases fin2_eq_zero_or_one (X.dim d) with h0 | h1
      · exact absurd (h0.trans ha.symm) (X.dim_ne_of_fAdj hd)
      · exact h1
    exact X.lt_iff.2 ⟨hd, hd1⟩
  rcases h with h | h
  · refine .inl fun c => ?_
    by_contra hc
    obtain ⟨d, hd, -⟩ := X.exists_fCov_of_fLT' (lt_of_not_ge (α := X.Fr) hc)
    exact X.not_fLE_of_fLT hd.1 (h d (hlt d (.inl hd)))
  · refine .inr fun c => ?_
    by_contra hc
    obtain ⟨d, hd, -⟩ := X.exists_fCov_of_fLT (lt_of_not_ge (α := X.Fr) hc)
    exact X.not_fLE_of_fLT hd.1 (h d (hlt d (.inr hd)))

end OneTrussStr

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E]

/-- **Singular ends of the local brace are singular ends of the bundle**: the regular
neighbours of a singular element of the down-set of `x` lie below it, hence in the down-set. -/
theorem isSE_of_isSE_restrict (p : Bundle B E) (x : E) {a : Set.Iic x}
    (h : (p.restrict x).IsSE a) : p.IsSE a.1 := by
  obtain ⟨hend, hdim⟩ := h
  refine ⟨(p.fibre (p.proj a.1)).isEnd_of_lt hdim ?_, hdim⟩
  have hmem : ∀ b : {e : E // p.proj e = p.proj a.1}, b < ⟨a.1, rfl⟩ →
      ∃ b' : {a' : Set.Iic x // p.restrictProj x a' = p.restrictProj x a},
        p.restrictEmb x _ b' = b := fun b hb =>
    ⟨⟨⟨b.1, (show b.1 ≤ a.1 from hb.le).trans a.2⟩, Subtype.ext b.2⟩, rfl⟩
  rcases hend with hend | hend
  · refine .inl fun b hb => ?_
    obtain ⟨b', rfl⟩ := hmem b hb
    exact hend b'
  · refine .inr fun b hb => ?_
    obtain ⟨b', rfl⟩ := hmem b hb
    exact hend b'

namespace HomOver

variable {E' F F' : Type u} [PartialOrder E'] [PartialOrder F] [PartialOrder F']
  {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- **Restrictions of endpoint-preserving maps to principal down-sets are endpoint-preserving.** -/
theorem IsEndPres.restrict {c : HomOver p p' a} (hc : c.IsEndPres) (x : F) (y : F')
    (hxy : c.toFun x ≤ y) : (c.restrict x y hxy).IsEndPres := by
  rw [isEndPres_iff] at hc ⊢
  exact fun e he => hc e.1 (isSE_of_isSE_restrict p x he)

end HomOver

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **Endpoint-preserving coarsenings restrict to local braces.** -/
theorem IsEPCoarsening.localBraceOver {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsEPCoarsening T' f) (x : F) (y : F')
    (hxy : f x = y) (b : B) (hb : T.proj x = b) (hb' : T'.proj y = b) :
    (T.localBraceOver x b hb).IsEPCoarsening (T'.localBraceOver y b hb')
      (f.restrictIic x y hxy.le) := by
  induction T generalizing F' b with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    subst hxy
    cases hb
    exact OrderHom.ext _ _ rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc, he⟩ := hf
    have hpy : a (p.proj x) = p'.proj y := (c.proj_toFun x).symm.trans (congrArg p'.proj hxy)
    exact ⟨_, ih ha (p.proj x) (p'.proj y) hpy b hb hb', c.restrict x y hxy.le, rfl,
      hc.restrict x y hxy, he.restrict x y hxy.le⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **Endpoint-preserving labelled coarsenings restrict to local braces.** -/
theorem Coarsening.IsEP.localBraceOver {A D : LSTower B n C} {c : Coarsening A D} (hc : c.IsEP)
    (x : A.top) (b : B) (hb : A.tower.proj x = b) (hb' : D.tower.proj (c.toFun x) = b) :
    (c.localBraceOver x b hb hb').IsEP :=
  STower.IsEPCoarsening.localBraceOver hc x _ rfl b hb hb'

end LSTower

end FCT.Truss

/-! ### Corner star charts with refining labels -/

namespace FCT.Mesh

namespace NMesh

open Set Topology CategoryTheory MeshTower Truss
open scoped Set.Notation

variable {C : Type*} [Category C]

/-- **Compact framed conicality passes to a coarser stratification**: if `g` refines `f` and is
conservative relative to it (a point in the closure of a stratum of `g` with the same `f`-stratum
lies in that `g`-stratum), then compact framed conicality for `g` gives it for `f`. -/
theorem CompactFramedConicalAt.of_refines {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {I J : Type*} {f : Z (Fin.last n) → I} {g : Z (Fin.last n) → J}
    (hr : ∀ v v', g v = g v' → f v = f v')
    (hc : ∀ v v', v ∈ closure {u | g u = g v'} → f v = f v' → g v = g v')
    {z : Z (Fin.last n)} (h : CompactFramedConicalAt Z g z) : CompactFramedConicalAt Z f z := by
  obtain ⟨k, m, hkm, σ, J', g', U, hσ, hg', hs, hcons, p, hp0, hpz⟩ := h
  refine ⟨k, m, hkm, σ, J', g', U, hσ, hg', fun p q h => hr _ _ (hs p q h),
    fun p q hp hf => hcons p q hp (hc _ _ ?_ hf), p, hp0, hpz⟩
  exact map_mem_closure U.isOpenEmbedding.continuous hp fun r hr' => hs r q hr'

/-- **A corner star chart with refining labels at `w`**: as `HasCornerStarChart`, but the labels
`L'` need only refine the strata of `f` on `Z'`, conservatively along the entrance path order of
the cells of `N'` (cells below one another with the same `f`-stratum carry the same label).  The
components of the strata of a stratified neighbourhood (`LSTower.stratNbhd`) are such labels. -/
def HasRefinedCornerStarChart (C : Type*) [Category C] {n : ℕ}
    (Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)) {I : Type*} (f : Z (Fin.last n) → I)
    (w : Z (Fin.last n)) : Prop :=
  ∃ (Z' : ∀ j : Fin (n + 1), Set (Fin j → ℝ)) (hsub : ∀ j, Z' j ⊆ Z j)
    (_ : IsOpen (Z (Fin.last n) ↓∩ Z' (Fin.last n))) (N' : NMesh n) (_ : N'.IsBundleTower)
    (_ : N'.RegEndsMono) (hΦ : N'.HasEntrBundles)
    (hZ' : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), N'.Mem j ((), v) ↔ v ∈ Z' j)
    (L' : (ETrsGen N' hΦ).top ⥤ C) (A : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N' hΦ) L') A), A.IsCornerCone ∧ c.IsEP ∧
    (∀ v v', L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v)) =
        L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v')) →
      f (inclusion (hsub _) v) = f (inclusion (hsub _) v')) ∧
    (∀ v v', cellOf N' hΦ ((N'.zHomeo hZ').symm v) ≤ cellOf N' hΦ ((N'.zHomeo hZ').symm v') →
      f (inclusion (hsub _) v) = f (inclusion (hsub _) v') →
      L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v)) =
        L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v'))) ∧
    ∃ (w' : Z' (Fin.last n)) (t : A.top), inclusion (hsub _) w' = w ∧ IsTop t ∧
      L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm w')) = A.label.obj t

/-- Corner star charts are corner star charts with refining labels. -/
theorem HasCornerStarChart.hasRefinedCornerStarChart {n : ℕ}
    {Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
    {w : Z (Fin.last n)} (h : HasCornerStarChart C Z f w) : HasRefinedCornerStarChart C Z f w := by
  obtain ⟨Z', hsub, hO, N', hB, hE, hΦ, hZ', L', A, c, hA, hc, hf, hw⟩ := h
  exact ⟨Z', hsub, hO, N', hB, hE, hΦ, hZ', L', A, c, hA, hc, fun v v' h => (hf v v').2 h,
    fun v v' _ h => (hf v v').1 h, hw⟩

/-- **The cells of a mesh are conservative along closures**: a point in the closure of a set of
points of the supports has a point of the set in its open star. -/
theorem exists_cellOf_le_of_mem_closure {n : ℕ} (N : NMesh n) (hΦ : N.HasEntrBundles)
    {Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    {S : Set (Z (Fin.last n))} {v : Z (Fin.last n)} (hv : v ∈ closure S) :
    ∃ u ∈ S, cellOf N hΦ ((N.zHomeo hZ).symm u) ≤ cellOf N hΦ ((N.zHomeo hZ).symm v) := by
  have hfin : (range N.topStrat).Finite :=
    MeshTower.finite_range_topStrat N ((Set.finite_singleton PUnit.unit).subset (by
      rintro _ ⟨b, rfl⟩; rfl))
  have hopen : IsOpen {u : Z (Fin.last n) | FPos.of N.topStrat ((N.zHomeo hZ).symm u) ≤
      FPos.of N.topStrat ((N.zHomeo hZ).symm v)} :=
    (isOpen_setOf_fpos_le hfin _).preimage (N.zHomeo hZ).symm.continuous
  obtain ⟨u, hu, huS⟩ := mem_closure_iff.1 hv _ hopen (Set.mem_ofPred_eq ▸ le_rfl)
  refine ⟨u, huS, ?_⟩
  unfold cellOf
  exact (topIso N hΦ).symm.monotone hu

/-- **Corner star charts with refining labels give compact framed conicality** (MD
arXiv:2208.13758, Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical",
modulo the construction of the chart): the chart is compact framed conical for its labels
(`compactFramedConicalAt_of_coarsening_isCornerCone`), hence for `f` on `Z'`
(`CompactFramedConicalAt.of_refines`, conservativity along closures by
`exists_cellOf_le_of_mem_closure`), and this passes to `Z` (`CompactFramedConicalAt.of_subset`). -/
theorem compactFramedConicalAt_of_hasRefinedCornerStarChart {n : ℕ}
    {Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
    {w : Z (Fin.last n)} (h : HasRefinedCornerStarChart C Z f w) :
    CompactFramedConicalAt Z f w := by
  obtain ⟨Z', hsub, hO, N', hB, hE, hΦ, hZ', L', A, c, hA, hc, hr, hcons, w', t, rfl, ht, hv⟩ := h
  have h₁ := compactFramedConicalAt_of_coarsening_isCornerCone hA hB hE hΦ hZ' L' c hc
    (fun v => L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v))) (fun _ _ => Iff.rfl) w' ht hv
  have h₂ : CompactFramedConicalAt Z' (fun v => f (inclusion (hsub _) v)) w' := by
    refine h₁.of_refines hr fun v v' hv hf => ?_
    obtain ⟨u, hu, hle⟩ := exists_cellOf_le_of_mem_closure N' hΦ hZ' hv
    have hu' : L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm u)) =
        L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v')) := hu
    exact (hcons u v hle ((hr u v' hu').trans hf.symm)).symm.trans hu'
  exact h₂.of_subset hsub hO fun _ _ => Iff.rfl

end NMesh

end FCT.Mesh

/-! ### From a coarsening of the local brace to a coarsening of a star over the point -/

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace STower

/-- **The universal property of the pullback, endpoint-preservingly**: an endpoint-preserving
coarsening ladder over `m = G ∘ m'` factors through the top map of the pullback along `G` by an
endpoint-preserving coarsening ladder over `m'` (the endpoint-preserving form of
`IsCoarseningOver.lift`). -/
theorem IsEPCOver.lift : ∀ {k : ℕ} {E₁ E F₁ F : PartOrd.{u}} {W : STower E₁ k F₁}
    {U : STower E k F} {m : E₁ →o E} {f : F₁ →o F}, IsEPCOver W U m f →
    ∀ {E' : PartOrd.{u}} (G : E' →o E) (m' : E₁ →o E'), G.comp m' = m →
      ∃ f' : F₁ →o pullTop U G, IsEPCOver W (U.pull G) m' f' ∧ (pullMap U G).comp f' = f
  | 0, _, _, _, _, base, base, _, _, hf, _, _, m', hm => ⟨m', rfl, hm.trans hf.symm⟩
  | _ + 1, _, _, _, _, snoc W p, snoc U q, _, _, hf, _, G, m', hm => by
    obtain ⟨a, ha, c, hcf, hc, he⟩ := hf
    subst hcf
    obtain ⟨a', ha', haa⟩ := IsEPCOver.lift ha G m' hm
    have hpt : ∀ x, pullMap U G (a' x) = a x := fun x => DFunLike.congr_fun haa x
    let f' : _ →o Bundle.PullTotal q (pullMap U G) :=
      ⟨fun e => ⟨(a' (p.proj e), c.toFun e), (hpt _).trans (c.proj_toFun e).symm⟩,
        fun _ _ h => ⟨a'.monotone (p.proj.monotone h), c.toFun.monotone h⟩⟩
    let c' : Bundle.HomOver p (q.pullback (pullMap U G)) a' :=
      ⟨f', fun _ => rfl, fun x _ _ hst => q.fLE_transport (hpt x).symm (c.frame_mono x hst)⟩
    have hc'e : c'.IsEndPres := (Bundle.HomOver.isEndPres_iff c').2 fun e hse =>
      (Bundle.pullback_dim q (pullMap U G) (c'.toFun e)).trans
        ((Bundle.HomOver.isEndPres_iff c).1 he e hse)
    refine ⟨f', ⟨a', ha', c', rfl, fun x => ⟨fun s hs => ?_, fun β => ?_⟩, hc'e⟩, rfl⟩
    · exact (q.dim_transport (hpt x).symm _).trans ((hc x).1 s hs)
    · obtain ⟨s, hs⟩ := (hc x).2 ⟨β.1.1.2, β.1.2.symm.trans ((congrArg _ β.2).trans (hpt x))⟩
      refine ⟨s, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · exact (congrArg a' s.2).trans β.2.symm
      · exact congrArg Subtype.val hs

/-- Endpoint-preserving coarsening ladders along an equality of target snoc towers with their
tops. -/
lemma IsEPCOver.exists_of_sigma {k : ℕ} {E E' F F₁ F₂ : PartOrd.{u}} {W : STower E k F}
    {T₁ : STower E' k F₁} {T₂ : STower E' k F₂}
    (h : (⟨F₁, T₁⟩ : Σ F, STower E' k F) = ⟨F₂, T₂⟩) {a : E →o E'} {f₁ : F →o F₁}
    (hf : IsEPCOver W T₁ a f₁) : ∃ f₂ : F →o F₂, IsEPCOver W T₂ a f₂ ∧ ∀ e, HEq (f₂ e) (f₁ e) := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h'
  exact ⟨f₁, hf, fun _ => HEq.rfl⟩

end STower

namespace Tower

variable {C : Type u₁} [Category.{v₁} C]

/-- The top of the cons-form local brace is the down-set, as posets. -/
lemma braceTopEq' {n : ℕ} {P : PartOrd.{u}} (t : Tower n P) (y : t.top) (b : P)
    (hb : t.toSnoc.proj y = b) : (braceT t y b hb).top = PartOrd.of (Set.Iic y) :=
  congrArg Sigma.fst (toSnoc_braceT t y b hb)

/-- **A coarsening of a labelled local brace gives a coarsening of any tower isomorphic to the
local brace, onto the pulled-back target.**  Let `t'` be a tower over `P'` isomorphic to the
cons-form local brace `braceT t y` over `γ : P' ≃o Iic b`, and `e` an endpoint-preserving
coarsening of the local brace of `y`, labelled by `Λ`, onto `T` over `Iic b`.  Then `t'`, labelled
through the isomorphism, coarsens endpoint-preservingly onto `T.pull γ` over `P'`. -/
theorem exists_isEPCoarsening_pull_of_braceIso {n : ℕ} {P P' : PartOrd.{u}} (t : Tower n P)
    (y : t.top) (b : P) (hb : t.toSnoc.proj y = b) {Λ : PartOrd.of (Set.Iic y) ⥤ C}
    {T : LSTower (PartOrd.of (Set.Iic b)) n C}
    (e : LSTower.Coarsening ⟨PartOrd.of (Set.Iic y), t.toSnoc.localBraceOver y b hb, Λ⟩ T)
    (he : e.IsEP) {t' : Tower n P'} (γ : P' ≃o PartOrd.of (Set.Iic b))
    (J : Tower.Iso t' (braceT t y b hb) γ) :
    ∃ c : LSTower.Coarsening (t'.toLS (J.topIso.monotone.functor ⋙
        (PartOrd.orderHomOfEq (braceTopEq' t y b hb)).monotone.functor ⋙ Λ))
      (T.pull γ.toHom'), c.IsEP := by
  obtain ⟨f₁, hf₁, hf₁e⟩ := STower.exists_isEPCoarsening_of_sigma (toSnoc_braceT t y b hb)
    (by exact he)
  obtain ⟨d₀, hd₀c, hd₀e, hd₀t⟩ := exists_hom_of_isEPCoarsening _ T.tower f₁ hf₁
  have hD := (J.toHom.comp d₀).isEPCOver_toSnoc
    (Hom.IsCoarsening.comp (Iso.isCoarsening_toHom J) hd₀c)
    (Hom.IsEndPres.comp (Iso.isCoarsening_toHom J) (Iso.isEndPres_toHom J) hd₀e)
  obtain ⟨f₂, hf₂, hf₂e⟩ := STower.IsEPCOver.exists_of_sigma (toTower_toSnoc T.tower) hD
  obtain ⟨f', hf', hf'e⟩ := STower.IsEPCOver.lift hf₂ γ.toHom' OrderHom.id rfl
  have key : ∀ x, STower.pullMap T.tower γ.toHom' (f' x) =
      e.toFun (PartOrd.orderHomOfEq (braceTopEq' t y b hb) (J.topIso x)) := fun x => by
    have h1 : STower.pullMap T.tower γ.toHom' (f' x) = f₂ x := DFunLike.congr_fun hf'e x
    have h2 : (J.toHom.comp d₀).top x = d₀.top (J.topIso x) :=
      (Hom.top_comp_apply _ _ x).trans (congrArg d₀.top (Iso.top_toHom J x))
    have h3 : f₁ (J.topIso x) = e.toFun (PartOrd.orderHomOfEq (braceTopEq' t y b hb) (J.topIso x)) :=
      hf₁e _ _ (by rw [PartOrd.orderHomOfEq_apply]; exact (cast_heq _ _).symm)
    rw [h1, ← h3]
    exact eq_of_heq ((hf₂e x).trans ((heq_of_eq h2).trans (hd₀t _)))
  have hΛ : Λ = e.toFun.monotone.functor ⋙ T.label := e.label.symm
  refine ⟨⟨f', hf'.isEPCoarsening.isCoarsening, ?_⟩, hf'.isEPCoarsening⟩
  change f'.monotone.functor ⋙ (STower.pullMap T.tower γ.toHom').monotone.functor ⋙ T.label =
    J.topIso.monotone.functor ⋙
      (PartOrd.orderHomOfEq (braceTopEq' t y b hb)).monotone.functor ⋙ Λ
  rw [hΛ]
  exact LSTower.comp_label_eq
    (F₁ := f'.monotone.functor ⋙ (STower.pullMap T.tower γ.toHom').monotone.functor)
    (F₂ := J.topIso.monotone.functor ⋙
      (PartOrd.orderHomOfEq (braceTopEq' t y b hb)).monotone.functor ⋙ e.toFun.monotone.functor)
    key T.label

end Tower

end FCT.Truss

/-! ### Corner star charts from star meshes -/

namespace FCT.Mesh

namespace NMesh

open Set Topology CategoryTheory MeshTower Truss
open scoped Set.Notation

variable {n : ℕ}

/-- **A star mesh of `M` at `w`**: the data a star mesh of the cell of `w` supplies (for open
meshes, `starMesh`, `starMeshIso` and `braceIsoT` supply it; for closed meshes it is not yet
constructed).  Sub-stages `Z'` of the supports `Z` of `M`, whose top stage is open in that of `Z`
and contains `w`, are the supports of an `n`-mesh bundle tower `N'` with monotone open ends and
entrance path bundles, and an isomorphism `J` of its entrance path truss with the cons-form local
brace of the cell of `w` (over an isomorphism of the point with the base of the brace) carries
the cell of every point of `Z'` to its cell in `M`. -/
def HasStarMesh (M : NMesh n) (hM : M.HasEntrBundles) {Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), M.Mem j ((), v) ↔ v ∈ Z j)
    (w : Z (Fin.last n)) : Prop :=
  ∃ (Z' : ∀ j : Fin (n + 1), Set (Fin j → ℝ)) (hsub : ∀ j, Z' j ⊆ Z j)
    (_ : IsOpen (Z (Fin.last n) ↓∩ Z' (Fin.last n))) (N' : NMesh n) (_ : N'.IsBundleTower)
    (_ : N'.RegEndsMono) (hΦ : N'.HasEntrBundles)
    (hZ' : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), N'.Mem j ((), v) ↔ v ∈ Z' j)
    (b : PartOrd.of (FPos pointStrat.{0, 0}))
    (hb : (ETrsGen M hM).toSnoc.proj (cellOf M hM ((M.zHomeo hZ).symm w)) = b)
    (γ : PartOrd.of (FPos pointStrat.{0, 0}) ≃o PartOrd.of (Set.Iic b))
    (J : Tower.Iso (ETrsGen N' hΦ)
      (Tower.braceT (ETrsGen M hM) (cellOf M hM ((M.zHomeo hZ).symm w)) b hb) γ),
    (∀ v : Z' (Fin.last n), (PartOrd.orderHomOfEq (Tower.braceTopEq' _ _ b hb)
        (J.topIso (cellOf N' hΦ ((N'.zHomeo hZ').symm v)))).1 =
      cellOf M hM ((M.zHomeo hZ).symm (inclusion (hsub _) v))) ∧
    ∃ w' : Z' (Fin.last n), inclusion (hsub _) w' = w

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
  [Fact (IsEntrAntisymm f)]

/-- **Star meshes give corner star charts at compact combinatorially conical cells** (MD
arXiv:2208.13758, Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical", the
combinatorial half).  Let `c` be an endpoint-preserving coarsening of the stratified entrance path
truss of a mesh `M` refining `f` onto `N`, compact combinatorially conical at the image of the cell
of `w`.  A star mesh of `M` at `w` is then a corner star chart with refining labels: the
restriction of `c` to local braces (`Coarsening.IsEP.localBraceOver`), followed by the
endpoint-preserving normal form of the stratified neighbourhood, a corner cone, is transported to
the star mesh and rebased to the point (`Tower.exists_isEPCoarsening_pull_of_braceIso`,
`IsCornerCone.pull`).  The labels are the components of the strata of the local brace in `N`. -/
theorem hasRefinedCornerStarChart_of_hasStarMesh {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {M : NMesh n} (hM : M.HasEntrBundles) (hR : M.Refines Z f)
    (c : LSTower.Coarsening (M.strTruss hM hR) N) (hc : c.IsEP) (w : Z (Fin.last n))
    (hN : N.IsCompactCombConicalAt (c.toFun (cellOf M hM ((M.zHomeo hR.supp).symm w))))
    (hS : M.HasStarMesh hM hR.supp w) :
    HasRefinedCornerStarChart (Comp (N.localBraceOver (c.toFun (cellOf M hM
      ((M.zHomeo hR.supp).symm w))) _ rfl).labelHom) Z f w := by
  obtain ⟨Z', hsub, hO, N', hB, hE, hΦ, hZ', b, hb, γ, J, hJ, w', hw'⟩ := hS
  set y := cellOf M hM ((M.zHomeo hR.supp).symm w) with hy
  have hb' : N.tower.proj (c.toFun y) = b := (c.isCoarsening.proj_eq y).trans hb
  subst hb'
  set LN := N.localBraceOver (c.toFun y) _ rfl
  set S := N.stratNbhd (c.toFun y)
  let r := c.localBraceOver y _ hb rfl
  have hr : r.IsEP := hc.localBraceOver y _ hb rfl
  let Λ : PartOrd.of (Set.Iic y) ⥤ Comp LN.labelHom := r.toFun.monotone.functor ⋙ S.label
  let r' : LSTower.Coarsening ⟨PartOrd.of (Set.Iic y),
      (ETrsGen M hM).toSnoc.localBraceOver y _ hb, Λ⟩ S := ⟨r.toFun, r.isCoarsening, rfl⟩
  have hr' : r'.IsEP := hr
  let e := r'.comp S.epnf.map
  have he : e.IsEP := hr'.comp (LSTower.isEPTop_epnf S).1
  obtain ⟨c'', hc''⟩ := Tower.exists_isEPCoarsening_pull_of_braceIso (ETrsGen M hM) y _ hb e he γ J
  -- the brace cells of points of `Z'`
  let bc : Z' (Fin.last n) → Set.Iic y := fun v => PartOrd.orderHomOfEq (Tower.braceTopEq' _ _ _ hb)
    (J.topIso (cellOf N' hΦ ((N'.zHomeo hZ').symm v)))
  have hlab : ∀ v, LN.labelHom (r.toFun (bc v)) = FPos.of f (inclusion (hsub _) v) := fun v => by
    refine (LSTower.label_obj_eq c (bc v).1).trans ?_
    change M.strLabel hM hR (bc v).1 = _
    rw [hJ v]
    exact strLabel_cellOf M hM hR _
  have hL : ∀ v, (J.topIso.monotone.functor ⋙ (PartOrd.orderHomOfEq
      (Tower.braceTopEq' _ _ _ hb)).monotone.functor ⋙ Λ).obj
        (cellOf N' hΦ ((N'.zHomeo hZ').symm v)) = Comp.mk LN.labelHom (r.toFun (bc v)) :=
    fun _ => rfl
  have hf : ∀ v v', LN.labelHom (r.toFun (bc v)) = LN.labelHom (r.toFun (bc v')) →
      f (inclusion (hsub _) v) = f (inclusion (hsub _) v') := fun v v' h => by
    rw [hlab, hlab] at h
    exact congrArg Subtype.val h
  -- the top cell
  have hw : bc w' = ⟨y, le_rfl⟩ := by
    apply Subtype.ext
    rw [hJ w', hw']
  have htop : IsTop (S.epnf.map.toFun (r.toFun (bc w'))) := by
    rw [hw]
    exact S.epnf.map.isTop_map (t := N.apex (c.toFun y)) fun e => e.2
  obtain ⟨t, ht⟩ := STower.pullMap_surjective S.epnf.tgt.tower γ.toHom' γ.surjective
    (S.epnf.map.toFun (r.toFun (bc w')))
  have hle := STower.pullMap_le_pullMap_iff S.epnf.tgt.tower γ.toHom' fun a b => γ.le_iff_le
  refine ⟨Z', hsub, hO, N', hB, hE, hΦ, hZ', _, _, c'',
    (show S.epnf.tgt.IsCornerCone from hN).pull (fun a b => γ.le_iff_le) γ.surjective, hc'',
    fun v v' h => hf v v' ?_, fun v v' hvv h => ?_, w', t, hw', fun e => (hle _ _).1 (ht ▸ htop _),
    ?_⟩
  · rw [hL, hL] at h
    have := congrArg (Comp.lbl LN.labelHom) h
    rwa [Comp.lbl_mk, Comp.lbl_mk] at this
  · rw [hL, hL]
    refine Comp.mk_eq_mk_of_le (r.toFun.monotone ?_) ?_
    · exact (PartOrd.orderHomOfEq _).monotone (J.topIso.monotone hvv)
    · rw [hlab, hlab]
      exact Subtype.ext h
  · rw [hL]
    change _ = S.epnf.tgt.label.obj (STower.pullMap S.epnf.tgt.tower γ.toHom' t)
    rw [ht]
    exact (LSTower.label_obj_eq S.epnf.map _).symm

/-- **Compact combinatorial manifold diagrams are compact framed conical, given star meshes**
(MD arXiv:2208.13758, Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical").
Let `N` be a closed normalized truss of `(Z, f)`.  If every closed bundle mesh refining `f` has a
star mesh at every point (`HasStarMesh`), and `N` is a compact combinatorial manifold diagram,
then `f` is compact framed conical at every point. -/
theorem IsClosedNormalizedOf.compactFramedConicalAt_of_hasStarMesh
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsClosedNormalizedOf Z f N)
    (hS : ∀ (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f), M.IsBundleTower →
      M.IsClosedTower → ∀ w, M.HasStarMesh hM hR.supp w)
    (hC : N.IsCompactCombMDiag) (w : Z (Fin.last n)) : CompactFramedConicalAt Z f w := by
  obtain ⟨-, -, M, hM, hR, hMB, hMc, c, hc⟩ := hN
  exact compactFramedConicalAt_of_hasRefinedCornerStarChart
    (hasRefinedCornerStarChart_of_hasStarMesh hM hR c hc w (hC.2.2.2 _) (hS M hM hR hMB hMc w))

/-! ### Star meshes of open meshes -/

omit [Fact (IsEntrAntisymm f)] in
/-- **Open meshes have star meshes at every point** (the shrunk-star submesh `starMesh`, with
`starMeshIso` and `braceIsoT`), so `HasStarMesh` is the closed analogue of a proved open
statement. -/
theorem hasStarMesh_of_isOpenTower (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (w : Z (Fin.last n)) : M.HasStarMesh (M.hasEntrBundlesOpen hO) hR.supp w := by
  set z := (M.zHomeo hR.supp).symm w
  have hON := M.isOpenTower_starMesh hO z
  let hN := (M.starMesh hO z).hasEntrBundlesOpen hON
  refine ⟨M.starSupp hO z, M.starSupp_subset hO z hR, M.isOpen_starSupp hO z hR, M.starMesh hO z,
    hON.isBundleTower, hON.regEndsMono, hN, M.starSupp_mem hO z, _, rfl, _,
    (M.starMeshIso hO z hN).trans (braceIsoT M (M.hasEntrBundlesOpen hO) z _ rfl
      (proj_cellAt M _ z).symm), fun v => ?_, M.starSuppPt hO z, ?_⟩
  · have h₁ : (PartOrd.orderHomOfEq (Tower.braceTopEq' _ _ _ rfl)
        (((M.starMeshIso hO z hN).trans (braceIsoT M (M.hasEntrBundlesOpen hO) z _ rfl
          (proj_cellAt M _ z).symm)).topIso (cellOf (M.starMesh hO z) hN
            (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v)))) = M.braceCell hO z v := by
      rw [Tower.Iso.topIso_trans, PartOrd.orderHomOfEq_apply]
      rfl
    refine (congrArg Subtype.val h₁).trans ?_
    apply (topIso M (M.hasEntrBundlesOpen hO)).injective
    rw [topIso_braceCell]
    unfold cellOf
    rw [OrderIso.apply_symm_apply, M.inclusion_starSupp hO z hR, Homeomorph.symm_apply_apply,
      StarBase.fpos_of]
    rfl
  · rw [M.inclusion_starSuppPt hO z hR]
    exact (M.zHomeo hR.supp).apply_symm_apply w

/-- **Combinatorial manifold diagrams of open meshes are compact framed conical**, through star
meshes and corner star charts (a consistency check of `HasStarMesh` against the open case). -/
theorem compactFramedConicalAt_of_isOpenTower_of_hasRefinedChart
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} {M : NMesh n}
    (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (c : LSTower.Coarsening (M.strTruss (M.hasEntrBundlesOpen hO) hR) N) (hc : c.IsEP)
    (w : Z (Fin.last n)) (hN : N.IsCompactCombConicalAt
      (c.toFun (cellOf M _ ((M.zHomeo hR.supp).symm w)))) : CompactFramedConicalAt Z f w :=
  compactFramedConicalAt_of_hasRefinedCornerStarChart (hasRefinedCornerStarChart_of_hasStarMesh
    _ hR c hc w hN (M.hasStarMesh_of_isOpenTower hO hR w))

end NMesh

end FCT.Mesh
