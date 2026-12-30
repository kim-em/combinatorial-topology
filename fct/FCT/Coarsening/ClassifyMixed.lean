module

public import FCT.Coarsening.ClassifyConverse
public import FCT.Truss.BundleFunctor
public import FCT.Truss.BundleOps
public import FCT.Truss.Determination

/-!
# Monotone regular ends descend along endpoint-preserving coarsenings

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Thm 5.4, in the direction from
trusses to stratifications, for meshes with any end types.

The realization of truss coarsenings by mesh coarsenings (DD arXiv Constr 4.125) needs the target
tower to have monotone regular ends below the top (`Tower.RegEndsMono`).  Here this is derived
from the source: an endpoint-preserving coarsening of truss towers carries monotone regular ends
of the source to the target.  The reason is that a coarsening of towers lifts arrows: every arrow
of a target total poset is the end of a chain of images of source arrows
(`Relation.ReflTransGen (LiftRel c)`), and endpoint preservation identifies the end types of a
source fibre with those of its image fibre.

* `IsBordism.exists_lt_of_rel_of_ne`: if two elements of the source of a 1-truss bordism are
  related to the same element `b` and the first is regular, then a singular frame neighbour of
  the first is related to `b`.
* **`Bundle.HomOver.reflTransGen_liftRel`**: a coarsening of bundles over a surjective base map
  that lifts arrows lifts arrows of the total posets.
* `Bundle.HomOver.regEndsMono`: monotone regular ends descend along endpoint-preserving
  coarsenings over base maps that lift arrows.
* **`Tower.Hom.regEndsMono_of_isCoarsening`**: the same for towers, levelwise.
* **`NMesh.regEndsMono_of_isEP`**: the target of an endpoint-preserving coarsening out of the
  stratified entrance path truss of a mesh has monotone regular ends if the entrance path truss
  has.
* **`IsNormalizedOf.exists_framedHomeo_of_src`**: the converse of Thm 5.4 without any hypothesis
  on the target truss; **`IsNormalizedOf.exists_framedHomeo_of_regEndsMono`** for supports
  carrying meshes with monotone open ends, and **`classify_iff_of_regEndsMono`**, both
  directions of Thm 5.4 for such supports in every dimension.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Relation

namespace FCT.Truss

universe u v

/-! ### A lemma on 1-truss bordisms -/

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

open OneTrussStr

/-- If a regular `a` and some `a' ≠ a` are both related to `b`, then the singular frame neighbour
of `a` on the side of `a'` is related to `b`. -/
theorem exists_lt_of_rel_of_ne (h : IsBordism X Y R) {a a' : T} {b : S} (ha : X.dim a = 1)
    (hab : R a b) (ha'b : R a' b) (hne : a' ≠ a) : ∃ c, a < c ∧ R c b := by
  rcases X.fLT_or_fLT_of_ne (Ne.symm hne) with h1 | h1
  · obtain ⟨c, hc, hca'⟩ := X.exists_fCov_of_fLT h1
    have hac : a < c := lt_of_fAdj_of_dim_eq_one (Or.inl hc) ha
    refine ⟨c, hac, ?_⟩
    obtain ⟨b'', -, hcb''⟩ := h.sing_exists c (X.dim_of_lt hac).2
    by_cases e : b'' = b
    · exact e ▸ hcb''
    rcases Y.fLT_or_fLT_of_ne e with h2 | h2
    · exact (h.bimono (X.fLT_of_fCov hc) h2 hab hcb'').elim
    · by_cases e' : c = a'
      · exact e' ▸ ha'b
      exact (h.bimono (X.fLT_of_fLE_of_ne hca' e') h2 hcb'' ha'b).elim
  · obtain ⟨c, hc, ha'c⟩ := X.exists_fCov_of_fLT' h1
    have hac : a < c := lt_of_fAdj_of_dim_eq_one (Or.inr hc) ha
    refine ⟨c, hac, ?_⟩
    obtain ⟨b'', -, hcb''⟩ := h.sing_exists c (X.dim_of_lt hac).2
    by_cases e : b'' = b
    · exact e ▸ hcb''
    rcases Y.fLT_or_fLT_of_ne e with h2 | h2
    · by_cases e' : a' = c
      · exact e' ▸ ha'b
      exact (h.bimono (X.fLT_of_fLE_of_ne ha'c e') h2 ha'b hcb'').elim
    · exact (h.bimono (X.fLT_of_fCov hc) h2 hcb'' hab).elim

end IsBordism

/-! ### Coarsenings of bundles lift arrows -/

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'} {c : HomOver p p' a}

/-- An arrow inside a target fibre is the image of an arrow of the source. -/
lemma liftRel_of_proj_eq (hc : c.IsCoarsening) {x : E} {f g : F'} (hf : p'.proj f = a x)
    (hg : p'.proj g = a x) (h : f ≤ g) : LiftRel c.toFun f g := by
  obtain ⟨s, t, hst, hs, ht⟩ :=
    OneTrussStr.Hom.exists_lift_le (hc x) (y := ⟨f, hf⟩) (y' := ⟨g, hg⟩) h
  exact ⟨s.1, t.1, congrArg Subtype.val hs, congrArg Subtype.val ht, hst⟩

/-- An arrow out of a singular element over the image of a base arrow `x ≤ y` is the image of an
arrow over `x ≤ y`. -/
lemma liftRel_of_dim_eq_zero (hc : c.IsCoarsening) {x y : E} (hxy : x ≤ y) {f f' : F'}
    (hf : p'.proj f = a x) (hf' : p'.proj f' = a y) (h0 : p'.dim f = 0) (h : f ≤ f') :
    LiftRel c.toFun f f' := by
  obtain ⟨w, hw, hwf⟩ := exists_preimage hc hf
  obtain ⟨w', hw', hww'⟩ := p.exists_lift_out w (hw ▸ hxy)
  refine ⟨w, w', hwf, ?_, hww'⟩
  have hR := p'.arrow (a.monotone hxy)
  have h1 : f ≤ c.toFun w' := hwf ▸ c.toFun.monotone hww'
  have hp1 : p'.proj (c.toFun w') = a y := (c.proj_toFun w').trans (congrArg a hw')
  have hd0 : (p'.fibre (a x)).dim ⟨f, hf⟩ = 0 := (p'.dim_coe_fibre ⟨f, hf⟩).symm.trans h0
  exact congrArg Subtype.val (hR.sing_unique ⟨f, hf⟩ ⟨c.toFun w', hp1⟩ ⟨f', hf'⟩
    (hR.dim_eq_zero_of_rel hd0 (b := ⟨c.toFun w', hp1⟩) h1) (hR.dim_eq_zero_of_rel hd0
      (b := ⟨f', hf'⟩) h) h1 h hd0)

/-- **Arrows over the image of a base arrow lift**: an arrow over the image of `x ≤ y` is the end
of a chain of images of arrows of the source. -/
theorem reflTransGen_liftRel_of_le (hc : c.IsCoarsening) {x y : E} (hxy : x ≤ y) {f f' : F'}
    (hf : p'.proj f = a x) (hf' : p'.proj f' = a y) (h : f ≤ f') :
    ReflTransGen (LiftRel c.toFun) f f' := by
  rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim f) with h0 | h1
  · exact .single (liftRel_of_dim_eq_zero hc hxy hf hf' h0 h)
  obtain ⟨v, hv, hvf⟩ := exists_preimage hc hf'
  obtain ⟨u, hu, huv⟩ := p.exists_lift_in v (hv ▸ hxy)
  have hgu : p'.proj (c.toFun u) = a x := (c.proj_toFun u).trans (congrArg a hu)
  by_cases e : c.toFun u = f
  · exact .single ⟨u, v, e, hvf, huv⟩
  have hR := p'.arrow (a.monotone hxy)
  have hd1 : (p'.fibre (a x)).dim ⟨f, hf⟩ = 1 := (p'.dim_coe_fibre ⟨f, hf⟩).symm.trans h1
  have hgf' : c.toFun u ≤ f' := hvf ▸ c.toFun.monotone huv
  obtain ⟨s, hs, hsf'⟩ := hR.exists_lt_of_rel_of_ne (a' := ⟨c.toFun u, hgu⟩) (b := ⟨f', hf'⟩)
    hd1 h hgf' (fun e' ↦ e (congrArg Subtype.val e'))
  have hs0 : p'.dim s.1 = 0 :=
    (p'.dim_coe_fibre s).trans ((p'.fibre (a x)).dim_of_lt hs).2
  exact (ReflTransGen.single (liftRel_of_proj_eq hc hf s.2 hs.le)).tail
    (liftRel_of_dim_eq_zero hc hxy s.2 hf' hs0 hsf')

/-- **Coarsenings of bundles lift arrows**: over a surjective base map lifting arrows, every
arrow of the target total poset is the end of a chain of images of arrows of the source. -/
theorem reflTransGen_liftRel (hc : c.IsCoarsening) (hs : Function.Surjective a)
    (ha : ∀ ⦃u v : E'⦄, u ≤ v → ReflTransGen (LiftRel a) u v) ⦃f f' : F'⦄ (h : f ≤ f') :
    ReflTransGen (LiftRel c.toFun) f f' := by
  suffices key : ∀ v, ReflTransGen (LiftRel a) (p'.proj f) v → ∀ f', p'.proj f' = v → f ≤ f' →
      ReflTransGen (LiftRel c.toFun) f f' from key _ (ha (p'.proj.monotone h)) f' rfl h
  intro v hv
  induction hv with
  | refl =>
    intro f' hf' h
    obtain ⟨x, hx⟩ := hs (p'.proj f)
    exact .single (liftRel_of_proj_eq hc hx.symm (hf'.trans hx.symm) h)
  | @tail w v hw hst ih =>
    intro f' hf' h
    obtain ⟨x, y, rfl, rfl, hxy⟩ := hst
    have hux : p'.proj f ≤ a x := reflTransGen_liftRel_le a.monotone hw
    obtain ⟨g, hfg, hgf'⟩ :=
      (p'.arrow_comp hux (a.monotone hxy) ⟨f, rfl⟩ ⟨f', hf'⟩).1 h
    exact (ih g.1 g.2 hfg).trans (reflTransGen_liftRel_of_le hc hxy g.2 hf' hgf')

/-- **Monotone regular ends descend along endpoint-preserving coarsenings** over base maps that
lift arrows: an arrow of the target base is a chain of images of source arrows, and each fibre
map identifies the end types of the source fibre with those of the target fibre. -/
theorem regEndsMono (hc : c.IsCoarsening) (he : c.IsEndPres)
    (ha : ∀ ⦃u v : E'⦄, u ≤ v → ReflTransGen (LiftRel a) u v) (hp : p.RegEndsMono) :
    p'.RegEndsMono := by
  intro u v huv
  have hch := ha huv
  clear huv
  induction hch with
  | refl => exact ⟨fun h ↦ h, fun h ↦ h⟩
  | tail _ hst ih =>
    obtain ⟨x, y, rfl, rfl, hxy⟩ := hst
    have hx : (c.fib x).IsEPC := ⟨hc x, he x⟩
    have hy : (c.fib y).IsEPC := ⟨hc y, he y⟩
    exact ⟨fun h ↦ (OneTrussStr.Hom.lOpen_iff hy).1 ((hp hxy).1
        ((OneTrussStr.Hom.lOpen_iff hx).2 (ih.1 h))),
      fun h ↦ (OneTrussStr.Hom.rOpen_iff hy).1 ((hp hxy).2
        ((OneTrussStr.Hom.rOpen_iff hx).2 (ih.2 h)))⟩

end Bundle.HomOver

/-! ### Towers -/

namespace Tower

/-- **Monotone regular ends descend along endpoint-preserving coarsenings of towers** over a
surjective base map lifting arrows (for instance the identity). -/
theorem Hom.regEndsMono_of_isCoarsening : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → c.IsCoarsening → c.IsEndPres →
    Function.Surjective α → (∀ ⦃u v : B'⦄, u ≤ v → ReflTransGen (LiftRel α) u v) →
    T.RegEndsMono → T'.RegEndsMono
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩, ⟨hc, hh⟩, ⟨he, hhe⟩, hs, hα, ⟨hp, ht⟩ =>
    ⟨fun hn ↦ c.regEndsMono hc he hα (hp hn),
      Hom.regEndsMono_of_isCoarsening h hh hhe (hc.surjective hs) (c.reflTransGen_liftRel hc hs hα)
        ht⟩

/-- Monotone regular ends descend along endpoint-preserving coarsenings of towers over the
identity. -/
theorem Hom.regEndsMono_of_isCoarsening_id {n : ℕ} {B : PartOrd.{u}} {T T' : Tower n B}
    (c : T.Hom T' OrderHom.id) (hc : c.IsCoarsening) (he : c.IsEndPres) (hT : T.RegEndsMono) :
    T'.RegEndsMono :=
  c.regEndsMono_of_isCoarsening hc he Function.surjective_id
    (fun u v h ↦ .single ⟨u, v, rfl, rfl, h⟩) hT

end Tower

end FCT.Truss

/-! ### The converse of the classification without a hypothesis on the target -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
  {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)] {I' : Type*} {g : W (Fin.last n) → I'}
  [Fact (IsEntrAntisymm g)]

/-- **Targets of endpoint-preserving coarsenings of entrance path trusses have monotone regular
ends** whenever the entrance path truss has. -/
theorem regEndsMono_of_isEP {M : NMesh n} {hΦ : M.HasEntrBundles} {hR : M.Refines Z f}
    (hE : (ETrsGen M hΦ).RegEndsMono)
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (c : LSTower.Coarsening (M.strTruss hΦ hR) N) (hc : c.IsEP) : N.tower.toTower.RegEndsMono := by
  obtain ⟨d, hd, hde, -⟩ := Tower.exists_hom_of_isEPCoarsening (ETrsGen M hΦ) N.tower c.toFun hc
  exact d.regEndsMono_of_isCoarsening_id hd hde hE

/-- **The converse of the classification, with hypotheses on the refining meshes only**
(DD arXiv:2112.14700, Thm 5.4, from trusses to stratifications): `exists_framedHomeo` with the
monotone regular ends of the target truss derived from those of the entrance path truss of its
refining mesh. -/
theorem IsNormalizedOf.exists_framedHomeo_of_src {o : Prop}
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (hL : ∀ M : NMesh n, M.IsBundleTower → (o → M.IsOpenTower) → M.HasSingularLimits)
    (hE : ∀ (M : NMesh n) (hΦ : M.HasEntrBundles), M.IsBundleTower → (o → M.IsOpenTower) →
      (ETrsGen M hΦ).RegEndsMono) (ψ : FPos f ≃o FPos g)
    (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂) (hI : I.IsEP) :
    ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨-, -, M₂, hΦ₂, hR₂, hB₂, hO₂, c₂, hc₂⟩ := id hN₂
  exact hN₁.exists_framedHomeo hN₂ hL hE (regEndsMono_of_isEP (hE M₂ hΦ₂ hB₂ hO₂) c₂ hc₂) ψ I hI

/-- **The converse of the classification for supports with monotone open ends**
(DD arXiv:2112.14700, Thm 5.4, from trusses to stratifications, any end types, every `n`): if
`Z` and `W` carry `n`-meshes with monotone open ends below the top, relabelled normalized
stratified trusses of `f` and `g` related by an endpoint-preserving coarsening come from framed
stratified homeomorphic stratifications. -/
theorem IsNormalizedOf.exists_framedHomeo_of_regEndsMono {o : Prop} {M₀ : NMesh n}
    (hM₀ : M₀.RegEndsMono) (hM₀Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ Z k)
    {M₀' : NMesh n} (hM₀' : M₀'.RegEndsMono)
    (hM₀'W : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀'.Mem k ((), v) ↔ v ∈ W k)
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂) (ψ : FPos f ≃o FPos g)
    (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂) (hI : I.IsEP) :
    ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨-, -, M₁, hΦ₁, hR₁, hB₁, -, c₁, hc₁⟩ := hN₁
  obtain ⟨-, -, M₂, hΦ₂, hR₂, hB₂, -, c₂, hc₂⟩ := hN₂
  have hME₁ : M₁.RegEndsMono := regEndsMono_of_mem_iff hM₀ (mem_iff_of_support hR₁.supp hM₀Z)
  have hME₂ : M₂.RegEndsMono := regEndsMono_of_mem_iff hM₀' (mem_iff_of_support hR₂.supp hM₀'W)
  have hE₂ := regEndsMono_ETrsGen M₂ hME₂ hΦ₂
  exact exists_framedHomeo_of_coarsenings hB₁ (hasSingularLimits_of_regEndsMono M₁ hB₁ hME₁) hΦ₁
    hR₁ (regEndsMono_ETrsGen M₁ hME₁ hΦ₁) hB₂ (hasSingularLimits_of_regEndsMono M₂ hB₂ hME₂) hΦ₂
    hR₂ hE₂ (regEndsMono_of_isEP hE₂ c₂ hc₂) ψ ((c₁.mapLabel _).comp I)
    ((show (c₁.mapLabel ψ.monotone.functor).IsEP from hc₁).comp hI) c₂ hc₂

/-- **Normalized stratified trusses classify flat framed stratifications on supports with
monotone open ends** (DD arXiv:2112.14700, Thm 5.4, both directions, any end types, every `n`):
if `Z` and `W` carry `n`-meshes with monotone open ends below the top, then for normalized
stratified trusses `N₁` of `f` and `N₂` of `g` there is a framed homeomorphism `Z ≅ W` carrying
the strata of `f` to the strata of `g` if and only if `N₁` and `N₂` are isomorphic after
relabelling along an isomorphism of entrance path posets. -/
theorem classify_iff_of_regEndsMono {M₀ : NMesh n} (hM₀ : M₀.RegEndsMono)
    (hM₀Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ Z k)
    {M₀' : NMesh n} (hM₀' : M₀'.RegEndsMono)
    (hM₀'W : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀'.Mem k ((), v) ↔ v ∈ W k)
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf False Z f N₁) (hN₂ : IsNormalizedOf False W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso := by
  constructor
  · rintro ⟨E, hfg⟩
    obtain ⟨I, hI, -⟩ := classify_iso_of_regEndsMono hM₀' hM₀'W hN₁ hN₂ E hfg
    exact ⟨_, I, hI⟩
  · rintro ⟨ψ, I, hI⟩
    obtain ⟨E, hE⟩ := IsNormalizedOf.exists_framedHomeo_of_regEndsMono hM₀ hM₀Z hM₀' hM₀'W hN₁
      hN₂ ψ I hI.isEP
    exact ⟨E, eq_iff_of_fpos E ψ hE⟩

end NMesh

end FCT.Mesh
