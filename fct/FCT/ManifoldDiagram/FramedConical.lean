module

public import FCT.Coarsening.ClassifyConverse

/-!
# Framed conicality (MD arXiv:2208.13758, Defn. 2.1.3)

MD calls a stratification `f` of the open cube *framed conical at `z`* if `z` has a framed
stratified neighbourhood `φ : 𝕀ᵏ × (𝕀ⁿ⁻ᵏ, cone(l)) ↪ (𝕀ⁿ, f)` with `z ∈ φ(𝕀ᵏ × 0)`, for some
stratification `l` (the link) of the boundary of the cube `𝕀ⁿ⁻ᵏ`.  We state this on flat framed
supports `Z` (stages `Z k ⊆ ℝᵏ`, as in the classification of stratifications,
FCT/Coarsening/Classify.lean), with the stratification `f` of `Z n`.

* `openCube n`: the open cube `(-1, 1)ⁿ`.
* `IsConeStrat g`: `g : ℝᵐ → Option J` is the open cone on a link: the cone point `0` is its
  own stratum `none`, and `g` is constant along open rays.  Restricting `g` to the boundary of the
  cube gives the link `l`, and the cube is identified with the open cone on its boundary by
  `(x, λ) ↦ λ x` (MD Term. 2.1.2), so `g = cone(l)`.
* `NMesh.FramedEmb Z`: a framed open embedding of the open cube into `Z`, given by its maps on
  all coordinate projections (MD Term. 1.3.44: a map is framed if it descends along the
  projections `ℝⁿ → ℝⁱ`).  Only the top map is required to be an open embedding.
* **`NMesh.FramedConicalAt Z f z`**: the definition.  The neighbourhood is a substratification:
  it is constant on strata of `𝕀ᵏ × cone(g)` (a stratified map, MD Recoll. 1.1.7), and its map
  of strata reflects identities (conservative), tested on formal entrance paths (the closure of
  a stratum meeting another).
* `NMesh.framedConicalAt_model`: the model `𝕀ᵏ × cone(g)` is framed conical along `𝕀ᵏ × 0`.
* **`NMesh.FramedConicalAt.map`**, **`NMesh.framedConicalAt_iff`**: framed conicality is
  invariant under framed homeomorphisms that match strata.
* **`NMesh.IsNormalizedOf.framedConical_iff`**: with the classification of open stratifications
  (`classify_iff_open`), framed conicality depends only on the normalized stratified truss: two
  stratifications whose normalized trusses are isomorphic are both framed conical or both not.
  This is the first step of MD's proof of Thm. 2.3.3.  The comparison with combinatorial
  conicality is proved for `n = 1` in FCT/ManifoldDiagram/FramedConicalOne.lean.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss

namespace FCT.Mesh

/-- **The open cube** `(-1, 1)ⁿ` (MD Notn. 2.1.1). -/
def openCube (n : ℕ) : Set (Fin n → ℝ) := {v | ∀ i, v i ∈ Ioo (-1 : ℝ) 1}

lemma init_mem_openCube {k : ℕ} {v : Fin (k + 1) → ℝ} (h : v ∈ openCube (k + 1)) :
    Fin.init v ∈ openCube k := fun _ => h _

/-- **The open cone on a cubical link** (MD Term. 2.1.2, Recoll. 1.1.12): the
labelling `g` of `ℝᵐ` has the cone point as its own stratum `none`, and is constant along open
rays, so it is `cone(l)` for `l` its restriction to the boundary of the cube. -/
structure IsConeStrat {m : ℕ} {J : Type*} (g : (Fin m → ℝ) → Option J) : Prop where
  zero : g 0 = none
  ne_zero : ∀ v, v ≠ 0 → g v ≠ none
  smul : ∀ v (t : ℝ), 0 < t → g (t • v) = g v

namespace NMesh

variable {n : ℕ}

/-- **A framed open embedding of the open cube** into flat framed stages `Z`: maps on all
coordinate projections, commuting with forgetting the last coordinate, whose top map is an open
embedding. -/
structure FramedEmb (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) where
  /-- The maps on the coordinate projections. -/
  φ : ∀ k : Fin (n + 1), openCube k → Z k
  framed : ∀ (k : ℕ) (hk : k < n) (p : openCube (k + 1)),
    Fin.init (φ ⟨k + 1, by omega⟩ p).1 = (φ ⟨k, by omega⟩ ⟨Fin.init p.1, init_mem_openCube p.2⟩).1
  isOpenEmbedding : IsOpenEmbedding (φ (Fin.last n))

/-- The labels of `𝕀ᵏ × cone(g)` on `𝕀ⁿ`, `n = k + m`: the cone label of the last `m`
coordinates. -/
def coneLabel {J : Type*} (k m : ℕ) (h : k + m = n) (g : (Fin m → ℝ) → Option J)
    (p : openCube n) : Option J :=
  g fun i => p.1 ⟨k + i, by omega⟩

/-- **Framed conicality at a point** (MD Defn. 2.1.3): there are a cone stratification `g` of
`ℝᵐ` and a framed open embedding `U` of `𝕀ᵏ × (𝕀ᵐ, g)` into `(Z, f)`, `k + m = n`, which is a
substratification (constant on strata, and conservative on formal entrance paths), with `z` in the
image of `𝕀ᵏ × 0`. -/
def FramedConicalAt (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) (z : Z (Fin.last n)) : Prop :=
  ∃ (k m : ℕ) (h : k + m = n) (J : Type) (g : (Fin m → ℝ) → Option J) (U : FramedEmb Z),
    IsConeStrat g ∧
    (∀ p q, coneLabel k m h g p = coneLabel k m h g q → f (U.φ _ p) = f (U.φ _ q)) ∧
    (∀ p q, p ∈ closure {r | coneLabel k m h g r = coneLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → coneLabel k m h g p = coneLabel k m h g q) ∧
    ∃ p : openCube n, (∀ j : Fin n, k ≤ j.val → p.1 j = 0) ∧ U.φ _ p = z

/-- The open cubes as flat framed stages. -/
abbrev cubes (n : ℕ) : ∀ k : Fin (n + 1), Set (Fin k → ℝ) := fun k => openCube k

/-- **The model `𝕀ᵏ × cone(g)` is framed conical along `𝕀ᵏ × 0`.** -/
theorem framedConicalAt_model {J : Type} (k m : ℕ) (h : k + m = n) {g : (Fin m → ℝ) → Option J}
    (hg : IsConeStrat g) (p : openCube n) (hp : ∀ j : Fin n, k ≤ j.val → p.1 j = 0) :
    FramedConicalAt (cubes n) (coneLabel k m h g) p :=
  ⟨k, m, h, J, g, ⟨fun _ q => q, fun _ _ _ => rfl, IsOpenEmbedding.id⟩, hg, fun _ _ h => h,
    fun _ _ _ h => h, p, hp, rfl⟩

variable {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Framed homeomorphisms matching strata carry framed conical points to framed conical
points.** -/
theorem FramedConicalAt.map (E : FramedHomeo Z W) {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z'))
    {z : Z (Fin.last n)} (h : FramedConicalAt Z f z) : FramedConicalAt W g (E.e _ z) := by
  obtain ⟨k, m, hkm, J, c, U, hc, hs, hcons, p, hp0, hpz⟩ := h
  refine ⟨k, m, hkm, J, c, ⟨fun i q => E.e i (U.φ i q), fun i hi q => ?_,
    (E.e _).isOpenEmbedding.comp U.isOpenEmbedding⟩, hc, fun p q hpq => (hfg _ _).1 (hs p q hpq),
    fun p q hp he => hcons p q hp ((hfg _ _).2 he), p, hp0, by rw [← hpz]⟩
  have hz : Fin.init (U.φ ⟨i + 1, by omega⟩ q).1 ∈ Z ⟨i, by omega⟩ := by
    rw [U.framed i hi q]; exact (U.φ _ _).2
  have e : (⟨Fin.init (U.φ ⟨i + 1, by omega⟩ q).1, hz⟩ : Z ⟨i, by omega⟩) =
      U.φ ⟨i, by omega⟩ ⟨Fin.init q.1, init_mem_openCube q.2⟩ := Subtype.ext (U.framed i hi q)
  rw [E.framed i hi _ hz, e]

/-- **Framed conicality is invariant under framed homeomorphisms matching strata.** -/
theorem framedConicalAt_iff (hZ : FramedHomeo.ProjClosed Z) (E : FramedHomeo Z W) {I I' : Type*}
    {f : Z (Fin.last n) → I} {g : W (Fin.last n) → I'}
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) (z : Z (Fin.last n)) :
    FramedConicalAt W g (E.e _ z) ↔ FramedConicalAt Z f z := by
  refine ⟨fun h => ?_, fun h => h.map E hfg⟩
  have hgf : ∀ w w', g w = g w' ↔ f ((E.symm hZ).e _ w) = f ((E.symm hZ).e _ w') := by
    intro w w'
    change _ ↔ f ((E.e _).symm w) = f ((E.e _).symm w')
    rw [hfg, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have := h.map (E.symm hZ) hgf
  change FramedConicalAt Z f ((E.e _).symm (E.e _ z)) at this
  rwa [Homeomorph.symm_apply_apply] at this

variable {I I' : Type*} {f : Z (Fin.last n) → I} {g : W (Fin.last n) → I'}
  [Fact (IsEntrAntisymm f)] [Fact (IsEntrAntisymm g)]

/-- **Framed conicality depends only on the normalized stratified truss** (the first step of MD's
proof of Thm. 2.3.3, from DD arXiv:2112.14700 Thm 5.4 for open meshes): if the normalized trusses
of `f` and `g` are isomorphic after relabelling along `ψ`, then `f` is framed conical everywhere
iff `g` is. -/
theorem IsNormalizedOf.framedConical_iff
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf True Z f N₁) (hN₂ : IsNormalizedOf True W g N₂)
    (ψ : FPos f ≃o FPos g) (c : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hc : c.IsIso) : (∀ z, FramedConicalAt Z f z) ↔ ∀ w, FramedConicalAt W g w := by
  obtain ⟨E, hE⟩ := (classify_iff_open hN₁ hN₂).2 ⟨ψ, c, hc⟩
  have hZ : FramedHomeo.ProjClosed Z := by
    obtain ⟨-, -, M, -, hR, -⟩ := hN₁
    exact projClosed_of_mem hR.supp
  refine ⟨fun h w => ?_, fun h z => (framedConicalAt_iff hZ E hE z).1 (h _)⟩
  obtain ⟨z, rfl⟩ := (E.e _).surjective w
  exact (h z).map E hE

end NMesh

end FCT.Mesh
