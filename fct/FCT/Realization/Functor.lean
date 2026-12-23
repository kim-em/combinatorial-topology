module

public import FCT.Realization.GeneralBundle

/-!
# Functoriality of the entrance path truss

Maps of truss towers and of mesh towers, and the entrance path truss on maps (Dorn–Douglas,
*Framed combinatorial topology*, Def 4.77 and Notn 4.78, arXiv:2112.14700).

* **`FCT.Truss.Tower.Hom`**: a map of truss towers over a base map, level by level, with identities
  and associative composition.
* **`FCT.Mesh.StratMap`**: a stratified map together with its map of labels, inducing the map of
  entrance path posets **`StratMap.fpos`** (functorial on the nose).
* **`FCT.Mesh.MeshFamily.Hom`**: a map of 1-mesh families over a stratified base map, fibrewise
  monotone (Def 4.24), and **`MeshFamily.Hom.entrMap`**, its entrance path 1-truss bundle map.
* **`FCT.Mesh.MeshTower.Hom`**: maps of mesh towers (Def 4.54), and **`FCT.Mesh.ETrsGen.map`**
  with **`ETrsGen.map_id`** and **`ETrsGen.map_comp`**: `ETrs` is a functor.

Classifying meshes of closed truss maps, and naturality of the isomorphisms `ETrs (CMsh T) ≅ T`,
are in `FCT.Realization.MapReal`; classifying meshes of maps of general trusses are not
formalized.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss

/-! ### Maps of truss towers -/

namespace FCT.Truss.Tower

universe u

/-- A **map of truss towers** over a base map `α`: a map of the bottom bundles over `α`, and a map
of the upper towers over its total map (DD Rmk 2.187). -/
def Hom : {n : ℕ} → {B B' : PartOrd.{u}} → Tower n B → Tower n B' → (B →o B') → Type u
  | 0, _, _, _, _, _ => PUnit
  | _ + 1, _, _, ⟨_, p, t⟩, ⟨_, p', t'⟩, α => Σ c : p.HomOver p' α, Hom t t' c.toFun

/-- The identity map of a tower. -/
def Hom.id : {n : ℕ} → {B : PartOrd.{u}} → (T : Tower n B) → T.Hom T OrderHom.id
  | 0, _, _ => PUnit.unit
  | _ + 1, _, ⟨_, p, t⟩ => ⟨Bundle.HomOver.id p, Hom.id t⟩

/-- Composition of maps of towers. -/
def Hom.comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} → T.Hom T' α → T'.Hom T'' β →
    T.Hom T'' (β.comp α)
  | 0, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    ⟨c.comp d, Hom.comp h k⟩

theorem Hom.id_comp : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → (h : T.Hom T' α) → (Hom.id T).comp h = h
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => by
    simp only [Hom.id, Hom.comp]
    exact Sigma.ext rfl (heq_of_eq (Hom.id_comp h))

theorem Hom.comp_id : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → (h : T.Hom T' α) → h.comp (Hom.id T') = h
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => by
    simp only [Hom.id, Hom.comp]
    exact Sigma.ext rfl (heq_of_eq (Hom.comp_id h))

theorem Hom.comp_assoc : {n : ℕ} → {B B' B'' B''' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {T'' : Tower n B''} → {T''' : Tower n B'''} → {α : B →o B'} →
    {β : B' →o B''} → {γ : B'' →o B'''} → (h : T.Hom T' α) → (k : T'.Hom T'' β) →
    (l : T''.Hom T''' γ) → (h.comp k).comp l = h.comp (k.comp l)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨d, k⟩,
    ⟨e, l⟩ => by
    simp only [Hom.comp]
    exact Sigma.ext rfl (heq_of_eq (Hom.comp_assoc h k l))

/-- Two maps of truss towers, possibly over different base maps, **agree** if their total maps
agree on every level. -/
def Hom.Eqv : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α β : B →o B'} → T.Hom T' α → T.Hom T' β → Prop
  | 0, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    (∀ e, c.toFun e = d.toFun e) ∧ Hom.Eqv h k

end FCT.Truss.Tower

/-! ### Stratified maps and entrance path posets -/

namespace FCT.Mesh

universe u v

/-- A **stratified map**: a continuous map carrying strata into strata, with its map of labels. -/
structure StratMap {X : Type u} [TopologicalSpace X] {I : Type v} (τ : X → I)
    {Y : Type u} [TopologicalSpace Y] {J : Type v} (τ' : Y → J) where
  /-- The map of spaces. -/
  toFun : X → Y
  continuous : Continuous toFun
  /-- The map of labels. -/
  lab : I → J
  comm : ∀ x, τ' (toFun x) = lab (τ x)

namespace StratMap

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ' : Y → J}
  {Z : Type u} [TopologicalSpace Z] {K : Type v} {τ'' : Z → K}

/-- The identity. -/
def id (τ : X → I) : StratMap τ τ := ⟨fun x ↦ x, continuous_id, fun i ↦ i, fun _ ↦ rfl⟩

/-- Composition. -/
def comp (f : StratMap τ τ') (g : StratMap τ' τ'') : StratMap τ τ'' :=
  ⟨fun x ↦ g.toFun (f.toFun x), g.continuous.comp f.continuous, fun i ↦ g.lab (f.lab i),
    fun x ↦ by rw [g.comm, f.comm]⟩

/-- Stratified maps preserve formal entrance paths. -/
theorem closureMeets (f : StratMap τ τ') {i j : I} (h : ClosureMeets τ i j) :
    ClosureMeets τ' (f.lab i) (f.lab j) := by
  obtain ⟨x, hx, hxj⟩ := h
  refine ⟨f.toFun x, map_mem_closure f.continuous hx fun y hy ↦ ?_, ?_⟩
  · simp only [mem_preimage, mem_singleton_iff, f.comm] at hy ⊢; rw [hy]
  · simp only [mem_preimage, mem_singleton_iff, f.comm] at hxj ⊢; rw [hxj]

theorem entr (f : StratMap τ τ') {i j : I} (h : Entr τ i j) : Entr τ' (f.lab i) (f.lab j) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (f.closureMeets hs)

/-- **The entrance path poset is functorial** in stratified maps. -/
def fpos [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] (f : StratMap τ τ') :
    FPos τ →o FPos τ' where
  toFun t := ⟨f.lab t.1, by
    obtain ⟨x, hx⟩ := t.2
    exact ⟨f.toFun x, by rw [mem_preimage, f.comm, hx]; rfl⟩⟩
  monotone' _ _ h := f.entr h

@[simp] lemma fpos_val [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] (f : StratMap τ τ')
    (t : FPos τ) : (f.fpos t).1 = f.lab t.1 := rfl

lemma fpos_id [Fact (IsEntrAntisymm τ)] : (StratMap.id τ).fpos = OrderHom.id := rfl

lemma fpos_comp [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] [Fact (IsEntrAntisymm τ'')]
    (f : StratMap τ τ') (g : StratMap τ' τ'') : (f.comp g).fpos = g.fpos.comp f.fpos := rfl

end StratMap

/-! ### Maps of 1-mesh families -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {B'' : Type u} [TopologicalSpace B''] {S'' : Type v} {σ'' : B'' → S''}

/-- A **map of 1-mesh families** over a stratified base map: a stratified map of total spaces over
the base map, monotone on fibres (DD Def 4.24). -/
structure Hom (F : MeshFamily σ) (F' : MeshFamily σ') (f : StratMap σ σ') extends
    StratMap F.tot F'.tot where
  fst : ∀ p, (toFun p).1.1 = f.toFun p.1.1
  mono : ∀ p q : F.total, p.1.1 = q.1.1 → p.1.2 ≤ q.1.2 → (toFun p).1.2 ≤ (toFun q).1.2

variable {F : MeshFamily σ} {F' : MeshFamily σ'} {F'' : MeshFamily σ''}

/-- The identity map. -/
def Hom.id (F : MeshFamily σ) : Hom F F (StratMap.id σ) :=
  ⟨StratMap.id F.tot, fun _ ↦ rfl, fun _ _ _ h ↦ h⟩

/-- Composition. -/
def Hom.comp {f : StratMap σ σ'} {g : StratMap σ' σ''} (c : Hom F F' f) (d : Hom F' F'' g) :
    Hom F F'' (f.comp g) :=
  ⟨c.toStratMap.comp d.toStratMap, fun p ↦ by
    change (d.toFun (c.toFun p)).1.1 = g.toFun (f.toFun p.1.1)
    rw [d.fst, c.fst], fun p q hpq h ↦ d.mono _ _ (by rw [c.fst, c.fst, hpq]) (c.mono p q hpq h)⟩

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] [Fact (IsEntrAntisymm σ'')]

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
/-- The base label of the image of a sheet. -/
lemma Hom.lab_fst {f : StratMap σ σ'} (c : Hom F F' f) (t : FPos F.tot) :
    (c.lab t.1).1 = f.lab t.1.1 := by
  obtain ⟨p, hp⟩ := t.2
  have hp : F.tot p = t.1 := hp
  rw [← hp, ← c.comm]
  change σ' (c.toFun p).1.1 = f.lab (σ p.1.1)
  rw [c.fst, f.comm]

/-- **The entrance path 1-truss bundle is functorial** (DD Def 4.77, entrance path truss bundle
maps). -/
def Hom.entrMap {f : StratMap σ σ'} (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle) :
    (F.entrBundleGen hF).HomOver (F'.entrBundleGen hF') f.fpos where
  toFun := c.toStratMap.fpos
  proj_toFun t := Subtype.ext (c.lab_fst t)
  frame_mono x s t hst := by
    change ht s ≤ ht t at hst
    change (c.lab s.1.1).2 ≤ (c.lab t.1.1).2
    rcases hst.lt_or_eq with hst | heq
    swap
    · rw [ht_injective heq]
    obtain ⟨b, hb⟩ := x.2
    have hb : σ b = x.1 := hb
    obtain ⟨ys, hys, hs⟩ := exists_height (F := F) b (k := ht s) (by rw [hb]; exact (ht_mem s).1)
      (by rw [hb]; exact (ht_mem s).2)
    obtain ⟨yt, hyt, ht'⟩ := exists_height (F := F) b (k := ht t) (by rw [hb]; exact (ht_mem t).1)
      (by rw [hb]; exact (ht_mem t).2)
    have hps : F.tot ⟨(b, ys), hys⟩ = s.1.1 := by rw [Fib.eq s]; exact Prod.ext hb hs
    have hpt : F.tot ⟨(b, yt), hyt⟩ = t.1.1 := by rw [Fib.eq t]; exact Prod.ext hb ht'
    rw [← hps, ← hpt, ← c.comm, ← c.comm]
    have hy : ys ≤ yt := (lt_of_height_lt (by rw [hs, ht']; exact hst)).le
    have hm := c.mono ⟨(b, ys), hys⟩ ⟨(b, yt), hyt⟩ rfl hy
    change F'.height _ _ ≤ F'.height _ _
    rw [c.fst ⟨(b, ys), hys⟩, c.fst ⟨(b, yt), hyt⟩]
    exact height_mono hm

end MeshFamily

/-! ### Maps of mesh towers and the entrance path truss functor -/

namespace MeshTower

/-- A **map of mesh towers** over a stratified base map: a map of the bottom families, and a map of
the upper towers over its total map. -/
def Hom : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    MeshTower n σ → MeshTower n σ' → StratMap σ σ' → Type (max u v)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => PUnit
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, f =>
    Σ c : MeshFamily.Hom F F' f, Hom T T' c.toStratMap

/-- The identity map. -/
def Hom.id : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.Hom T (StratMap.id σ)
  | 0, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, ⟨F, T⟩ => ⟨MeshFamily.Hom.id F, Hom.id T⟩

/-- Composition. -/
def Hom.comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {T'' : MeshTower n σ''} →
    {f : StratMap σ σ'} → {g : StratMap σ' σ''} → T.Hom T' f → T'.Hom T'' g → T.Hom T'' (f.comp g)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    ⟨c.comp d, Hom.comp h k⟩

/-- Two maps of mesh towers, possibly over different base maps, **agree** if their maps of total
spaces agree on every level.  Their label maps then agree on the labels of nonempty strata
(`MeshFamily.Hom.lab_eq_of_toFun`); off those they carry no information. -/
def Hom.Eqv : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → T.Hom T' f →
    T.Hom T' g → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    (∀ z, c.toFun z = d.toFun z) ∧ Hom.Eqv h k

end MeshTower

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f g : StratMap σ σ'}

/-- Maps of 1-mesh families with the same total map have the same label map on the labels of
nonempty strata. -/
lemma Hom.lab_eq_of_toFun {c : Hom F F' f} {d : Hom F F' g} (h : ∀ z, c.toFun z = d.toFun z)
    {t : S × ℕ} (ht : (F.tot ⁻¹' {t}).Nonempty) : c.lab t = d.lab t := by
  obtain ⟨z, rfl⟩ := ht
  rw [← c.comm, ← d.comm, h]

end MeshFamily

/-- **The entrance path truss functor on maps** (DD Def 4.77, Notn 4.78): a map of mesh towers
whose stages have entrance path truss bundles induces a map of their entrance path trusses over the
induced map of entrance path posets of the bases. -/
def ETrsGen.map : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) → {f : StratMap σ σ'} → T.Hom T' f →
    (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩ =>
    ⟨c.entrMap hF hF', ETrsGen.map hT hT' h⟩

/-- **`ETrs` preserves identities.** -/
theorem ETrsGen.map_id : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) →
    ETrsGen.map hT hT (MeshTower.Hom.id T) = Tower.Hom.id (ETrsGen T hT)
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨_, hT⟩ => by
    simp only [ETrsGen.map, MeshTower.Hom.id, ETrsGen, Tower.Hom.id]
    exact Sigma.ext rfl (heq_of_eq (ETrsGen.map_id T hT))

/-- **`ETrs` preserves composition.** -/
theorem ETrsGen.map_comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {B'' : Type u} →
    [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} → [Fact (IsEntrAntisymm σ'')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {T'' : MeshTower n σ''} →
    (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) → (hT'' : T''.HasEntrBundles) → {f : StratMap σ σ'} →
    {g : StratMap σ' σ''} → (h : T.Hom T' f) → (k : T'.Hom T'' g) →
    ETrsGen.map hT hT'' (h.comp k) = (ETrsGen.map hT hT' h).comp (ETrsGen.map hT' hT'' k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, hT⟩,
    ⟨_, hT'⟩, ⟨_, hT''⟩, _, _, ⟨_, h⟩, ⟨_, k⟩ => by
    simp only [ETrsGen.map, MeshTower.Hom.comp, ETrsGen, Tower.Hom.comp]
    exact Sigma.ext rfl (heq_of_eq (ETrsGen.map_comp hT hT' hT'' h k))

/-- **`ETrs` respects agreement of maps.** -/
theorem ETrsGen.map_congr : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) → {f g : StratMap σ σ'} →
    {h : T.Hom T' f} → {k : T.Hom T' g} → h.Eqv k →
    (ETrsGen.map hT hT' h).Eqv (ETrsGen.map hT hT' k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, hT⟩, ⟨_, hT'⟩, _, _, ⟨_, _⟩, ⟨_, _⟩,
    ⟨he, hk⟩ =>
    ⟨fun t ↦ Subtype.ext (MeshFamily.Hom.lab_eq_of_toFun he t.2), ETrsGen.map_congr hT hT' hk⟩

end FCT.Mesh
