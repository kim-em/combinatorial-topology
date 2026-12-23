module

public import FCT.Realization.HomSpace
public import FCT.Realization.MapGen

/-!
# Hom spaces of open mesh towers and regular maps

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Prop 4.81 (open case) and the
nonemptiness half of Prop 4.99 (open case).

* **`MeshFamily.Hom.IsRegular`**, **`MeshTower.Hom.IsRegular`**: maps sending regular strata to
  regular strata; `MeshTower.isRegular_map_iff`: exactly the maps whose entrance path truss map is
  regular.
* **`MeshFamily.Hom.eventually_tot_eq_open`**: near a regular map `c` out of a family with open
  fibres, every map over a base map keeping the base stratum of `z` sends `z` to the stratum of
  `c z`. A cut of the source has regular points on both sides; `c` sends them to the two interval
  sheets around the image cut, and so does every nearby map, so it sends the cut between them to
  the image cut.
* **`MeshTower.RegHomSp`**, **`MeshTower.etrsReg`**, **`MeshTower.RegFib`**: the space of regular
  maps, the entrance path truss functor on it, and its fibres.
* **`MeshTower.isLocallyConstant_etrsReg`** (DD Prop 4.81, open case): on regular maps out of an
  open mesh tower over a base with finitely many strata, the entrance path truss map is locally
  constant; `continuous_etrsReg`: it is continuous into the discrete set of truss maps.
* **`exists_etrsReg_eq`**: for open `n`-meshes with singular limits, every regular map of entrance
  path trusses is the image of a regular map of meshes, so the fibres of `etrsReg` over regular
  truss maps are nonempty.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

universe u v

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-- In an open fibre, a cut has points of the interval sheet just above it, accumulating at it. -/
lemma exists_upper_of_cut {b : B} (hb : ¬ F.hiClosed (σ b)) {i : ℕ} (hi : i < F.ncut (σ b)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ p : F.total, F.tot p = (σ b, 2 * (i + 1)) ∧
      p.1 = (b, (1 - t) * ((F.cut (σ b) i b +
        if i + 1 < F.ncut (σ b) then F.cut (σ b) (i + 1) b else F.hi b) / 2) +
        t * F.cut (σ b) i b) := by
  intro t ⟨ht₀, ht₁⟩
  set U := if i + 1 < F.ncut (σ b) then F.cut (σ b) (i + 1) b else F.hi b
  have hcm := F.cut_mem b hi
  have hlo := F.lo_le_of_mem hcm
  have hUhi : U ≤ F.hi b := by
    simp only [U]
    split_ifs with h
    · exact F.le_hi_of_mem (F.cut_mem b h)
    · exact le_rfl
  have hcU : F.cut (σ b) i b < U := by
    simp only [U]
    split_ifs with h
    · exact F.cut_lt b (Nat.lt_succ_self i) h
    · rcases hcm.2 with h' | h'
      · exact h'
      · exact absurd h'.1 hb
  set y := (1 - t) * ((F.cut (σ b) i b + U) / 2) + t * F.cut (σ b) i b
  have hy₁ : F.cut (σ b) i b < y := by simp only [y]; nlinarith
  have hy₂ : y < U := by simp only [y]; nlinarith
  refine ⟨⟨(b, y), Or.inl (by linarith), Or.inl (by linarith)⟩, Prod.ext rfl ?_, rfl⟩
  change F.height b y = 2 * (i + 1)
  refine (height_eq_two_mul_iff (F := F) (b := b) (y := y) (by omega)).2
    ⟨fun _ ↦ by simpa using hy₁, fun h ↦ ?_⟩
  have : U = F.cut (σ b) (i + 1) b := by simp only [U, h, ↓reduceIte]
  rw [← this]; exact hy₂

/-- In an open fibre, a cut has points of the interval sheet just below it, accumulating at it. -/
lemma exists_lower_of_cut {b : B} (hb : ¬ F.loClosed (σ b)) {i : ℕ} (hi : i < F.ncut (σ b)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ p : F.total, F.tot p = (σ b, 2 * i) ∧
      p.1 = (b, (1 - t) * ((F.cut (σ b) i b +
        if 1 ≤ i then F.cut (σ b) (i - 1) b else F.lo b) / 2) +
        t * F.cut (σ b) i b) := by
  intro t ⟨ht₀, ht₁⟩
  set L := if 1 ≤ i then F.cut (σ b) (i - 1) b else F.lo b
  have hcm := F.cut_mem b hi
  have hhi := F.le_hi_of_mem hcm
  have hLlo : F.lo b ≤ L := by
    simp only [L]
    split_ifs with h
    · exact F.lo_le_of_mem (F.cut_mem b (by omega))
    · exact le_rfl
  have hLc : L < F.cut (σ b) i b := by
    simp only [L]
    split_ifs with h
    · exact F.cut_lt b (by omega) hi
    · rcases hcm.1 with h' | h'
      · exact h'
      · exact absurd h'.1 hb
  set y := (1 - t) * ((F.cut (σ b) i b + L) / 2) + t * F.cut (σ b) i b
  have hy₁ : L < y := by simp only [y]; nlinarith
  have hy₂ : y < F.cut (σ b) i b := by simp only [y]; nlinarith
  refine ⟨⟨(b, y), Or.inl (by linarith), Or.inl (by linarith)⟩, Prod.ext rfl ?_, rfl⟩
  change F.height b y = 2 * i
  refine (height_eq_two_mul_iff (F := F) (b := b) (y := y) hi.le).2 ⟨fun h ↦ ?_, fun _ ↦ hy₂⟩
  have : L = F.cut (σ b) (i - 1) b := by simp only [L, h, ↓reduceIte]
  rw [← this]; exact hy₁

variable {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {F' : MeshFamily σ'}

/-- A map of 1-mesh families is **regular** if it sends regular strata to regular strata. -/
def Hom.IsRegular {f : StratMap σ σ'} (c : Hom F F' f) : Prop :=
  ∀ z : F.total, ¬ F.IsSing (F.tot z) → ¬ F'.IsSing (F'.tot (c.toFun z))

/-- A map of families carries the closure of a sheet into the closure of the sheet of the image,
so heights of images are related as in the source. -/
lemma Hom.fibRel_of_mem_closure {g : StratMap σ σ'} (d : Hom F F' g) {w z : F.total}
    (hw : w.1.1 = z.1.1) (hz : z ∈ closure (F.tot ⁻¹' {F.tot w})) :
    FibRel (F'.tot (d.toFun w)).2 (F'.tot (d.toFun z)).2 := by
  have hmap : MapsTo d.toFun (F.tot ⁻¹' {F.tot w}) (F'.tot ⁻¹' {F'.tot (d.toFun w)}) := by
    intro x hx
    have hx : F.tot x = F.tot w := hx
    change F'.tot (d.toFun x) = _
    rw [d.comm, d.comm, hx]
  have hcl := map_mem_closure d.continuous hz hmap
  have hs : σ' (d.toFun z).1.1 = (F'.tot (d.toFun w)).1 := by
    change _ = σ' (d.toFun w).1.1
    rw [d.fst, d.fst, hw]
  have e : F'.tot (d.toFun w) = ((F'.tot (d.toFun w)).1, (F'.tot (d.toFun w)).2) := rfl
  rw [e] at hcl
  exact height_of_mem_closure_sheet hcl hs

/-- **Strata of images near a regular map out of an open family** (DD Prop 4.81, open case, the
local step). Near a regular map `c` out of a family with open fibres, in the compact-open topology,
every map over a base map that keeps the stratum of the base point of `z` sends `z` to the stratum
of `c z`. -/
theorem Hom.eventually_tot_eq_open (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b))
    {f : StratMap σ σ'} (c : Hom F F' f) (hc : c.IsRegular) (z : F.total) :
    ∀ᶠ e in 𝓝 c.cmap, ∀ (g : StratMap σ σ') (d : Hom F F' g), d.cmap = e →
      σ' (g.toFun z.1.1) = σ' (f.toFun z.1.1) → F'.tot (d.toFun z) = F'.tot (c.toFun z) := by
  -- evaluation at a point is continuous
  have ev : ∀ w : F.total, ∀ᶠ e in 𝓝 c.cmap, σ' (e w).1.1 = σ' (c.toFun w).1.1 →
      (F'.IsSing (F'.tot (e w)) ∨ ¬ F'.IsSing (F'.tot (c.toFun w))) →
        F'.tot (e w) = F'.tot (c.toFun w) := fun w ↦
    ((continuous_eval_const w).tendsto c.cmap).eventually
      (MeshFamily.eventually_tot_eq (c.toFun w))
  have hbase : ∀ (g : StratMap σ σ') (d : Hom F F' g) (w : F.total), w.1.1 = z.1.1 →
      σ' (g.toFun z.1.1) = σ' (f.toFun z.1.1) → σ' (d.toFun w).1.1 = σ' (c.toFun w).1.1 := by
    intro g d w hw hg
    rw [d.fst, c.fst, hw, hg]
  by_cases hq : F'.IsSing (F'.tot (c.toFun z))
  swap
  · filter_upwards [ev z] with e he g d hde hg
    subst hde
    exact he (hbase g d z rfl hg) (Or.inr hq)
  -- `z` is a cut, going to a cut; bracket it by regular points on both sides
  have hz : F.IsSing (F.tot z) := by
    by_contra h
    exact hc z h hq
  set b := z.1.1
  obtain ⟨i, hi, hiz⟩ := hz
  have hzc : z.1.2 = F.cut (σ b) i b := (F.height_eq_odd_iff.1 hiz).2
  have hup := exists_upper_of_cut (hF b).2 hi
  have hlo := exists_lower_of_cut (hF b).1 hi
  obtain ⟨zu, hzu, hzue⟩ := hup (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨zl, hzl, hzle⟩ := hlo (1 / 2) ⟨by norm_num, by norm_num⟩
  have hzub : zu.1.1 = b := by rw [hzue]
  have hzlb : zl.1.1 = b := by rw [hzle]
  have hclu : z ∈ closure (F.tot ⁻¹' {F.tot zu}) := by
    rw [hzu]; exact mem_closure_of_segment hup z (Prod.ext rfl hzc)
  have hcll : z ∈ closure (F.tot ⁻¹' {F.tot zl}) := by
    rw [hzl]; exact mem_closure_of_segment hlo z (Prod.ext rfl hzc)
  have hleu : z.1.2 ≤ zu.1.2 := by
    have := (F.height_eq_odd_iff.1 hiz).2
    have h₂ : F.height zu.1.1 zu.1.2 = 2 * (i + 1) := congrArg Prod.snd hzu
    rw [hzub] at h₂
    have := (F.cut_le_iff_height (b := b) (y := zu.1.2) hi).2 (by omega)
    linarith
  have hlel : zl.1.2 ≤ z.1.2 := by
    have h₂ : F.height zl.1.1 zl.1.2 = 2 * i := congrArg Prod.snd hzl
    rw [hzlb] at h₂
    have := (F.le_cut_iff_height (b := b) (y := zl.1.2) hi).2 (by omega)
    linarith
  have hregu : ¬ F.IsSing (F.tot zu) := by
    rw [isSing_tot_iff_odd, hzu]; omega
  have hregl : ¬ F.IsSing (F.tot zl) := by
    rw [isSing_tot_iff_odd, hzl]; omega
  -- the heights of the images under `c`
  obtain ⟨k, hk, hkq⟩ := hq
  have hck : (F'.tot (c.toFun z)).2 = 2 * k + 1 := hkq
  have hmu : (F'.tot (c.toFun z)).2 ≤ (F'.tot (c.toFun zu)).2 := by
    have hb : (c.toFun zu).1.1 = (c.toFun z).1.1 := by rw [c.fst, c.fst, hzub]
    change F'.height _ _ ≤ F'.height _ _
    rw [hb]
    exact height_mono (c.mono z zu hzub.symm hleu)
  have hml : (F'.tot (c.toFun zl)).2 ≤ (F'.tot (c.toFun z)).2 := by
    have hb : (c.toFun zl).1.1 = (c.toFun z).1.1 := by rw [c.fst, c.fst, hzlb]
    change F'.height _ _ ≤ F'.height _ _
    rw [hb]
    exact height_mono (c.mono zl z hzlb hlel)
  have hru := (isSing_tot_iff_odd _).not.1 (hc zu hregu)
  have hrl := (isSing_tot_iff_odd _).not.1 (hc zl hregl)
  have hcu : (F'.tot (c.toFun zu)).2 = 2 * k + 2 := by
    have := c.fibRel_of_mem_closure hzub hclu
    unfold FibRel at this; omega
  have hcl' : (F'.tot (c.toFun zl)).2 = 2 * k := by
    have := c.fibRel_of_mem_closure hzlb hcll
    unfold FibRel at this; omega
  -- nearby maps send the bracketing points to the same sheets, so the cut to the same cut
  filter_upwards [ev zu, ev zl] with e heu hel g d hde hg
  subst hde
  have hdu : F'.tot (d.toFun zu) = F'.tot (c.toFun zu) :=
    heu (hbase g d zu hzub hg) (Or.inr (hc zu hregu))
  have hdl : F'.tot (d.toFun zl) = F'.tot (c.toFun zl) :=
    hel (hbase g d zl hzlb hg) (Or.inr (hc zl hregl))
  have ru := d.fibRel_of_mem_closure hzub hclu
  have rl := d.fibRel_of_mem_closure hzlb hcll
  rw [hdu, hcu] at ru
  rw [hdl, hcl'] at rl
  unfold FibRel at ru rl
  refine Prod.ext (hbase g d z rfl hg) ?_
  rw [hck]
  omega

/-- **The strata of all images near a regular map out of an open family.** Over a base with
finitely many strata, near a regular map `c` out of a family with open fibres, every map over a
base map that keeps all base strata sends every point to the stratum of its image under `c`. -/
theorem Hom.eventually_forall_tot_eq_open [Finite (FPos σ)]
    (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) {f : StratMap σ σ'} (c : Hom F F' f)
    (hc : c.IsRegular) :
    ∀ᶠ e in 𝓝 c.cmap, ∀ (g : StratMap σ σ') (d : Hom F F' g), d.cmap = e →
      (∀ b, σ' (g.toFun b) = σ' (f.toFun b)) → ∀ z, F'.tot (c.toFun z) = F'.tot (d.toFun z) := by
  have hall := eventually_all.2 fun t : FPos F.tot ↦ c.eventually_tot_eq_open hF hc t.2.some
  filter_upwards [hall] with e he g d hde hg z
  set t : FPos F.tot := ⟨F.tot z, z, rfl⟩
  have hw : F.tot t.2.some = F.tot z := t.2.some_mem
  have := he t g d hde (hg _)
  rw [c.comm, ← hw, ← c.comm, ← this, d.comm, hw, ← d.comm]

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {f : StratMap σ σ'}

/-- **A map of families is regular exactly when its entrance path truss map is.** -/
theorem Hom.isRegular_entrMap_iff (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle) :
    (c.entrMap hF hF').IsRegular ↔ c.IsRegular := by
  have key : ∀ m k : ℕ, ((if m % 2 = 0 then (1 : Fin 2) else 0) ≤ if k % 2 = 0 then 1 else 0) ↔
      (m % 2 = 0 → k % 2 = 0) := by
    intro m k
    by_cases hm : m % 2 = 0 <;> by_cases hk : k % 2 = 0 <;> simp [hm, hk]
  constructor
  · intro h z hz
    have := h ⟨F.tot z, z, rfl⟩
    rw [isSing_tot_iff_odd] at hz ⊢
    change (if (F.tot z).2 % 2 = 0 then (1 : Fin 2) else 0) ≤
      if (c.lab (F.tot z)).2 % 2 = 0 then 1 else 0 at this
    rw [← c.comm, key] at this
    omega
  · intro h e
    obtain ⟨z, hz⟩ := e.2
    have hz : F.tot z = e.1 := hz
    change (if e.1.2 % 2 = 0 then (1 : Fin 2) else 0) ≤
      if (c.lab e.1).2 % 2 = 0 then 1 else 0
    rw [key]
    intro he
    have hr : ¬ F.IsSing (F.tot z) := by
      rw [isSing_tot_iff_odd, hz]; omega
    have := (isSing_tot_iff_odd _).not.1 (h z hr)
    rw [c.comm, hz] at this
    omega

end MeshFamily

namespace MeshTower

/-- A map of mesh towers is **regular** if each of its stages is. -/
def Hom.IsRegular : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ => c.IsRegular ∧ Hom.IsRegular h

/-- **A map of mesh towers is regular exactly when its entrance path truss map is.** -/
theorem isRegular_map_iff : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) →
    {f : StratMap σ σ'} → (h : T.Hom T' f) → ((ETrsGen.map hT hT' h).IsRegular ↔ h.IsRegular)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩ =>
    and_congr (c.isRegular_entrMap_iff hF hF') (isRegular_map_iff hT hT' h)

/-- **The strata of images are locally constant on regular maps out of open towers** (DD Prop
4.81, open case). Near any regular map `h` out of an open mesh tower, over a base with finitely
many strata, every map over a base map that keeps the base strata sends every point of every stage
to the stratum of its image under `h`. -/
theorem Hom.eventually_labEq_open : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Finite (FPos σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    T.IsOpenTower → {f : StratMap σ σ'} → (h : T.Hom T' f) → h.IsRegular →
    ∀ᶠ e in 𝓝 h.data, ∀ (g : StratMap σ σ') (k : T.Hom T' g), k.data = e →
      (∀ b, σ' (g.toFun b) = σ' (f.toFun b)) → h.LabEq k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Eventually.of_forall fun _ _ _ _ _ ↦
    trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, ⟨hF, hT⟩, _, ⟨c, h⟩, ⟨hc, hh⟩ => by
    have E₁ := MeshFamily.Hom.eventually_forall_tot_eq_open hF.2 c hc
    have E₂ := Hom.eventually_labEq_open hT h hh
    have E := E₁.prod_mk E₂
    rw [← nhds_prod_eq] at E
    refine E.mono ?_
    rintro ⟨e₁, e₂⟩ ⟨H₁, H₂⟩ g ⟨d, k⟩ hdk hb
    have L := H₁ g d (congrArg Prod.fst hdk) hb
    exact ⟨L, H₂ d.toStratMap k (congrArg Prod.snd hdk) fun z ↦ (L z).symm⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- The **space of regular maps** of two mesh towers over a base map. -/
def RegHomSp (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') :
    Set (MapData T T') :=
  {e | ∃ h : T.Hom T' f, h.IsRegular ∧ h.data = e}

lemma regHomSp_subset (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') :
    RegHomSp T T' f ⊆ HomSp T T' f := fun _ ⟨h, _, he⟩ ↦ ⟨h, he⟩

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- The entrance path truss functor on regular maps. -/
def etrsReg (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : RegHomSp T T' f) :
    (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos :=
  etrsSp hT hT' ⟨e.1, regHomSp_subset T T' f e.2⟩

theorem etrsReg_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : RegHomSp T T' f) (h : T.Hom T' f)
    (he : h.data = e.1) : etrsReg hT hT' e = ETrsGen.map hT hT' h :=
  etrsSp_eq hT hT' _ h he

/-- The **fibre** of the entrance path truss functor on regular maps over a truss map. -/
def RegFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) :
    Set (RegHomSp T T' f) :=
  etrsReg hT hT' ⁻¹' {c}

/-- The entrance path truss map of a regular map is regular. -/
theorem isRegular_etrsReg (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : RegHomSp T T' f) :
    (etrsReg hT hT' e).IsRegular := by
  obtain ⟨h, hs, he⟩ := e.2
  rw [etrsReg_eq hT hT' e h he]
  exact (isRegular_map_iff hT hT' h).2 hs

/-- **Continuity of the entrance path truss functor on regular maps out of open towers** (DD Prop
4.81, open case): over a base with finitely many strata, the entrance path truss map is locally
constant on the space of regular maps out of an open mesh tower. -/
theorem isLocallyConstant_etrsReg [Finite (FPos σ)] (hT : T.IsOpenTower) (hTf : T.HasEntrBundles)
    (hT'f : T'.HasEntrBundles) : IsLocallyConstant (etrsReg hTf hT'f (f := f)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨h, hh, hx⟩ := x.2
  have E := Hom.eventually_labEq_open hT h hh
  rw [hx] at E
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually E] with y hy
  obtain ⟨k, -, hky⟩ := y.2
  rw [etrsReg_eq _ _ y k hky, etrsReg_eq _ _ x h hx]
  exact (Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ (hy f k hky fun _ ↦ rfl))).symm

/-- **The entrance path truss functor is continuous on regular maps out of open towers**, into
the discrete set of truss maps (DD Prop 4.81, open case). -/
theorem continuous_etrsReg [Finite (FPos σ)] (hT : T.IsOpenTower) (hTf : T.HasEntrBundles)
    (hT'f : T'.HasEntrBundles) : @Continuous _ _ _ ⊥ (etrsReg hTf hT'f (f := f)) :=
  @IsLocallyConstant.continuous _ _ _ ⊥ _ (isLocallyConstant_etrsReg hT hTf hT'f)

end MeshTower

/-- **Every regular map of entrance path trusses of open `n`-meshes with singular limits lies in
the image of the regular hom space**: the fibres of `etrsReg` over regular truss maps are nonempty
(the nonemptiness half of DD Prop 4.99, open case), via fullness (`etrsFullOpen`). -/
theorem exists_etrsReg_eq {n : ℕ} (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower)
    (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id) (hc : c.IsRegular) :
    ∃ e : MeshTower.RegHomSp M M' (StratMap.id pointStrat),
      MeshTower.etrsReg _ _ e = c := by
  obtain ⟨h, rfl⟩ := etrsFullOpen n M M' hM hM' hL hL' c hc
  exact ⟨⟨h.data, h, (MeshTower.isRegular_map_iff _ _ h).1 hc, rfl⟩,
    MeshTower.etrsReg_eq _ _ _ h rfl⟩

end FCT.Mesh
