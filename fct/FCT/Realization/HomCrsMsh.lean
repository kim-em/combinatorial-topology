module

public import FCT.Realization.HomCrsDeg
public import FCT.Realization.EtrsCoarsening
public import FCT.Realization.MeshCells
public import FCT.Realization.HomWeakEquiv

/-!
# Mesh coarsenings and mesh degeneracies, and their hom spaces

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Term 4.17, Term 4.59 and
Prop 4.82: the entrance path truss functor carries mesh coarsenings to endpoint-preserving truss
coarsenings and mesh degeneracies to truss degeneracies (Term 2.214, Term 2.217), and is locally
constant on the spaces of mesh coarsenings and of mesh degeneracies.

* `MeshFamily.Hom.SameEnds` (the fibres over
  `b` and over its image have the same endpoint type), and **`MeshFamily.Hom.IsDegeneracy`**: a
  singular map of 1-mesh families that is fibrewise surjective between fibres of the same endpoint
  type (with `MeshFamily.Hom.FibSurj` of HomFibre). **`MeshTower.Hom.IsDegeneracy`**: every
  level is one.
* **`MeshFamily.Hom.entrMap_fib_isDegeneracy`**, **`MeshTower.isDegeneracy_etrsGenMap`**: the
  entrance path truss map of a mesh degeneracy is a truss degeneracy (`Tower.Hom.IsDegeneracy`,
  with the same endpoint types).
* **`MeshTower.mem_crsHomSp`**, **`MeshTower.mem_degHomSp`**: mesh coarsenings over an injective
  base map, and mesh degeneracies, lie in the spaces `CrsHomSp`, `DegHomSp` of Prop 4.82
  (HomCrsDeg).
* **`MeshTower.CrsMshHomSp`**, **`MeshTower.DegMshHomSp`**: the spaces of mesh coarsenings and of
  mesh degeneracies (DD Notn 4.62), with `etrsCrsMsh`, `etrsDegMsh` and
  **`isLocallyConstant_etrsCrsMsh`**, **`isLocallyConstant_etrsDegMsh`** (DD Prop 4.82 on these
  spaces).

**Degeneracies.** DD's 1-mesh degeneracies (Term 4.17) are singular surjections that map every
interval stratum homeomorphically onto its image stratum or onto a point. The second condition is
not imposed here, so `MeshFamily.Hom.IsDegeneracy` is weaker in that respect; the full notion is
`MeshFamily.Hom.IsStrictDegeneracy` (FCT/Realization/HomDegStrict.lean).
The endpoint condition `SameEnds` is imposed: a truss degeneracy is between 1-trusses of the same
endpoint type (DD Term 2.214), and without it the collapse of an open interval onto a point is a
singular surjection whose entrance path truss map is not a truss degeneracy.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Mesh degeneracies of 1-mesh families -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}

/-- A map of 1-mesh families keeps **endpoint types**: the fibre over `b` and the fibre over its
image have closed lower ends together, and closed upper ends together. -/
def Hom.SameEnds (_ : Hom F F' f) : Prop :=
  ∀ b, (F.loClosed (σ b) ↔ F'.loClosed (σ' (f.toFun b))) ∧
    (F.hiClosed (σ b) ↔ F'.hiClosed (σ' (f.toFun b)))

/-- A **mesh degeneracy** of 1-mesh families (DD Term 4.17, with the endpoint condition of
DD Term 2.214): singular, surjective on fibres, and keeping endpoint types. -/
def Hom.IsDegeneracy (c : Hom F F' f) : Prop := c.IsSingular ∧ c.FibSurj ∧ c.SameEnds

/-- Over closed families, endpoint types are always kept. -/
lemma Hom.sameEnds_of_closed (c : Hom F F' f) (hF : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
    (hF' : ∀ b, F'.loClosed (σ' b) ∧ F'.hiClosed (σ' b)) : c.SameEnds := fun b ↦
  ⟨iff_of_true (hF b).1 (hF' _).1, iff_of_true (hF b).2 (hF' _).2⟩

/-- Over open families, endpoint types are always kept. -/
lemma Hom.sameEnds_of_open (c : Hom F F' f) (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b))
    (hF' : ∀ b, ¬ F'.loClosed (σ' b) ∧ ¬ F'.hiClosed (σ' b)) : c.SameEnds := fun b ↦
  ⟨iff_of_false (hF b).1 (hF' _).1, iff_of_false (hF b).2 (hF' _).2⟩

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')]
  (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle)

omit [Fact (IsEntrAntisymm σ')] in
/-- The sheet of a point over a point of a base stratum, as an element of the fibre. -/
lemma exists_fib_of_fst (x : FPos σ) (p : F.total) (hp : σ p.1.1 = x.1) :
    ∃ e : F.Fib x, ht e = F.height p.1.1 p.1.2 :=
  ⟨⟨⟨F.tot p, ⟨p, rfl⟩⟩, Subtype.ext hp⟩, rfl⟩

omit [Fact (IsEntrAntisymm σ')] in
/-- A point of the bottom sheet of a fibre whose height is even lies over a stratum with open lower
ends. -/
lemma not_loClosed_of_bottom (x : FPos σ) (s : F.Fib x) (hmin : ∀ e : F.Fib x, ht s ≤ ht e)
    (hev : ht s % 2 = 0) (p : F.total) (hp : F.tot p = s.1.1) : ¬ F.loClosed (σ p.1.1) := by
  intro hcl
  have hpx : σ p.1.1 = x.1 := (congrArg Prod.fst hp).trans (Fib.fst s)
  obtain ⟨hpos, hcut⟩ := F.lo_cut p.1.1 hcl
  have hlo : F.lo p.1.1 ∈ F.supp p.1.1 :=
    ⟨Or.inr ⟨hcl, rfl⟩, by
      rcases eq_or_lt_of_le (F.lo_le_hi p.1.1) with h | h
      · exact Or.inr ⟨(F.closed_of_eq _ h).2, h⟩
      · exact Or.inl h⟩
  have h1 : F.height p.1.1 (F.lo p.1.1) = 2 * 0 + 1 :=
    (F.height_eq_odd_iff (i := 0)).2 ⟨hpos, hcut.symm⟩
  obtain ⟨e, he⟩ := exists_fib_of_fst x ⟨(p.1.1, F.lo p.1.1), hlo⟩ hpx
  have hle := hmin e
  have hpe : F.height p.1.1 p.1.2 = ht s := congrArg Prod.snd hp
  have hm := F.height_mono (b := p.1.1) (F.lo_le_of_mem p.2)
  change ht e = F.height p.1.1 (F.lo p.1.1) at he
  omega

omit [Fact (IsEntrAntisymm σ')] in
/-- A point of the top sheet of a fibre whose height is even lies over a stratum with open upper
ends. -/
lemma not_hiClosed_of_top (x : FPos σ) (s : F.Fib x) (hmax : ∀ e : F.Fib x, ht e ≤ ht s)
    (hev : ht s % 2 = 0) (p : F.total) (hp : F.tot p = s.1.1) : ¬ F.hiClosed (σ p.1.1) := by
  intro hcl
  have hpx : σ p.1.1 = x.1 := (congrArg Prod.fst hp).trans (Fib.fst s)
  obtain ⟨hpos, hcut⟩ := F.hi_cut p.1.1 hcl
  have hhi : F.hi p.1.1 ∈ F.supp p.1.1 :=
    ⟨by
      rcases eq_or_lt_of_le (F.lo_le_hi p.1.1) with h | h
      · exact Or.inr ⟨(F.closed_of_eq _ h).1, h.symm⟩
      · exact Or.inl h, Or.inr ⟨hcl, rfl⟩⟩
  have h1 : F.height p.1.1 (F.hi p.1.1) = 2 * (F.ncut (σ p.1.1) - 1) + 1 :=
    (F.height_eq_odd_iff (i := F.ncut (σ p.1.1) - 1)).2 ⟨by omega, hcut.symm⟩
  obtain ⟨e, he⟩ := exists_fib_of_fst x ⟨(p.1.1, F.hi p.1.1), hhi⟩ hpx
  have hle := hmax e
  have hpe : F.height p.1.1 p.1.2 = ht s := congrArg Prod.snd hp
  have hm := F.height_mono (b := p.1.1) (F.le_hi_of_mem p.2)
  change ht e = F.height p.1.1 (F.hi p.1.1) at he
  omega

include hF hF' in
/-- **The fibre maps of the entrance path truss map of a mesh degeneracy are truss degeneracies**:
singular surjections between 1-trusses of the same endpoint type. -/
theorem Hom.entrMap_fib_isDegeneracy (hd : c.IsDegeneracy) (x : FPos σ) :
    ((c.entrMap hF hF').fib x).IsSingular ∧ Function.Surjective ((c.entrMap hF hF').fib x).toFun ∧
      ((c.entrMap hF hF').fib x).SameEnds := by
  obtain ⟨hsing, hsurj, hends⟩ := hd
  have hs : ((c.entrMap hF hF').fib x).IsSingular :=
    (Bundle.HomOver.isSingular_iff_fib _).1 ((c.isSingular_entrMap_iff hF hF').2 hsing) x
  have hsu : Function.Surjective ((c.entrMap hF hF').fib x).toFun := fun t ↦ by
    obtain ⟨b, hb⟩ := x.2
    have hb : σ b = x.1 := hb
    have hfb : σ' (f.toFun b) = (f.fpos x).1 := by rw [f.comm, hb]; rfl
    obtain ⟨y, hy, he⟩ := exists_height (F := F') (f.toFun b) (k := ht t)
      (by rw [hfb]; exact (ht_mem t).1) (by rw [hfb]; exact (ht_mem t).2)
    obtain ⟨p, hpb, hpq⟩ := hsurj b ⟨(f.toFun b, y), hy⟩ rfl
    refine ⟨⟨⟨F.tot p, ⟨p, rfl⟩⟩, Subtype.ext ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · change σ p.1.1 = x.1; rw [hpb, hb]
    · change c.lab (F.tot p) = t.1.1
      rw [← c.comm, hpq, Fib.eq t]
      exact Prod.ext hfb he
  refine ⟨hs, hsu, (OneTrussStr.Hom.sameEnds_iff _ hsu).2 fun s hend ↦ ?_⟩
  change (if (c.lab s.1.1).2 % 2 = 0 then 1 else 0 : Fin 2) = if ht s % 2 = 0 then 1 else 0
  rcases Nat.mod_two_eq_zero_or_one (ht s) with hev | hodd
  swap
  · -- singular sheets go to singular sheets
    have h0 : (if ht s % 2 = 0 then 1 else 0 : Fin 2) = 0 := by simp [hodd]
    have := hs s h0
    change (if (c.lab s.1.1).2 % 2 = 0 then 1 else 0 : Fin 2) = 0 at this
    rw [this, h0]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hev)]
  by_contra hne
  have hodd' : (c.lab s.1.1).2 % 2 = 1 := by
    by_contra h
    exact hne (by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))])
  obtain ⟨p, hp, hpx⟩ := exists_pt x s
  have hpe : F.height p.1.1 p.1.2 = ht s := congrArg Prod.snd hp
  set q := c.toFun p with hq
  have hqb : q.1.1 = f.toFun p.1.1 := c.fst p
  have hqh : F'.height q.1.1 q.1.2 = (c.lab s.1.1).2 := by
    rw [height_toFun c p, hp]
  -- a point of the bottom (top) sheet with the same image sheet, strictly below (above) `p`
  have key : ∀ p'' : F.total, p''.1.1 = p.1.1 → F.height p.1.1 p''.1.2 = ht s →
      F'.height q.1.1 (c.toFun p'').1.2 = (c.lab s.1.1).2 := fun p'' hb hh ↦ by
    have ht' : F.tot p'' = F.tot p := Prod.ext (by change σ _ = σ _; rw [hb])
      (by change F.height _ _ = F.height _ _; rw [hb, hh, hpe])
    have hb' : (c.toFun p'').1.1 = q.1.1 := by rw [c.fst, hb, hqb]
    rw [← hb', height_toFun c p'', ht', hp]
  rcases hend with hmin | hmax
  · have hlo : ¬ F'.loClosed (σ' q.1.1) := by
      rw [hqb, ← (hends p.1.1).1]
      exact not_loClosed_of_bottom x s hmin hev p hp
    have hl : F'.lo q.1.1 < q.1.2 := by
      rcases q.2.1 with h | ⟨h, -⟩
      exacts [h, absurd h hlo]
    set y'' := (F'.lo q.1.1 + q.1.2) / 2
    have hy'' : y'' ∈ F'.supp q.1.1 :=
      ⟨Or.inl (by simp only [y'']; linarith), Or.inl (by
        simp only [y'']; linarith [F'.le_hi_of_mem q.2])⟩
    obtain ⟨p'', hb'', hpq⟩ := hsurj p.1.1 ⟨(q.1.1, y''), hy''⟩ hqb
    have hlt : p''.1.2 < p.1.2 := by
      by_contra hge
      have := c.mono p p'' hb''.symm (not_lt.1 hge)
      rw [hpq] at this
      change q.1.2 ≤ y'' at this
      simp only [y''] at this
      linarith
    obtain ⟨e, he⟩ := exists_fib_of_fst x p'' (by rw [hb'']; exact hpx)
    have h1 := hmin e
    change ht s ≤ ht e at h1
    have h2 := F.height_mono (b := p.1.1) hlt.le
    rw [he, hb''] at h1
    have hh := key p'' hb'' (by omega)
    rw [hpq] at hh
    have := F'.eq_of_height_eq_odd (hh.trans hqh.symm) (by rw [hh]; exact hodd')
    change y'' = q.1.2 at this
    simp only [y''] at this
    linarith
  · have hhi : ¬ F'.hiClosed (σ' q.1.1) := by
      rw [hqb, ← (hends p.1.1).2]
      exact not_hiClosed_of_top x s hmax hev p hp
    have hl : q.1.2 < F'.hi q.1.1 := by
      rcases q.2.2 with h | ⟨h, -⟩
      exacts [h, absurd h hhi]
    set y'' := (q.1.2 + F'.hi q.1.1) / 2
    have hy'' : y'' ∈ F'.supp q.1.1 :=
      ⟨Or.inl (by simp only [y'']; linarith [F'.lo_le_of_mem q.2]),
        Or.inl (by simp only [y'']; linarith)⟩
    obtain ⟨p'', hb'', hpq⟩ := hsurj p.1.1 ⟨(q.1.1, y''), hy''⟩ hqb
    have hlt : p.1.2 < p''.1.2 := by
      by_contra hge
      have := c.mono p'' p hb'' (not_lt.1 hge)
      rw [hpq] at this
      change y'' ≤ q.1.2 at this
      simp only [y''] at this
      linarith
    obtain ⟨e, he⟩ := exists_fib_of_fst x p'' (by rw [hb'']; exact hpx)
    have h1 := hmax e
    change ht e ≤ ht s at h1
    have h2 := F.height_mono (b := p.1.1) hlt.le
    rw [he, hb''] at h1
    have hh := key p'' hb'' (by omega)
    rw [hpq] at hh
    have := F'.eq_of_height_eq_odd (hh.trans hqh.symm) (by rw [hh]; exact hodd')
    change y'' = q.1.2 at this
    simp only [y''] at this
    linarith

end MeshFamily

/-! ### Mesh degeneracies of mesh towers -/

namespace MeshTower

/-- A map of mesh towers is a **mesh degeneracy** if every level is (DD Term 4.59). -/
def Hom.IsDegeneracy : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ => c.IsDegeneracy ∧ Hom.IsDegeneracy h

/-- **The entrance path truss map of a mesh degeneracy is a truss degeneracy** (DD
`ETrs : degmesh n → degtruss n`, with Term 4.59, Term 2.214 and Term 2.217). -/
theorem isDegeneracy_etrsGenMap : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) →
    {f : StratMap σ σ'} → (c : T.Hom T' f) → c.IsDegeneracy →
    (ETrsGen.map hT hT' c).IsDegeneracy
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩,
    ⟨hc, hh⟩ =>
    ⟨fun x ↦ c.entrMap_fib_isDegeneracy hF hF' hc x, isDegeneracy_etrsGenMap hT hT' h hh⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **Mesh coarsenings lie in the space of Prop 4.82**: over an injective base map, a mesh
coarsening has an endpoint-preserving truss coarsening as entrance path truss map. -/
theorem mem_crsHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (h : T.Hom T' f)
    (hc : h.IsCoarsening) (hf : Function.Injective f.toFun) :
    (⟨h.data, h, rfl⟩ : HomSp T T' f) ∈ CrsHomSp hT hT' := by
  simp only [CrsHomSp, mem_preimage, mem_ofPred_eq]
  rw [etrsSp_data]
  exact isEPC_etrsGenMap hT hT' h hc hf

/-- **Mesh degeneracies lie in the space of Prop 4.82.** -/
theorem mem_degHomSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (h : T.Hom T' f)
    (hd : h.IsDegeneracy) : (⟨h.data, h, rfl⟩ : HomSp T T' f) ∈ DegHomSp hT hT' := by
  simp only [DegHomSp, mem_preimage, mem_ofPred_eq]
  rw [etrsSp_data]
  exact isDegeneracy_etrsGenMap hT hT' h hd

variable (T T' f) in
/-- The **space of mesh coarsenings** (DD Notn 4.62), as a subspace of `MapData`. -/
def CrsMshHomSp : Set (MapData T T') := {e | ∃ h : T.Hom T' f, h.IsCoarsening ∧ h.data = e}

variable (T T' f) in
/-- The **space of mesh degeneracies** (DD Notn 4.62), as a subspace of `MapData`. -/
def DegMshHomSp : Set (MapData T T') := {e | ∃ h : T.Hom T' f, h.IsDegeneracy ∧ h.data = e}

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
variable (T T' f) in
lemma crsMshHomSp_subset : CrsMshHomSp T T' f ⊆ HomSp T T' f := fun _ ⟨h, _, he⟩ ↦ ⟨h, he⟩

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
variable (T T' f) in
lemma degMshHomSp_subset : DegMshHomSp T T' f ⊆ HomSp T T' f := fun _ ⟨h, _, he⟩ ↦ ⟨h, he⟩

/-- The entrance path truss functor on mesh coarsenings. -/
def etrsCrsMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : CrsMshHomSp T T' f) :
    (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos :=
  etrsSp hT hT' ⟨e.1, crsMshHomSp_subset T T' f e.2⟩

/-- The entrance path truss functor on mesh degeneracies. -/
def etrsDegMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : DegMshHomSp T T' f) :
    (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos :=
  etrsSp hT hT' ⟨e.1, degMshHomSp_subset T T' f e.2⟩

lemma etrsCrsMsh_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : CrsMshHomSp T T' f)
    (h : T.Hom T' f) (he : h.data = e.1) : etrsCrsMsh hT hT' e = ETrsGen.map hT hT' h :=
  etrsSp_eq hT hT' _ h he

lemma etrsDegMsh_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : DegMshHomSp T T' f)
    (h : T.Hom T' f) (he : h.data = e.1) : etrsDegMsh hT hT' e = ETrsGen.map hT hT' h :=
  etrsSp_eq hT hT' _ h he

/-- The space of mesh coarsenings lies in the space of maps whose entrance path truss map is an
endpoint-preserving coarsening, over an injective base map. -/
lemma mem_crsHomSp_of_crsMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (hf : Function.Injective f.toFun) (e : CrsMshHomSp T T' f) :
    (⟨e.1, crsMshHomSp_subset T T' f e.2⟩ : HomSp T T' f) ∈ CrsHomSp hT hT' := by
  obtain ⟨h, hc, he⟩ := e.2
  have := mem_crsHomSp hT hT' h hc hf
  simp only [he] at this
  exact this

/-- The space of mesh degeneracies lies in the space of maps whose entrance path truss map is a
degeneracy. -/
lemma mem_degHomSp_of_degMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (e : DegMshHomSp T T' f) :
    (⟨e.1, degMshHomSp_subset T T' f e.2⟩ : HomSp T T' f) ∈ DegHomSp hT hT' := by
  obtain ⟨h, hd, he⟩ := e.2
  have := mem_degHomSp hT hT' h hd
  simp only [he] at this
  exact this

/-- **`ETrs` of a mesh coarsening is an endpoint-preserving truss coarsening.** -/
theorem etrsCrsMsh_isEPC (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (hf : Function.Injective f.toFun) (e : CrsMshHomSp T T' f) :
    (etrsCrsMsh hT hT' e).IsCoarsening ∧ (etrsCrsMsh hT hT' e).IsEndPres :=
  mem_crsHomSp_of_crsMsh hT hT' hf e

/-- **`ETrs` of a mesh degeneracy is a truss degeneracy.** -/
theorem etrsDegMsh_isDegeneracy (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (e : DegMshHomSp T T' f) : (etrsDegMsh hT hT' e).IsDegeneracy :=
  mem_degHomSp_of_degMsh hT hT' e

/-- **The entrance path truss functor is locally constant on mesh coarsenings** (DD Prop 4.82),
over an injective base map and bases with finitely many strata. -/
theorem isLocallyConstant_etrsCrsMsh [Finite (FPos σ)] [Finite (FPos σ')]
    (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (hf : Function.Injective f.toFun) :
    IsLocallyConstant (etrsCrsMsh (f := f) hT hT') :=
  (isLocallyConstant_etrsCrs hT hT').comp_continuous (f := fun e : CrsMshHomSp T T' f ↦
    (⟨⟨e.1, crsMshHomSp_subset T T' f e.2⟩, mem_crsHomSp_of_crsMsh hT hT' hf e⟩ :
      CrsHomSp (f := f) hT hT'))
    ((continuous_subtypeVal.subtype_mk _).subtype_mk _)

/-- **The entrance path truss functor is locally constant on mesh degeneracies** (DD
Prop 4.82), over bases with finitely many strata. -/
theorem isLocallyConstant_etrsDegMsh [Finite (FPos σ)] [Finite (FPos σ')]
    (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) :
    IsLocallyConstant (etrsDegMsh (f := f) hT hT') :=
  (isLocallyConstant_etrsDeg hT hT').comp_continuous (f := fun e : DegMshHomSp T T' f ↦
    (⟨⟨e.1, degMshHomSp_subset T T' f e.2⟩, mem_degHomSp_of_degMsh hT hT' e⟩ :
      DegHomSp (f := f) hT hT'))
    ((continuous_subtypeVal.subtype_mk _).subtype_mk _)


/-! ### Mesh coarsenings and bijectivity on fibres -/

/-- Maps agreeing with a mesh coarsening on every level are mesh coarsenings. -/
theorem Hom.IsCoarsening.of_eqv : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    {h : T.Hom T' f} → {k : T.Hom T' g} → h.IsCoarsening → h.Eqv k → k.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨⟨e, he⟩, hh⟩,
    ⟨hck, hhk⟩ => ⟨⟨e, fun z ↦ (he z).trans (hck z)⟩, Hom.IsCoarsening.of_eqv hh hhk⟩

/-- **A mesh coarsening over an injective base map is bijective on fibres.** -/
theorem Hom.IsCoarsening.isFibBij : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {h : T.Hom T' f} → h.IsCoarsening → Function.Injective f.toFun → h.IsFibBij
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, f, ⟨c, _⟩, ⟨⟨e, he⟩, hh⟩, hf => by
    have hinj : Function.Injective c.toFun := fun p q hpq ↦ e.injective (by rw [he, he, hpq])
    refine ⟨fun p q hpq hlt ↦ ?_, fun b q hq ↦ ?_, Hom.IsCoarsening.isFibBij hh hinj⟩
    · have hle := c.mono p q hpq hlt.le
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have : c.toFun p = c.toFun q := Subtype.ext (Prod.ext (by rw [c.fst, c.fst, hpq]) heq)
      exact absurd (congrArg (fun r ↦ r.1.2) (hinj this)) (ne_of_lt hlt)
    · obtain ⟨p, rfl⟩ : ∃ p, e p = q := e.surjective q
      refine ⟨p, hf ?_, (he p).symm⟩
      rw [← c.fst, ← he, hq]

/-- **Out of a closed tower over a compact base, a map bijective on fibres over a bijective base
map is a mesh coarsening**: its maps of total spaces are continuous bijections from compact spaces
to Hausdorff spaces. -/
theorem Hom.isCoarsening_of_isFibBij : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [CompactSpace B] → {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] →
    [T2Space B'] → {S' : Type v} → {σ' : B' → S'} → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → T.IsClosedTower → {f : StratMap σ σ'} → (h : T.Hom T' f) →
    Function.Bijective f.toFun → h.IsFibBij → h.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨F', _⟩, ⟨hF, hT⟩, f, ⟨c, h⟩, hf,
    ⟨hsm, hsu, hh⟩ => by
    have : CompactSpace F.total := isCompact_iff_compactSpace.1 hF.isClosedLim.isCompact_total
    have hbij : Function.Bijective c.toFun := by
      refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
      · have hb : p.1.1 = q.1.1 := hf.1 (by rw [← c.fst, ← c.fst, hpq])
        rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
        · exact absurd (congrArg (fun r ↦ r.1.2) hpq) (ne_of_lt (hsm p q hb hlt))
        · exact Subtype.ext (Prod.ext hb heq)
        · exact absurd (congrArg (fun r ↦ r.1.2) hpq) (ne_of_gt (hsm q p hb.symm hgt))
      · obtain ⟨b, hb⟩ := hf.2 q.1.1
        obtain ⟨p, -, hp⟩ := hsu b q hb.symm
        exact ⟨p, hp⟩
    refine ⟨⟨c.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), fun _ ↦ rfl⟩,
      Hom.isCoarsening_of_isFibBij hT h hbij hh⟩

/-! ### Weak faithfulness on mesh coarsenings -/

/-- The **fibre** of the entrance path truss functor on mesh coarsenings over a truss map. -/
def CrsMshFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) : Set (CrsMshHomSp T T' f) :=
  etrsCrsMsh hT hT' ⁻¹' {c}

/-- **The fibres of the entrance path truss functor on mesh coarsenings of closed mesh towers
contract onto each of their points, fixing that point** (DD Rmk 4.101, with Prop 4.99 and the based
form of Prop 4.102), over a compact locally compact base and a bijective base map into a Hausdorff
base, when the source has cellular models of its bases. The contraction of
`MeshTower.exists_lift_rel` stays among maps bijective on fibres, hence among mesh coarsenings. -/
theorem nonempty_homotopyRel_crsMshFib [LocallyCompactSpace B] [CompactSpace B] [T2Space B']
    (hT : T.IsClosedTower) (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (hf : Function.Bijective f.toFun)
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos) :
    ∀ x₀ : CrsMshFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := CrsMshFib (T.hasEntrBundles_of_isClosedTower hT)
    (T'.hasEntrBundles_of_isClosedTower hT') c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsCrsMsh_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous hT wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, hHB, -⟩ := exists_lift_rel hC hT' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hcr : ∀ p, (H p).IsCoarsening := fun p ↦
    Hom.isCoarsening_of_isFibBij hT (H p) hf
      (hHB (fun x ↦ (hwit x).1.isFibBij hf.1) p)
  have hmem : ∀ p, (H p).data ∈ CrsMshHomSp T T' f := fun p ↦ ⟨H p, hcr p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : CrsMshHomSp T T' f) ∈ X := fun p ↦
    (etrsCrsMsh_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : X × unitInterval → X := fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).2.trans (congrArg (fun y : X ↦ y.1.1) hx.symm))))

/-- **Weak faithfulness on mesh coarsenings** (DD Rmk 4.101, closed case): the nonempty fibres of
the entrance path truss functor on mesh coarsenings of closed mesh towers are contractible, over a
compact locally compact base and a bijective base map into a Hausdorff base, when the source has
cellular models of its bases. -/
theorem contractibleSpace_crsMshFib [LocallyCompactSpace B] [CompactSpace B] [T2Space B']
    (hT : T.IsClosedTower) (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (hf : Function.Bijective f.toFun)
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos)
    (hne : (CrsMshFib _ _ c).Nonempty) : ContractibleSpace (CrsMshFib _ _ c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_crsMshFib hT hT' hC hf c ⟨x₀, hx₀⟩
  have : Nonempty (CrsMshFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

end MeshTower

end FCT.Mesh
