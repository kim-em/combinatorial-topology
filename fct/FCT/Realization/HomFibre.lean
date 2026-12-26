module

public import FCT.Realization.HomSpace
public import FCT.Mesh.MixedCells
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractible fibres of the entrance path truss functor on maps of 1-meshes

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, §4.2 (Prop 4.99, Prop 4.102),
for towers of height one. The fibres of the entrance path truss functor on spaces of singular maps of
one-stage mesh towers over a fixed base map are convex: two maps with the same entrance path truss
map send each point into the same stratum, and each stratum of a fibre is a point or an interval.
So the straight-line homotopy contracts each nonempty fibre.

* **`FCT.Mesh.MeshFamily.Hom.mix`**: the fibrewise convex combination of two maps of 1-mesh families
  over the same base map that send every point into the same stratum.
* **`FCT.Mesh.MeshTower.contractibleSpace_singFib_one`**: if the total space of the source is
  locally compact, every nonempty fibre of `etrsSing` on one-stage towers is contractible.
* **`FCT.Mesh.MeshTower.contractibleSpace_singFib_closed`**: for closed 1-meshes, the fibre over
  every singular map of entrance path trusses is contractible, in particular weakly contractible
  (DD Prop 4.99 at `n = 1`).

The case `n ≥ 2` needs the lifting of homotopies through the higher stages, whose base maps move
along the homotopy (DD Prop 4.102, by the family version of the bundle isomorphism, DD Obs 4.97).
It is `MeshTower.exists_lift` (FCT/Realization/HomLift.lean), and the contractibility of all
fibres is `MeshTower.contractibleSpace_singFib` and `contractibleSpace_singFib_nmesh`
(FCT/Realization/HomContract.lean).
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

universe u v

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-- The support of a fibre is an interval. -/
lemma mem_supp_of_between {b : B} {y y' w : ℝ} (hy : y ∈ F.supp b) (hy' : y' ∈ F.supp b)
    (h₁ : y ≤ w) (h₂ : w ≤ y') : w ∈ F.supp b := by
  obtain ⟨hy₁, -⟩ := hy
  obtain ⟨-, hy₂⟩ := hy'
  refine ⟨?_, ?_⟩
  · rcases hy₁ with h | ⟨hc, rfl⟩
    · exact Or.inl (h.trans_le h₁)
    · rcases h₁.lt_or_eq with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨hc, rfl⟩
  · rcases hy₂ with h | ⟨hc, rfl⟩
    · exact Or.inl (h₂.trans_lt h)
    · rcases h₂.lt_or_eq with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨hc, rfl⟩

/-- **Strata of a fibre are convex**: a convex combination of two points of a fibre in the same
stratum lies in the fibre, in that stratum. -/
lemma mix_mem {q q' : F.total} (hb : q.1.1 = q'.1.1) (ht : F.tot q = F.tot q') (t : unitInterval) :
    (q.1.1, (1 - (t : ℝ)) * q.1.2 + t * q'.1.2) ∈ F.total ∧
      F.height q.1.1 ((1 - (t : ℝ)) * q.1.2 + t * q'.1.2) = F.height q.1.1 q.1.2 := by
  obtain ⟨t, ht₀, ht₁⟩ := t
  set b := q.1.1
  set y := q.1.2
  set y' := q'.1.2
  have hy : y ∈ F.supp b := q.2
  have hy' : y' ∈ F.supp b := by rw [show b = q'.1.1 from hb]; exact q'.2
  have hk : F.height b y' = F.height b y := by
    have := congrArg Prod.snd ht
    change F.height q.1.1 q.1.2 = F.height q'.1.1 q'.1.2 at this
    rw [← hb] at this
    exact this.symm
  change (b, (1 - t) * y + t * y') ∈ F.total ∧ F.height b ((1 - t) * y + t * y') = F.height b y
  rcases le_total y y' with h | h
  · have h₁ : y ≤ (1 - t) * y + t * y' := by nlinarith
    have h₂ : (1 - t) * y + t * y' ≤ y' := by nlinarith
    exact ⟨mem_supp_of_between hy hy' h₁ h₂,
      le_antisymm (hk ▸ height_mono h₂) (height_mono h₁)⟩
  · have h₁ : y' ≤ (1 - t) * y + t * y' := by nlinarith
    have h₂ : (1 - t) * y + t * y' ≤ y := by nlinarith
    exact ⟨mem_supp_of_between hy' hy h₁ h₂,
      le_antisymm (height_mono h₂) (hk ▸ height_mono h₁)⟩

variable {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {F' : MeshFamily σ'}
  {f : StratMap σ σ'}

lemma Hom.base_eq (d c : Hom F F' f) (z : F.total) : (d.toFun z).1.1 = (c.toFun z).1.1 := by
  rw [d.fst, c.fst]

/-- **The fibrewise convex combination** `(1 - t) d + t c` of two maps of 1-mesh families over the
same base map that send every point into the same stratum. -/
def Hom.mix (d c : Hom F F' f) (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (t : unitInterval) :
    Hom F F' f where
  toFun z := ⟨_, (mix_mem (d.base_eq c z) (hl z) t).1⟩
  continuous := by
    refine Continuous.subtype_mk ?_ _
    have hd : Continuous fun z ↦ (d.toFun z).1 := continuous_subtypeVal.comp d.continuous
    have hc : Continuous fun z ↦ (c.toFun z).1 := continuous_subtypeVal.comp c.continuous
    exact (continuous_fst.comp hd).prodMk ((continuous_const.mul (continuous_snd.comp hd)).add
      (continuous_const.mul (continuous_snd.comp hc)))
  lab := d.lab
  comm z := by
    rw [← d.comm]
    exact Prod.ext rfl (mix_mem (d.base_eq c z) (hl z) t).2
  fst z := d.fst z
  mono p q hpq h := by
    change (1 - (t : ℝ)) * (d.toFun p).1.2 + t * (c.toFun p).1.2 ≤
      (1 - (t : ℝ)) * (d.toFun q).1.2 + t * (c.toFun q).1.2
    have h₁ := d.mono p q hpq h
    have h₂ := c.mono p q hpq h
    have ht₀ : (0 : ℝ) ≤ t := t.2.1
    have ht₁ : (t : ℝ) ≤ 1 := t.2.2
    nlinarith

lemma Hom.mix_val (d c : Hom F F' f) (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (t : unitInterval)
    (z : F.total) :
    ((d.mix c hl t).toFun z).1 = ((d.toFun z).1.1, (1 - (t : ℝ)) * (d.toFun z).1.2 +
      t * (c.toFun z).1.2) := rfl

lemma Hom.tot_mix (d c : Hom F F' f) (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (t : unitInterval)
    (z : F.total) : F'.tot ((d.mix c hl t).toFun z) = F'.tot (d.toFun z) :=
  Prod.ext rfl (mix_mem (d.base_eq c z) (hl z) t).2

lemma Hom.mix_zero (d c : Hom F F' f) (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (z : F.total) : (d.mix c hl 0).toFun z = d.toFun z :=
  Subtype.ext (Prod.ext rfl (by simp [Hom.mix_val]))

lemma Hom.mix_one (d c : Hom F F' f) (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (z : F.total) : (d.mix c hl 1).toFun z = c.toFun z :=
  Subtype.ext (Prod.ext (d.base_eq c z) (by simp [Hom.mix_val]))

/-- Mixing two maps that agree at a point gives their common value there. -/
lemma Hom.mix_of_eq (d c : Hom F F' f) (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (t : unitInterval) {z : F.total} (h : d.toFun z = c.toFun z) :
    (d.mix c hl t).toFun z = c.toFun z :=
  Subtype.ext (Prod.ext (d.base_eq c z) (by
    change (1 - (t : ℝ)) * (d.toFun z).1.2 + t * (c.toFun z).1.2 = (c.toFun z).1.2
    rw [h]; ring))

lemma Hom.isSingular_mix {d c : Hom F F' f} (hd : d.IsSingular)
    (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z))
    (t : unitInterval) : (d.mix c hl t).IsSingular :=
  fun z hz ↦ by rw [d.tot_mix c hl t z]; exact hd z hz

/-- A map of 1-mesh families is **surjective on fibres**: every point over `f b` is the image of a
point over `b`. -/
def Hom.FibSurj (c : Hom F F' f) : Prop :=
  ∀ b (q : F'.total), q.1.1 = f.toFun b → ∃ p : F.total, p.1.1 = b ∧ c.toFun p = q

/-- A map of 1-mesh families is **strictly increasing on fibres**. -/
def Hom.FibStrictMono (c : Hom F F' f) : Prop :=
  ∀ p q : F.total, p.1.1 = q.1.1 → p.1.2 < q.1.2 → (c.toFun p).1.2 < (c.toFun q).1.2

/-- Mixing maps strictly increasing on fibres gives a map strictly increasing on fibres. -/
lemma Hom.FibStrictMono.mix {d c : Hom F F' f} (hd : d.FibStrictMono) (hc : c.FibStrictMono)
    (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z)) (t : unitInterval) :
    (d.mix c hl t).FibStrictMono := fun p q hpq h ↦ by
  change (1 - (t : ℝ)) * (d.toFun p).1.2 + t * (c.toFun p).1.2 <
    (1 - (t : ℝ)) * (d.toFun q).1.2 + t * (c.toFun q).1.2
  have h₁ := sub_pos.2 (hd p q hpq h)
  have h₂ := sub_pos.2 (hc p q hpq h)
  have ht₀ : (0 : ℝ) ≤ t := t.2.1
  have ht₁ : (t : ℝ) ≤ 1 := t.2.2
  have key : 0 < (1 - (t : ℝ)) * ((d.toFun q).1.2 - (d.toFun p).1.2) +
      t * ((c.toFun q).1.2 - (c.toFun p).1.2) := by
    rcases lt_or_eq_of_le ht₁ with ht | ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h₁) (mul_nonneg ht₀ h₂.le)
    · rw [ht]; simpa using h₂
  linarith

/-- A map of 1-mesh families is **strictly increasing on the interval strata it does not
collapse**: two points of one stratum of a fibre whose image stratum is not singular have strictly
ordered images. This is the interval-strata clause of DD Term 4.17 (see
FCT/Realization/HomDegStrict.lean for the literal form). -/
def Hom.IntvStrict (c : Hom F F' f) : Prop :=
  ∀ p q : F.total, p.1.1 = q.1.1 → F.tot p = F.tot q → ¬ F'.IsSing (F'.tot (c.toFun p)) →
    p.1.2 < q.1.2 → (c.toFun p).1.2 < (c.toFun q).1.2

/-- Maps strictly increasing on fibres are strictly increasing on interval strata. -/
lemma Hom.FibStrictMono.intvStrict {c : Hom F F' f} (hc : c.FibStrictMono) : c.IntvStrict :=
  fun p q hpq _ _ h ↦ hc p q hpq h

/-- Mixing maps strictly increasing on the interval strata they do not collapse gives such a
map. -/
lemma Hom.IntvStrict.mix {d c : Hom F F' f} (hd : d.IntvStrict) (hc : c.IntvStrict)
    (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z)) (t : unitInterval) :
    (d.mix c hl t).IntvStrict := fun p q hpq ht hs h ↦ by
  rw [Hom.tot_mix] at hs
  change (1 - (t : ℝ)) * (d.toFun p).1.2 + t * (c.toFun p).1.2 <
    (1 - (t : ℝ)) * (d.toFun q).1.2 + t * (c.toFun q).1.2
  have h₁ := sub_pos.2 (hd p q hpq ht hs h)
  have h₂ := sub_pos.2 (hc p q hpq ht (by rwa [← hl]) h)
  have ht₀ : (0 : ℝ) ≤ t := t.2.1
  have ht₁ : (t : ℝ) ≤ 1 := t.2.2
  have key : 0 < (1 - (t : ℝ)) * ((d.toFun q).1.2 - (d.toFun p).1.2) +
      t * ((c.toFun q).1.2 - (c.toFun p).1.2) := by
    rcases lt_or_eq_of_le ht₁ with ht | ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h₁) (mul_nonneg ht₀ h₂.le)
    · rw [ht]; simpa using h₂
  linarith

/-- A map surjective on fibres into a family with closed lower ends sends the lower end of each
fibre to the lower end of the image fibre. -/
lemma Hom.FibSurj.lo_eq {d : Hom F F' f} (hd : d.FibSurj)
    (hF' : ∀ b, F'.loClosed (σ' b)) (q : F.total) (hq : q.1.2 = F.lo q.1.1) :
    (d.toFun q).1.2 = F'.lo (f.toFun q.1.1) := by
  have hb := d.fst q
  refine le_antisymm ?_ (hb ▸ F'.lo_le_of_mem (d.toFun q).2)
  have hm : F'.lo (f.toFun q.1.1) ∈ F'.supp (f.toFun q.1.1) :=
    ⟨Or.inr ⟨hF' _, rfl⟩, by
      rcases eq_or_lt_of_le (F'.lo_le_hi (f.toFun q.1.1)) with h | h
      · exact Or.inr ⟨(F'.closed_of_eq _ h).2, h⟩
      · exact Or.inl h⟩
  obtain ⟨p, hp, hpq⟩ := hd q.1.1 ⟨(f.toFun q.1.1, _), hm⟩ rfl
  have := d.mono q p hp.symm (by rw [hq, ← hp]; exact F.lo_le_of_mem p.2)
  rw [hpq] at this
  exact this

/-- A map surjective on fibres into a family with closed upper ends sends the upper end of each
fibre to the upper end of the image fibre. -/
lemma Hom.FibSurj.hi_eq {d : Hom F F' f} (hd : d.FibSurj)
    (hF' : ∀ b, F'.hiClosed (σ' b)) (q : F.total) (hq : q.1.2 = F.hi q.1.1) :
    (d.toFun q).1.2 = F'.hi (f.toFun q.1.1) := by
  have hb := d.fst q
  refine le_antisymm (hb ▸ F'.le_hi_of_mem (d.toFun q).2) ?_
  have hm : F'.hi (f.toFun q.1.1) ∈ F'.supp (f.toFun q.1.1) :=
    ⟨by
      rcases eq_or_lt_of_le (F'.lo_le_hi (f.toFun q.1.1)) with h | h
      · exact Or.inr ⟨(F'.closed_of_eq _ h).1, h.symm⟩
      · exact Or.inl h, Or.inr ⟨hF' _, rfl⟩⟩
  obtain ⟨p, hp, hpq⟩ := hd q.1.1 ⟨(f.toFun q.1.1, _), hm⟩ rfl
  have := d.mono p q hp (by rw [hq, ← hp]; exact F.le_hi_of_mem p.2)
  rw [hpq] at this
  exact this

/-- **Mixing maps surjective on fibres gives a map surjective on fibres**, by the intermediate value
theorem on the interval of a fibre between preimages of the given point under the two maps. -/
lemma Hom.FibSurj.mix {d c : Hom F F' f} (hd : d.FibSurj) (hc : c.FibSurj)
    (hl : ∀ z, F'.tot (d.toFun z) = F'.tot (c.toFun z)) (t : unitInterval) :
    (d.mix c hl t).FibSurj := by
  intro b q hq
  obtain ⟨p₁, hp₁, hpq₁⟩ := hd b q hq
  obtain ⟨p₂, hp₂, hpq₂⟩ := hc b q hq
  set a := min p₁.1.2 p₂.1.2
  set a' := max p₁.1.2 p₂.1.2
  have hy₁ : p₁.1.2 ∈ F.supp b := hp₁ ▸ p₁.2
  have hy₂ : p₂.1.2 ∈ F.supp b := hp₂ ▸ p₂.2
  have hle : a ≤ a' := min_le_max
  have hmem : ∀ y ∈ Icc a a', y ∈ F.supp b := fun y hy ↦ by
    rcases le_total p₁.1.2 p₂.1.2 with h | h
    · exact mem_supp_of_between hy₁ hy₂ ((min_eq_left h).symm ▸ hy.1)
        ((max_eq_right h).symm ▸ hy.2)
    · exact mem_supp_of_between hy₂ hy₁ ((min_eq_right h).symm ▸ hy.1)
        ((max_eq_left h).symm ▸ hy.2)
  let e : Icc a a' → F.total := fun y ↦ ⟨(b, y.1), hmem y.1 y.2⟩
  have he : Continuous e :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  let φ : Icc a a' → ℝ := fun y ↦ ((d.mix c hl t).toFun (e y)).1.2
  have hφ : Continuous φ :=
    continuous_snd.comp (continuous_subtypeVal.comp ((d.mix c hl t).continuous.comp he))
  have : PreconnectedSpace (Icc a a') := Subtype.preconnectedSpace isPreconnected_Icc
  have h₁ : (d.toFun (e ⟨a, le_rfl, hle⟩)).1.2 ≤ q.1.2 := by
    rw [← hpq₁]; exact d.mono _ _ hp₁.symm (min_le_left _ _)
  have h₂ : (c.toFun (e ⟨a, le_rfl, hle⟩)).1.2 ≤ q.1.2 := by
    rw [← hpq₂]; exact c.mono _ _ hp₂.symm (min_le_right _ _)
  have h₃ : q.1.2 ≤ (d.toFun (e ⟨a', hle, le_rfl⟩)).1.2 := by
    rw [← hpq₁]; exact d.mono _ _ hp₁ (le_max_left _ _)
  have h₄ : q.1.2 ≤ (c.toFun (e ⟨a', hle, le_rfl⟩)).1.2 := by
    rw [← hpq₂]; exact c.mono _ _ hp₂ (le_max_right _ _)
  have ht₀ : (0 : ℝ) ≤ t := t.2.1
  have ht₁ : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
  have hqm : q.1.2 ∈ Icc (φ ⟨a, le_rfl, hle⟩) (φ ⟨a', hle, le_rfl⟩) := by
    change (1 - (t : ℝ)) * (d.toFun (e _)).1.2 + t * (c.toFun (e _)).1.2 ≤ q.1.2 ∧
      q.1.2 ≤ (1 - (t : ℝ)) * (d.toFun (e _)).1.2 + t * (c.toFun (e _)).1.2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h₁ ht₁, mul_le_mul_of_nonneg_left h₂ ht₀]
    · nlinarith [mul_le_mul_of_nonneg_left h₃ ht₁, mul_le_mul_of_nonneg_left h₄ ht₀]
  obtain ⟨y, hy⟩ := intermediate_value_univ _ _ hφ hqm
  refine ⟨e y, rfl, Subtype.ext (Prod.ext ?_ hy)⟩
  change (d.toFun (e y)).1.1 = q.1.1
  rw [d.fst, hq]

end MeshFamily

namespace MeshTower

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  {f : StratMap σ σ'}

/-- The one-stage tower of a 1-mesh family. -/
abbrev one (F : MeshFamily σ) : MeshTower 1 σ := ⟨F, PUnit.unit⟩

variable {F : MeshFamily σ} {F' : MeshFamily σ'} (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle)

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
lemma continuous_fst_one :
    Continuous fun e : MapData (one F) (one F') ↦ (e.1 : C(F.total, F'.total)) :=
  @continuous_fst _ _ _ (MapData.topology (n := 0) (σ := F.tot) (σ' := F'.tot) PUnit.unit
    PUnit.unit)

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
lemma exists_of_mem_singHomSp_one {e : MapData (one F) (one F')}
    (he : e ∈ SingHomSp (one F) (one F') f) : ∃ d : MeshFamily.Hom F F' f, d.IsSingular ∧
      d.cmap = e.1 := by
  obtain ⟨⟨d, _⟩, ⟨hd, -⟩, hde⟩ := he
  exact ⟨d, hd, congrArg Prod.fst hde⟩

/-- Two singular maps in the same fibre send every point into the same stratum. -/
lemma tot_eq_of_mem_singFib
    {c : (ETrsGen (one F) ⟨hF, trivial⟩).Hom (ETrsGen (one F') ⟨hF', trivial⟩) f.fpos}
    {e e' : SingHomSp (one F) (one F') f} (he : e ∈ SingFib _ _ c) (he' : e' ∈ SingFib _ _ c)
    {d d' : MeshFamily.Hom F F' f} (hd : d.cmap = e.1.1) (hd' : d'.cmap = e'.1.1) (z : F.total) :
    F'.tot (d.toFun z) = F'.tot (d'.toFun z) := by
  have h₁ := etrsSing_eq (T := one F) (T' := one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ e
    (⟨d, PUnit.unit⟩ : (one F).Hom (one F') f) (Prod.ext hd rfl)
  have h₂ := etrsSing_eq (T := one F) (T' := one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ e'
    (⟨d', PUnit.unit⟩ : (one F).Hom (one F') f) (Prod.ext hd' rfl)
  have he : etrsSing _ _ e = c := he
  have he' : etrsSing _ _ e' = c := he'
  rw [he] at h₁
  rw [he'] at h₂
  have H := h₁.symm.trans h₂
  have := congrArg (fun x ↦ (x.1.toFun ⟨F.tot z, z, rfl⟩).1) H
  change d.lab (F.tot z) = d'.lab (F.tot z) at this
  rw [← d.comm, ← d'.comm] at this
  exact this

/-- **Nonempty fibres of the entrance path truss functor on singular maps of one-stage towers are
contractible** (DD Prop 4.99 at `n = 1`), when the total space of the source is locally compact:
the straight-line homotopy to a point of the fibre stays in the fibre. -/
theorem contractibleSpace_singFib_one [LocallyCompactSpace F.total]
    (c : (ETrsGen (one F) ⟨hF, trivial⟩).Hom (ETrsGen (one F') ⟨hF', trivial⟩) f.fpos)
    (hne : (SingFib _ _ c).Nonempty) : ContractibleSpace (SingFib _ _ c) := by
  set X := SingFib (T := one F) (T' := one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ c
  obtain ⟨e₀, he₀⟩ := hne
  have : Nonempty X := ⟨⟨e₀, he₀⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  -- witnesses
  choose wit hwit using fun x : X ↦ exists_of_mem_singHomSp_one x.1.2
  obtain ⟨c₀, hc₀, hc₀e⟩ := exists_of_mem_singHomSp_one e₀.2
  have hl : ∀ x : X, ∀ z, F'.tot ((wit x).toFun z) = F'.tot (c₀.toFun z) := fun x z ↦
    tot_eq_of_mem_singFib hF hF' x.2 he₀ (hwit x).2 hc₀e z
  -- the homotopy
  let G : unitInterval × X → MeshFamily.Hom F F' f := fun p ↦ (wit p.2).mix c₀ (hl p.2) p.1
  have hGs : ∀ p, (G p).IsSingular := fun p ↦ MeshFamily.Hom.isSingular_mix (hwit p.2).1 _ p.1
  have hmem : ∀ p : unitInterval × X,
      ((G p).cmap, PUnit.unit) ∈ SingHomSp (one F) (one F') f := fun p ↦
    ⟨⟨G p, PUnit.unit⟩, ⟨hGs p, trivial⟩, rfl⟩
  have hfib : ∀ p : unitInterval × X,
      (⟨_, hmem p⟩ : SingHomSp (one F) (one F') f) ∈ SingFib _ _ c := by
    intro p
    have hx : etrsSing (T := one F) (T' := one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ p.2.1 = c :=
      p.2.2
    have hx' := (etrsSing_eq (T := one F) (T' := one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ p.2.1
      (⟨wit p.2, PUnit.unit⟩ : (one F).Hom (one F') f) (Prod.ext (hwit p.2).2 rfl)).symm.trans hx
    refine (etrsSing_eq (T := one F) (T' := one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ ⟨_, hmem p⟩
      (⟨G p, PUnit.unit⟩ : (one F).Hom (one F') f) rfl).trans (Eq.trans ?_ hx')
    refine Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ ⟨fun z ↦ ?_, trivial⟩)
    exact (wit p.2).tot_mix c₀ (hl p.2) p.1 z
  let H : unitInterval × X → X := fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  -- the values, in coordinates
  have hval : ∀ (p : unitInterval × X) (z : F.total), ((G p).toFun z).1 =
      ((p.2.1.1.1 z).1.1, (1 - (p.1 : ℝ)) * (p.2.1.1.1 z).1.2 + p.1 * (e₀.1.1 z).1.2) := by
    intro p z
    rw [MeshFamily.Hom.mix_val, ← (hwit p.2).2, ← hc₀e]
    rfl
  have hcont : Continuous H := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ continuous_const
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_induced_rng.2 ?_
    have hfun : (fun q : (unitInterval × X) × F.total ↦ ((G q.1).toFun q.2).1) = fun q ↦
        ((q.1.2.1.1.1 q.2).1.1, (1 - (q.1.1 : ℝ)) * (q.1.2.1.1.1 q.2).1.2 +
          q.1.1 * (e₀.1.1 q.2).1.2) := funext fun q ↦ hval q.1 q.2
    change Continuous fun q : (unitInterval × X) × F.total ↦ ((G q.1).toFun q.2).1
    rw [hfun]
    have hx : Continuous fun q : (unitInterval × X) × F.total ↦
        (q.1.2.1.1.1 : C(F.total, F'.total)) :=
      continuous_fst_one.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)))
    have hev : Continuous fun q : (unitInterval × X) × F.total ↦
        ((q.1.2.1.1.1 q.2 : F'.total) : B' × ℝ) :=
      continuous_subtypeVal.comp (continuous_eval.comp (hx.prodMk continuous_snd))
    have he₀ : Continuous fun q : (unitInterval × X) × F.total ↦
        ((e₀.1.1 q.2 : F'.total) : B' × ℝ) :=
      continuous_subtypeVal.comp (e₀.1.1.continuous.comp continuous_snd)
    have ht : Continuous fun q : (unitInterval × X) × F.total ↦ (q.1.1 : ℝ) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
    exact (continuous_fst.comp hev).prodMk (((continuous_const.sub ht).mul
      (continuous_snd.comp hev)).add (ht.mul (continuous_snd.comp he₀)))
  refine ⟨⟨e₀, he₀⟩, ⟨⟨⟨H, hcont⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext (ContinuousMap.ext fun z ↦ ?_) rfl))
    change (G (0, x)).toFun z = x.1.1.1 z
    rw [MeshFamily.Hom.mix_zero, ← (hwit x).2]
    rfl
  · refine Subtype.ext (Subtype.ext (Prod.ext (ContinuousMap.ext fun z ↦ ?_) rfl))
    change (G (1, x)).toFun z = e₀.1.1 z
    rw [MeshFamily.Hom.mix_one, ← hc₀e]
    rfl

/-- The total space of a closed 1-mesh over the point is compact, so locally compact. -/
lemma locallyCompactSpace_total {F : MeshFamily pointStrat.{0, 0}} (hF : F.IsClosedBundle) :
    LocallyCompactSpace F.total :=
  (MeshFamily.isClosed_total_of_closed hF.1 hF.2).locallyCompactSpace

/-- **The fibres of the entrance path truss functor on singular maps of closed 1-meshes are
contractible** (DD Prop 4.99 and Rmk 4.100 at `n = 1`): over every singular map of entrance path
trusses the fibre is nonempty and contractible, so weakly contractible. -/
theorem contractibleSpace_singFib_closed {F F' : MeshFamily pointStrat.{0, 0}}
    (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
    (c : (ETrsGen (one F) ⟨MeshFamily.isEntrBundle_of_isClosedBundle hF, trivial⟩).Hom
      (ETrsGen (one F') ⟨MeshFamily.isEntrBundle_of_isClosedBundle hF', trivial⟩) OrderHom.id)
    (hc : c.IsSingular) :
    ContractibleSpace (SingFib (f := StratMap.id pointStrat) _ _ c) := by
  have := locallyCompactSpace_total hF
  obtain ⟨e, he⟩ := exists_etrsSing_eq (one F) (one F') ⟨hF, trivial⟩ ⟨hF', trivial⟩ c hc
  exact contractibleSpace_singFib_one (MeshFamily.isEntrBundle_of_isClosedBundle hF)
    (MeshFamily.isEntrBundle_of_isClosedBundle hF') c ⟨e, he⟩

end MeshTower

end FCT.Mesh
