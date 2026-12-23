module

public import FCT.Realization.CrsMshGen

/-!
# Mesh coarsenings induce endpoint-preserving truss coarsenings

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Term 4.59, Rmk 4.84 and
Term 2.217: the entrance path truss functor carries mesh coarsenings to truss coarsenings (DD
write `ETrs : crsmesh n → crstruss n`).  This is the converse direction to `CrsMsh`/`CrsMshGen`.

A map of 1-mesh families whose map of total spaces is a bijection, over a base map that is
injective, induces on entrance path 1-truss bundles a fibrewise endpoint-preserving coarsening
(`MeshFamily.Hom.entrMap_fib_isEPC`):

* regular sheets go to regular sheets, since a regular sheet meets each fibre in more than one
  point (`MeshFamily.exists_lt_height_eq`) and a singular sheet in exactly one;
* every sheet of the target fibre is hit, since every height occurs over every point of a base
  stratum (`MeshFamily.exists_height`);
* singular end sheets go to singular sheets, since the map is increasing on fibres and a regular
  sheet has points below and above any of its points.

**`MeshTower.isEPC_etrsGenMap`**: for a mesh coarsening of mesh towers (every level a
homeomorphism of total spaces, `MeshTower.Hom.IsCoarsening`) over an injective base map, the
induced map of entrance path trusses `ETrsGen.map` is a coarsening (`Tower.Hom.IsCoarsening`) and
endpoint-preserving (`Tower.Hom.IsEndPres`).  Over the point: `etrsGenMap_isCoarsening_of_nMesh`.
-/

@[expose] public section

noncomputable section

open Set FCT.Truss

namespace FCT.Mesh

universe u v

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-- **A non-cut point of a fibre has another point of the same height below it.** -/
lemma exists_lt_height_eq {b : B} {y : ℝ} (hy : y ∈ F.supp b) (hc : y ∉ F.cutSet b) :
    ∃ y' ∈ F.supp b, y' < y ∧ F.height b y' = F.height b y := by
  set k := F.below b y with hk
  have hkn := below_le_ncut (F := F) b y
  set L : ℝ := if k = 0 then F.lo b else F.cut (σ b) (k - 1) b with hL
  have hLy : L < y := by
    rw [hL]; split_ifs with h0
    · rcases hy.1 with h | ⟨hcl, rfl⟩
      · exact h
      · exact absurd (F.mem_cutSet.2 ⟨0, (F.lo_cut b hcl).1, (F.lo_cut b hcl).2⟩) hc
    · exact (F.cut_lt_iff_below (by omega)).2 (by omega)
  have hloL : F.lo b ≤ L := by
    rw [hL]; split_ifs with h0
    · exact le_rfl
    · exact F.lo_le_of_mem (F.cut_mem b (i := k - 1) (by omega))
  set y' := (L + y) / 2 with hy'd
  have h1 : L < y' := by rw [hy'd]; linarith
  have h2 : y' < y := by rw [hy'd]; linarith
  have hy' : y' ∈ F.supp b :=
    ⟨Or.inl (by linarith), Or.inl (by linarith [F.le_hi_of_mem hy])⟩
  have hiff : ∀ i < F.ncut (σ b), F.cut (σ b) i b < y' ↔ F.cut (σ b) i b < y := by
    intro i hi
    constructor
    · intro h; linarith
    · intro h
      have hik : i + 1 ≤ k := (F.cut_lt_iff_below hi).1 h
      have : F.cut (σ b) i b ≤ L := by
        rw [hL, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact F.cut_le (by omega) (by omega)
      linarith
  have hb : F.below b y' = k := by
    unfold below
    rw [Finset.filter_congr fun i hi ↦ hiff i (Finset.mem_range.1 hi)]
    rfl
  have hc' : y' ∉ F.cutSet b := by
    rw [F.mem_cutSet]
    rintro ⟨i, hi, he⟩
    by_cases h : F.cut (σ b) i b < y
    · have := (hiff i hi).2 h
      rw [he] at this
      exact lt_irrefl _ this
    · have : y ≤ F.cut (σ b) i b := not_lt.1 h
      rw [he] at this
      linarith
  refine ⟨y', hy', h2, ?_⟩
  rw [F.height_even_of_notMem hc', F.height_even_of_notMem hc, hb]

/-- **A non-cut point of a fibre has another point of the same height above it.** -/
lemma exists_gt_height_eq {b : B} {y : ℝ} (hy : y ∈ F.supp b) (hc : y ∉ F.cutSet b) :
    ∃ y' ∈ F.supp b, y < y' ∧ F.height b y' = F.height b y := by
  set k := F.below b y with hk
  have hkn := below_le_ncut (F := F) b y
  set U : ℝ := if k = F.ncut (σ b) then F.hi b else F.cut (σ b) k b with hU
  have hyU : y < U := by
    rw [hU]; split_ifs with h0
    · rcases hy.2 with h | ⟨hcl, rfl⟩
      · exact h
      · obtain ⟨hpos, hcut⟩ := F.hi_cut b hcl
        exact absurd (F.mem_cutSet.2 ⟨_, by omega, hcut⟩) hc
    · have hlt : k < F.ncut (σ b) := by omega
      rcases lt_or_ge y (F.cut (σ b) k b) with h | h
      · exact h
      · rcases h.lt_or_eq with h | h
        · have := (F.cut_lt_iff_below hlt).1 h; omega
        · exact absurd (F.mem_cutSet.2 ⟨k, hlt, h⟩) hc
  have hUhi : U ≤ F.hi b := by
    rw [hU]; split_ifs with h0
    · exact le_rfl
    · exact F.le_hi_of_mem (F.cut_mem b (i := k) (by omega))
  set y' := (y + U) / 2 with hy'd
  have h1 : y' < U := by rw [hy'd]; linarith
  have h2 : y < y' := by rw [hy'd]; linarith
  have hy' : y' ∈ F.supp b :=
    ⟨Or.inl (by linarith [F.lo_le_of_mem hy]), Or.inl (by linarith)⟩
  have hiff : ∀ i < F.ncut (σ b), F.cut (σ b) i b < y' ↔ F.cut (σ b) i b < y := by
    intro i hi
    constructor
    · intro h
      by_contra hn
      have hki : k ≤ i := by
        by_contra hki
        exact hn ((F.cut_lt_iff_below hi).2 (by omega))
      have : U ≤ F.cut (σ b) i b := by
        rw [hU, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact F.cut_le hki hi
      linarith
    · intro h; linarith
  have hb : F.below b y' = k := by
    unfold below
    rw [Finset.filter_congr fun i hi ↦ hiff i (Finset.mem_range.1 hi)]
    rfl
  have hc' : y' ∉ F.cutSet b := by
    rw [F.mem_cutSet]
    rintro ⟨i, hi, he⟩
    by_cases h : F.cut (σ b) i b < y
    · rw [he] at h
      linarith
    · have hki : k ≤ i := by
        by_contra hki
        exact h ((F.cut_lt_iff_below hi).2 (by omega))
      have : U ≤ F.cut (σ b) i b := by
        rw [hU, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact F.cut_le hki hi
      rw [he] at this
      linarith
  refine ⟨y', hy', h2, ?_⟩
  rw [F.height_even_of_notMem hc', F.height_even_of_notMem hc, hb]

/-- A point of odd height is a cut. -/
lemma mem_cutSet_of_odd {b : B} {y : ℝ} (h : F.height b y % 2 = 1) : y ∈ F.cutSet b := by
  by_contra hc
  rw [F.height_even_of_notMem hc] at h
  omega

/-- Two points of the same odd height over the same base point are equal. -/
lemma eq_of_height_eq_odd {b : B} {y y' : ℝ} (h : F.height b y = F.height b y')
    (hodd : F.height b y % 2 = 1) : y = y' := by
  obtain ⟨i, hi⟩ : ∃ i, F.height b y = 2 * i + 1 := ⟨F.height b y / 2, by omega⟩
  have h1 := (F.height_eq_odd_iff (i := i)).1 hi
  have h2 := (F.height_eq_odd_iff (i := i)).1 (h ▸ hi)
  rw [h1.2, h2.2]

end MeshFamily

/-! ### The fibre maps -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')]
  (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle)
  (hinj : Function.Injective c.toFun) (hsurj : Function.Surjective c.toFun)
  (hf : Function.Injective f.toFun)

omit [Fact (IsEntrAntisymm σ')] in
/-- A point of a given height over a point of the base stratum. -/
lemma exists_pt (x : FPos σ) (e : F.Fib x) :
    ∃ p : F.total, F.tot p = e.1.1 ∧ σ p.1.1 = x.1 := by
  obtain ⟨b, hb⟩ := x.2
  have hb : σ b = x.1 := hb
  obtain ⟨y, hy, he⟩ := exists_height (F := F) b (k := ht e) (by rw [hb]; exact (ht_mem e).1)
    (by rw [hb]; exact (ht_mem e).2)
  exact ⟨⟨(b, y), hy⟩, by rw [Fib.eq e]; exact Prod.ext hb he, hb⟩

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
lemma tot_toFun (p : F.total) : F'.tot (c.toFun p) = c.lab (F.tot p) := c.comm p

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
lemma height_toFun (p : F.total) :
    F'.height (c.toFun p).1.1 (c.toFun p).1.2 = (c.lab (F.tot p)).2 :=
  congrArg Prod.snd (c.comm p)

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
include hsurj hf in
/-- Over an injective base map, a bijection of total spaces restricts to fibres: a preimage of a
point over `f b` lies over `b`. -/
lemma exists_preimage_fibre (b : B) (q : F'.total) (hq : q.1.1 = f.toFun b) :
    ∃ p : F.total, p.1.1 = b ∧ c.toFun p = q := by
  obtain ⟨p, rfl⟩ := hsurj q
  exact ⟨p, hf ((c.fst p).symm.trans hq), rfl⟩

include hinj hsurj hf in
/-- **The fibre maps of the induced entrance path bundle map are endpoint-preserving
coarsenings.** -/
theorem Hom.entrMap_fib_isEPC (x : FPos σ) : ((c.entrMap hF hF').fib x).IsEPC := by
  -- the label of the image sheet
  have hlab : ∀ s : F.Fib x, (((c.entrMap hF hF').fib x).toFun s).1.1 = c.lab s.1.1 :=
    fun _ ↦ rfl
  refine ⟨⟨fun s hs ↦ ?_, fun t ↦ ?_⟩, fun s hs ↦ ?_⟩
  · -- regular to regular
    change (if ht s % 2 = 0 then 1 else 0 : Fin 2) = 1 at hs
    change (if (c.lab s.1.1).2 % 2 = 0 then 1 else 0 : Fin 2) = 1
    have hse : ht s % 2 = 0 := by
      by_contra h; simp [h] at hs
    obtain ⟨p, hp, -⟩ := exists_pt x s
    have hpe : F.height p.1.1 p.1.2 = ht s := congrArg Prod.snd hp
    have hnc : p.1.2 ∉ F.cutSet p.1.1 := fun h ↦ by
      obtain ⟨i, hi, he⟩ := F.mem_cutSet.1 h
      have := (F.height_eq_odd_iff (i := i)).2 ⟨hi, he.symm⟩
      omega
    obtain ⟨y', hy', hlt, hh⟩ := exists_lt_height_eq p.2 hnc
    set p' : F.total := ⟨(p.1.1, y'), hy'⟩
    have hp' : F.tot p' = F.tot p := Prod.ext rfl hh
    suffices hev : (c.lab s.1.1).2 % 2 = 0 by rw [ite_eq_left_of_eq_true _ _ (eq_true hev)]
    by_contra hodd
    have hodd' : (c.lab s.1.1).2 % 2 = 1 := by omega
    have h1 := height_toFun c p
    have h2 := height_toFun c p'
    rw [hp'] at h2
    rw [hp] at h1 h2
    have hb : (c.toFun p').1.1 = (c.toFun p).1.1 := by rw [c.fst, c.fst]
    have hy : (c.toFun p').1.2 = (c.toFun p).1.2 := by
      rw [← hb] at h1
      exact F'.eq_of_height_eq_odd (h2.trans h1.symm) (by rw [h2]; exact hodd')
    have : c.toFun p' = c.toFun p := Subtype.ext (Prod.ext hb hy)
    have := congrArg (fun q : F.total ↦ q.1.2) (hinj this)
    exact (ne_of_lt hlt) this
  · -- surjective
    obtain ⟨b, hb⟩ := x.2
    have hb : σ b = x.1 := hb
    have hfb : σ' (f.toFun b) = (f.fpos x).1 := by rw [f.comm, hb]; rfl
    obtain ⟨y, hy, he⟩ := exists_height (F := F') (f.toFun b) (k := ht t)
      (by rw [hfb]; exact (ht_mem t).1) (by rw [hfb]; exact (ht_mem t).2)
    obtain ⟨p, hpb, hpq⟩ := exists_preimage_fibre c hsurj hf b ⟨(f.toFun b, y), hy⟩ rfl
    refine ⟨⟨⟨F.tot p, ⟨p, rfl⟩⟩, Subtype.ext ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · change σ p.1.1 = x.1; rw [hpb, hb]
    · change c.lab (F.tot p) = t.1.1
      rw [← c.comm, hpq, Fib.eq t]
      exact Prod.ext hfb he
  · -- endpoint preservation
    obtain ⟨hend, hs0⟩ := hs
    change (if ht s % 2 = 0 then 1 else 0 : Fin 2) = 0 at hs0
    change (if (c.lab s.1.1).2 % 2 = 0 then 1 else 0 : Fin 2) = 0
    have hso : ht s % 2 = 1 := by
      by_contra h; simp [show ht s % 2 = 0 by omega] at hs0
    suffices hodd : (c.lab s.1.1).2 % 2 = 1 by simp [hodd]
    by_contra hreg
    have heven : (c.lab s.1.1).2 % 2 = 0 := by omega
    obtain ⟨p, hp, -⟩ := exists_pt x s
    have hpe : F.height p.1.1 p.1.2 = ht s := congrArg Prod.snd hp
    have h1 := height_toFun c p
    rw [hp] at h1
    have hnc : (c.toFun p).1.2 ∉ F'.cutSet (c.toFun p).1.1 := fun h ↦ by
      obtain ⟨i, hi, he⟩ := F'.mem_cutSet.1 h
      have := (F'.height_eq_odd_iff (i := i)).2 ⟨hi, he.symm⟩
      omega
    -- the sheet of a point over the base point of `p`
    have hsheet : ∀ (p'' : F.total), p''.1.1 = p.1.1 → F.height p.1.1 p''.1.2 = ht s →
        p''.1.2 = p.1.2 := fun p'' hb' hh ↦
      F.eq_of_height_eq_odd (hh.trans hpe.symm) (by rw [hh]; exact hso)
    have hsheet' : ∀ (p'' : F.total), p''.1.1 = p.1.1 → ∃ e : F.Fib x, ht e =
        F.height p.1.1 p''.1.2 := fun p'' hb' ↦ by
      refine ⟨⟨⟨F.tot p'', ⟨p'', rfl⟩⟩, Subtype.ext ?_⟩, ?_⟩
      · change σ p''.1.1 = x.1
        rw [hb']; exact (congrArg Prod.fst hp).trans (Fib.fst s)
      · change F.height p''.1.1 p''.1.2 = _; rw [hb']
    rcases hend with hmin | hmax
    · -- `s` is the bottom sheet: a point below the image has a preimage below `p`
      obtain ⟨y'', hy'', hlt, -⟩ := exists_lt_height_eq (c.toFun p).2 hnc
      obtain ⟨p'', hb'', hpq⟩ := exists_preimage_fibre c hsurj hf p.1.1
        ⟨((c.toFun p).1.1, y''), hy''⟩ (c.fst p)
      have hlt' : p''.1.2 < p.1.2 := by
        by_contra hge
        have := c.mono p p'' hb''.symm (not_lt.1 hge)
        rw [hpq] at this
        exact absurd this (not_le.2 hlt)
      obtain ⟨e, he⟩ := hsheet' p'' hb''
      have hle : ht s ≤ ht e := hmin e
      have hle' : F.height p.1.1 p''.1.2 ≤ ht s := hpe ▸ F.height_mono hlt'.le
      have := hsheet p'' hb'' (by omega)
      exact (ne_of_lt hlt') this
    · obtain ⟨y'', hy'', hlt, -⟩ := exists_gt_height_eq (c.toFun p).2 hnc
      obtain ⟨p'', hb'', hpq⟩ := exists_preimage_fibre c hsurj hf p.1.1
        ⟨((c.toFun p).1.1, y''), hy''⟩ (c.fst p)
      have hlt' : p.1.2 < p''.1.2 := by
        by_contra hge
        have := c.mono p'' p hb'' (not_lt.1 hge)
        rw [hpq] at this
        exact absurd this (not_le.2 hlt)
      obtain ⟨e, he⟩ := hsheet' p'' hb''
      have hle : ht e ≤ ht s := hmax e
      have hle' : ht s ≤ F.height p.1.1 p''.1.2 := hpe ▸ F.height_mono hlt'.le
      have := hsheet p'' hb'' (by omega)
      exact (ne_of_lt hlt') this.symm

end MeshFamily

/-! ### Towers -/

namespace MeshTower

/-- **The entrance path truss map of a mesh coarsening is an endpoint-preserving truss
coarsening** (DD arXiv:2112.14700, `ETrs : crsmesh n → crstruss n`, with Term 4.59 and
Term 2.217): for a map of mesh towers whose maps of total spaces are homeomorphisms on every
level, over an injective base map, the induced map of entrance path trusses is fibrewise regular,
surjective and endpoint-preserving on every level. -/
theorem isEPC_etrsGenMap : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) →
    {f : StratMap σ σ'} → (c : T.Hom T' f) → c.IsCoarsening → Function.Injective f.toFun →
    (ETrsGen.map hT hT' c).IsCoarsening ∧ (ETrsGen.map hT hT' c).IsEndPres
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩,
    ⟨⟨e, he⟩, hh⟩, hf =>
    have hinj : Function.Injective c.toFun := fun p q hpq ↦ e.injective (by rw [he, he, hpq])
    have hsurj : Function.Surjective c.toFun := fun q ↦
      ⟨e.symm q, by rw [← he, e.apply_symm_apply]⟩
    have ih := isEPC_etrsGenMap hT hT' h hh hinj
    ⟨⟨fun x ↦ (c.entrMap_fib_isEPC hF hF' hinj hsurj hf x).1, ih.1⟩,
      ⟨fun x ↦ (c.entrMap_fib_isEPC hF hF' hinj hsurj hf x).2, ih.2⟩⟩

end MeshTower

/-- **Mesh coarsenings of `n`-meshes induce endpoint-preserving coarsenings of their entrance
path trusses.** -/
theorem NMesh.isEPC_etrsGenMap {n : ℕ} {M M' : NMesh n} (hM : M.HasEntrBundles)
    (hM' : M'.HasEntrBundles) (c : M.Hom M' (StratMap.id pointStrat)) (hc : c.IsCoarsening) :
    (ETrsGen.map hM hM' c).IsCoarsening ∧ (ETrsGen.map hM hM' c).IsEndPres :=
  MeshTower.isEPC_etrsGenMap hM hM' c hc fun _ _ h ↦ h

/-! ### Checks -/

namespace Tests

/-- The realization of the open collapse `r s r s r → r s r` induces back an endpoint-preserving
truss coarsening. -/
example : (ETrsGen.map (hasEntrBundles_CMshGen _) (hasEntrBundles_CMshGen _)
    (CrsMshGen collapseLeftTower isCoarsening_collapseLeftTower isEndPres_collapseLeftTower
      (Tower.regEndsMono_one _))).IsCoarsening :=
  (NMesh.isEPC_etrsGenMap _ _ _ (isCoarsening_CrsMshGen _ _ _ _)).1

end Tests

end FCT.Mesh
