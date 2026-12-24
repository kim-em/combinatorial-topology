module

public import FCT.Realization.SubdivFlat

/-!
# Towards DD Lemma 4.133: the refined stages

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Lemma 4.133 (framed
subdivisions are flat), stated as `FramedSubdivFlat` in `FCT.Realization.CellSubdiv`. DD's outline
refines each stage of `cellMsh X` along the cellwise maps of meshes `cellMsh (Y^{≥ y}) → cellMsh X`.
`FCT.Realization.SubdivFlat` shows that the images of the strata of these pieces partition every
level. This file builds the refined stages as families of 1-meshes: same framing bounds, hence the
same total spaces, and as cuts the images of the cuts of the pieces.

* `sortedAt C j` (the `j`-th element of a finite set of reals), `card_image_eq_of_eq_iff` and
  `sortedAt_image_of_lt_iff` (sorting is transported along a common order pattern).
* **`continuousOn_sortedAt_of_graphs`** (with `card_eq_of_graphs`): if over a set `A` the finite
  sets `C b` are the values of finitely many functions continuous on `A`, any two of which agree
  on all of `A` once they agree at one point, then `C b` has constant size over `A` and its sorted
  elements are continuous on `A`.
* `ClosedCutData ρ` and **`ClosedCutData.toFamily`**: a closed family of 1-meshes over `(B, ρ)`
  given by framing bounds and cut sets of constant size with continuous sorted elements;
  `cutSet_toFamily`, `mem_supp_toFamily`.
* For pieces `c i : F i → F'` (maps of closed 1-mesh families, injective, over injective base
  maps): `MeshFamily.imgCuts c b` (the images of the cuts of the pieces over `b`),
  `finite_imgCuts`, `Hom.lt_of_not_isSing` (images of non-cut points lie strictly inside the
  fibre), `lo_hi_mem_imgCuts` (the framing bounds of `F'` are image cuts, when the pieces cover)
  and **`exists_graphs_imgCuts`**: if a stratification `ρ` of the base of `F'` puts the `ρ`-stratum
  of each `β i v` inside the image of the stratum of `v`, and the images of the total strata of
  the pieces partition the total space of `F'` (`IsImgPartition`), then over each `ρ`-stratum the
  image cuts are continuous graphs in the above sense.
* **`MeshFamily.refineData`** (the refined stage, as `ClosedCutData ρ`), `total_refineData` (its
  total space is that of `F'`) and `cutSet_refineData` (its cuts are the image cuts).
* The strata of the refined stage: `exists_sortedAt_eq`, `sortedAt_succ_le`,
  `lt_iff_lt_of_isPreconnected`, `sortedAt_eq_of_isPreconnected` (ranks of continuous graphs are
  constant on a preconnected set), `MeshFamily.between_of_height_eq`, `exists_ne_tot_eq` (a
  non-cut sheet meets each fibre twice), `Hom.exists_eq_of_le` (intermediate values along a
  fibre), `cutPoint`, `notMem_imgCuts_of_not_isSing`, `not_between_imgCuts`, `toRefine`,
  `height_refine_of_not_isSing`, `sortedAt_refine_transport`, and the two halves of the
  identification of the strata: **`tot_toRefine_eq`** (the image of a sheet of a piece lies in one
  refined stratum) and **`exists_of_tot_toRefine_eq`** (a refined stratum through such an image lies
  in it). Both assume that the image of a stratum of the base of a piece lies in one `ρ`-stratum and
  that the `ρ`-strata are preconnected.
* **`MeshFamily.isPreconnected_tot_preimage`** (sheets of a closed family over preconnected base
  strata are preconnected), **`MeshTower.isPreconnected_topStrat`** and
  `NMesh.isPreconnected_topStrat` (the strata of a closed mesh are preconnected).

* `Entr.exists_push`, `Entr.exists_pull` (entrance chains along continuous maps and along closed
  embeddings whose image is a union of strata), `isClosedEmbedding_toRefine` and
  **`MeshFamily.isClosedBundle_refineData`**: the refined stage is a closed 1-mesh bundle (lift
  inside one piece and push the lift forward).

The refined tower is assembled in `FCT.Realization.SubdivTower`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

/-! ### Sorted finite sets of reals -/

/-- The `j`-th element, from below, of a finite set of reals (`0` past the last). -/
def sortedAt (C : Finset ℝ) (j : ℕ) : ℝ :=
  if h : j < C.card then C.orderEmbOfFin rfl ⟨j, h⟩ else 0

lemma sortedAt_mem {C : Finset ℝ} {j : ℕ} (hj : j < C.card) : sortedAt C j ∈ C := by
  simp only [sortedAt, hj, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem _ _ _

lemma sortedAt_lt {C : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < C.card) :
    sortedAt C i < sortedAt C j := by
  simp only [sortedAt, hij.trans hj, hj, ↓reduceDIte]
  exact (C.orderEmbOfFin rfl).strictMono (show (⟨i, _⟩ : Fin _) < ⟨j, hj⟩ from hij)

lemma sortedAt_eq {C : Finset ℝ} {m : ℕ} (h : C.card = m) {j : ℕ} (hj : j < m) :
    sortedAt C j = C.orderEmbOfFin h ⟨j, hj⟩ := by
  subst h; simp [sortedAt, hj]

lemma sortedAt_zero {C : Finset ℝ} (hC : C.Nonempty) : sortedAt C 0 = C.min' hC := by
  rw [sortedAt_eq rfl hC.card_pos, Finset.orderEmbOfFin_zero rfl hC.card_pos]

lemma sortedAt_last {C : Finset ℝ} (hC : C.Nonempty) :
    sortedAt C (C.card - 1) = C.max' hC := by
  rw [sortedAt_eq rfl (Nat.sub_lt hC.card_pos one_pos),
    Finset.orderEmbOfFin_last rfl hC.card_pos]

/-- **Images of finite families with the same equality pattern have the same size.** -/
lemma card_image_eq_of_eq_iff {κ : Type*} [Fintype κ] {g g' : κ → ℝ}
    (h : ∀ k k', g k = g k' ↔ g' k = g' k') :
    (Finset.univ.image g').card = (Finset.univ.image g).card := by
  classical
  have key : ∀ {g g' : κ → ℝ}, (∀ k k', g k = g k' ↔ g' k = g' k') →
      (Finset.univ.image g').card ≤ (Finset.univ.image g).card := fun {g g'} h => by
    refine Finset.card_le_card_of_surjOn
      (fun y => if hy : ∃ k, g k = y then g' hy.choose else 0) ?_
    rintro _ hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨g k, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    have hk : ∃ k', g k' = g k := ⟨k, rfl⟩
    simp only [hk, ↓reduceDIte]
    exact (h _ _).1 hk.choose_spec
  exact le_antisymm (key h) (key fun k k' => (h k k').symm)

/-- **Sorting is transported along a common order pattern**: if `g` and `g'` order their indices
the same way, the `j`-th element of the image of `g'` is `g' k` whenever the `j`-th element of
the image of `g` is `g k`. -/
lemma sortedAt_image_of_lt_iff {κ : Type*} [Fintype κ] {g g' : κ → ℝ}
    (h : ∀ k k', g k < g k' ↔ g' k < g' k') {j : ℕ} {k : κ}
    (hk : sortedAt (Finset.univ.image g) j = g k) (hj : j < (Finset.univ.image g).card) :
    sortedAt (Finset.univ.image g') j = g' k := by
  classical
  have heq : ∀ k k', g k = g k' ↔ g' k = g' k' := fun k k' => by
    rw [← not_iff_not, ← Ne, ← Ne, ne_iff_lt_or_gt, ne_iff_lt_or_gt, h, h]
  set s := Finset.univ.image g
  set m := s.card
  have hc : (Finset.univ.image g').card = m := card_image_eq_of_eq_iff heq
  have hsk : ∀ i : Fin m, ∃ k, g k = s.orderEmbOfFin rfl i := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem rfl i)
    exact ⟨k, hk⟩
  choose e he using hsk
  have hmono : StrictMono fun i => g' (e i) := fun i i' hii' => by
    refine (h _ _).1 ?_
    rw [he, he]
    exact (s.orderEmbOfFin rfl).strictMono hii'
  have hu := Finset.orderEmbOfFin_unique hc
    (f := fun i => g' (e i)) (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hmono
  rw [sortedAt_eq hc hj, ← hu]
  refine ((heq _ _).1 ?_)
  rw [he, ← hk, sortedAt_eq rfl hj]

universe u v

variable {B : Type u} [TopologicalSpace B]

omit [TopologicalSpace B] in
lemma card_eq_of_graphs {A : Set B} {C : B → Finset ℝ} {κ : Type*} [Fintype κ] {f : κ → B → ℝ}
    (hC : ∀ b ∈ A, C b = Finset.univ.image (f · b))
    (hag : ∀ k k', ∀ b ∈ A, ∀ b' ∈ A, f k b = f k' b → f k b' = f k' b') {b b' : B}
    (hb : b ∈ A) (hb' : b' ∈ A) : (C b).card = (C b').card := by
  rw [hC b hb, hC b' hb']
  exact (card_image_eq_of_eq_iff fun k k' => ⟨hag k k' b hb b' hb', hag k k' b' hb' b hb⟩).symm

/-- **Sorted cuts of continuous graphs are continuous**: if over `A` the finite sets `C b` are the
values at `b` of finitely many functions continuous on `A`, any two of which agree everywhere on
`A` once they agree at one point, then the `j`-th element of `C b` is continuous on `A`. Near a
point the order pattern of the functions is constant, so the `j`-th element is one of them. -/
theorem continuousOn_sortedAt_of_graphs {A : Set B} {C : B → Finset ℝ} {κ : Type*} [Fintype κ]
    {f : κ → B → ℝ} (hf : ∀ k, ContinuousOn (f k) A)
    (hC : ∀ b ∈ A, C b = Finset.univ.image (f · b))
    (hag : ∀ k k', ∀ b ∈ A, ∀ b' ∈ A, f k b = f k' b → f k b' = f k' b') (j : ℕ) :
    ContinuousOn (fun b => sortedAt (C b) j) A := by
  intro b₀ hb₀
  by_cases hj : j < (C b₀).card
  · have hmem : sortedAt (C b₀) j ∈ Finset.univ.image (f · b₀) := hC b₀ hb₀ ▸ sortedAt_mem hj
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
    have hk' : sortedAt (C b₀) j = f k b₀ := hk.symm
    have hpat : ∀ᶠ b in 𝓝[A] b₀, b ∈ A ∧ ∀ kk : κ × κ,
        (f kk.1 b₀ < f kk.2 b₀ ↔ f kk.1 b < f kk.2 b) := by
      refine eventually_mem_nhdsWithin.and (Filter.eventually_all.2 fun kk => ?_)
      rcases lt_trichotomy (f kk.1 b₀) (f kk.2 b₀) with hlt | heq | hgt
      · filter_upwards [Filter.Tendsto.eventually_lt (hf kk.1 b₀ hb₀) (hf kk.2 b₀ hb₀) hlt]
          with b hb
        exact iff_of_true hlt hb
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [heq, hag kk.1 kk.2 b₀ hb₀ b hb heq]
        exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · filter_upwards [Filter.Tendsto.eventually_lt (hf kk.2 b₀ hb₀) (hf kk.1 b₀ hb₀) hgt]
          with b hb
        exact iff_of_false (not_lt.2 hgt.le) (not_lt.2 hb.le)
    refine (hf k b₀ hb₀).congr_of_eventuallyEq ?_ hk'
    filter_upwards [hpat] with b ⟨hb, hpb⟩
    change sortedAt (C b) j = f k b
    rw [hC b hb]
    rw [hC b₀ hb₀] at hj hk'
    exact sortedAt_image_of_lt_iff (fun k k' => hpb (k, k')) hk' hj
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) continuousWithinAt_const ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have hj' : ¬ j < (C b).card := by rwa [card_eq_of_graphs hC hag hb hb₀]
      simp only [sortedAt, hj', ↓reduceDIte]
    · simp only [sortedAt, hj, ↓reduceDIte]

variable {R : Type v}

/-- **Data of a closed family of 1-meshes given by its cut sets** over `(B, ρ)`: framing bounds
`lo ≤ hi`, and finite cut sets `C b ⊆ [lo b, hi b]` containing both bounds, of constant size over
each stratum, whose sorted elements are continuous on each stratum. -/
structure ClosedCutData (ρ : B → R) where
  /-- The lower framing bound. -/
  lo : B → ℝ
  /-- The upper framing bound. -/
  hi : B → ℝ
  /-- The cut set of the fibre over a point. -/
  C : B → Finset ℝ
  lo_mem : ∀ b, lo b ∈ C b
  hi_mem : ∀ b, hi b ∈ C b
  mem_Icc : ∀ b, ∀ y ∈ C b, lo b ≤ y ∧ y ≤ hi b
  card_eq : ∀ b b', ρ b = ρ b' → (C b).card = (C b').card
  continuousOn_lo : ∀ r, ContinuousOn lo (ρ ⁻¹' {r})
  continuousOn_hi : ∀ r, ContinuousOn hi (ρ ⁻¹' {r})
  continuousOn_cut : ∀ r j, ContinuousOn (fun b => sortedAt (C b) j) (ρ ⁻¹' {r})

namespace ClosedCutData

variable {ρ : B → R} (D : ClosedCutData ρ)

open Classical in
/-- The number of cuts over a stratum. -/
def ncut (r : R) : ℕ := if h : ∃ b, ρ b = r then (D.C h.choose).card else 0

lemma ncut_eq (b : B) : D.ncut (ρ b) = (D.C b).card := by
  have h : ∃ b', ρ b' = ρ b := ⟨b, rfl⟩
  rw [ncut, dite_eq_left_of_eq_true (eq_true h)]
  exact D.card_eq _ _ h.choose_spec

/-- **The closed family of 1-meshes with cut sets `C`.** -/
def toFamily : MeshFamily ρ where
  lo := D.lo
  hi := D.hi
  loClosed _ := True
  hiClosed _ := True
  ncut := D.ncut
  cut _ j b := sortedAt (D.C b) j
  lo_le_hi b := (D.mem_Icc b _ (D.lo_mem b)).2
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt b _ _ hij hj := sortedAt_lt hij (by rwa [D.ncut_eq] at hj)
  cut_mem b _ hi := by
    rw [D.ncut_eq] at hi
    obtain ⟨h₁, h₂⟩ := D.mem_Icc b _ (sortedAt_mem hi)
    exact ⟨h₁.lt_or_eq.imp id fun h => ⟨trivial, h.symm⟩,
      h₂.lt_or_eq.imp id fun h => ⟨trivial, h⟩⟩
  lo_cut b _ := by
    rw [D.ncut_eq]
    refine ⟨Finset.card_pos.2 ⟨_, D.lo_mem b⟩, ?_⟩
    rw [sortedAt_zero ⟨_, D.lo_mem b⟩]
    exact le_antisymm (Finset.min'_le _ _ (D.lo_mem b))
      (Finset.le_min' _ _ _ fun y hy => (D.mem_Icc b y hy).1)
  hi_cut b _ := by
    rw [D.ncut_eq]
    refine ⟨Finset.card_pos.2 ⟨_, D.lo_mem b⟩, ?_⟩
    rw [sortedAt_last ⟨_, D.lo_mem b⟩]
    exact le_antisymm (Finset.max'_le _ _ _ fun y hy => (D.mem_Icc b y hy).2)
      (Finset.le_max' _ _ (D.hi_mem b))
  continuousOn_lo := D.continuousOn_lo
  continuousOn_hi := D.continuousOn_hi
  continuousOn_cut r j _ := D.continuousOn_cut r j

@[simp] lemma toFamily_lo : D.toFamily.lo = D.lo := rfl

@[simp] lemma toFamily_hi : D.toFamily.hi = D.hi := rfl

/-- The cut set of the fibre over `b` is `C b`. -/
theorem cutSet_toFamily (b : B) : D.toFamily.cutSet b = D.C b := by
  ext y
  rw [MeshFamily.mem_cutSet]
  change (∃ i < D.ncut (ρ b), sortedAt (D.C b) i = y) ↔ _
  rw [D.ncut_eq]
  refine ⟨fun ⟨i, hi, hy⟩ => hy ▸ sortedAt_mem hi, fun hy => ?_⟩
  have : y ∈ Set.range ((D.C b).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨i, rfl⟩ := this
  exact ⟨i, i.2, by rw [sortedAt_eq rfl i.2]⟩

/-- The fibres are the closed intervals `[lo b, hi b]`. -/
lemma mem_supp_toFamily {b : B} {y : ℝ} : y ∈ D.toFamily.supp b ↔ D.lo b ≤ y ∧ y ≤ D.hi b :=
  ⟨fun h => ⟨D.toFamily.lo_le_of_mem h, D.toFamily.le_hi_of_mem h⟩, fun h =>
    ⟨h.1.lt_or_eq.imp id fun h => ⟨trivial, h.symm⟩, h.2.lt_or_eq.imp id fun h => ⟨trivial, h⟩⟩⟩

end ClosedCutData

/-! ### The cuts of a stage refined by images of pieces -/

universe w

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}

/-- **The image cuts over `b`**: the heights over `b` of the images of the cuts of the pieces
`c i : F i → F'`. -/
def imgCuts (c : ∀ i, Hom (F i) F' (β i)) (b : B') : Set ℝ :=
  {y | ∃ i, ∃ p : (F i).total, (F i).IsSing ((F i).tot p) ∧ ((c i).toFun p).1 = (b, y)}

/-- Two points of one singular sheet over one base point are equal. -/
lemma eq_of_isSing {X : Type*} [TopologicalSpace X] {I : Type*} {τ : X → I} {G : MeshFamily τ} {p p' : G.total}
    (hs : G.IsSing (G.tot p)) (ht : G.tot p = G.tot p') (hb : p.1.1 = p'.1.1) : p = p' := by
  obtain ⟨m, -, hm⟩ := hs
  have h₁ := (G.tot_eq_sing_iff (p := p)).1 (Prod.ext rfl hm)
  have h₂ := (G.tot_eq_sing_iff (p := p')).1 (by rw [← ht]; exact Prod.ext rfl hm)
  exact Subtype.ext (Prod.ext hb (by rw [h₁.2.2, h₂.2.2, hb]))

variable (c : ∀ i, Hom (F i) F' (β i))

/-- **An image of a singular sheet meets each fibre at most once.** -/
lemma Hom.eq_of_isSing (hβ : ∀ i, Function.Injective (β i).toFun) {i : ι} {p p' : (F i).total}
    (hs : (F i).IsSing ((F i).tot p)) (ht : (F i).tot p = (F i).tot p')
    (hb : ((c i).toFun p).1.1 = ((c i).toFun p').1.1) : (c i).toFun p = (c i).toFun p' := by
  rw [(c i).fst, (c i).fst] at hb
  rw [MeshFamily.eq_of_isSing hs ht (hβ i hb)]

theorem finite_imgCuts [Finite ι] (hβ : ∀ i, Function.Injective (β i).toFun) (b : B') :
    (imgCuts c b).Finite := by
  have hsub : imgCuts c b ⊆ ⋃ i, (fun p : (F i).total => ((c i).toFun p).1.2) ''
      {p | (F i).IsSing ((F i).tot p) ∧ (β i).toFun p.1.1 = b} := by
    rintro y ⟨i, p, hp, hpy⟩
    refine mem_iUnion.2 ⟨i, p, ⟨hp, ?_⟩, congrArg Prod.snd hpy⟩
    rw [← (c i).fst, hpy]
  refine (finite_iUnion fun i => Set.Finite.image _ ?_).subset hsub
  refine Set.Finite.of_finite_image (f := fun p : (F i).total => p.1) ?_
    Subtype.val_injective.injOn
  refine ((Set.Subsingleton.finite (s := (β i).toFun ⁻¹' {b})
    fun v hv v' hv' => hβ i (hv.trans hv'.symm)).biUnion fun v _ =>
      (Set.finite_singleton v).prod ((F i).cutSet v).finite_toSet).subset ?_
  rintro _ ⟨p, ⟨hs, hb⟩, rfl⟩
  exact mem_iUnion₂.2 ⟨p.1.1, hb, rfl, Finset.mem_coe.2 ((F i).isSing_tot_iff p |>.1 hs)⟩

/-- **Images of non-cut points lie strictly inside the fibre**: a levelwise injective map of a
closed family sends a point that is not a cut strictly between the framing bounds of the target,
since the images of the bottom and top cut of its fibre lie below and above it. -/
theorem Hom.lt_of_not_isSing {i : ι} (hFi : (F i).IsClosedBundle)
    (hc : Function.Injective (c i).toFun) {p : (F i).total} (hs : ¬ (F i).IsSing ((F i).tot p)) :
    F'.lo ((c i).toFun p).1.1 < ((c i).toFun p).1.2 ∧
      ((c i).toFun p).1.2 < F'.hi ((c i).toFun p).1.1 := by
  set v := p.1.1
  have hcut : ∀ y ∈ (F i).cutSet v, y ≠ p.1.2 := fun y hy he =>
    hs (((F i).isSing_tot_iff p).2 (he ▸ hy))
  have hfst : ∀ q : (F i).total, q.1.1 = v → ((c i).toFun q).1.1 = ((c i).toFun p).1.1 :=
    fun q hq => by rw [(c i).fst, (c i).fst, hq]
  have hne : ∀ q : (F i).total, q.1.1 = v → q.1.2 ≠ p.1.2 →
      ((c i).toFun q).1.2 ≠ ((c i).toFun p).1.2 := fun q hq hqp h =>
    hqp (congrArg (fun z : (F i).total => z.1.2)
      (hc (Subtype.ext (Prod.ext (hfst q hq) h))))
  obtain ⟨hl₀, hl⟩ := (F i).lo_cut v (hFi.2 v).1
  obtain ⟨hh₀, hh⟩ := (F i).hi_cut v (hFi.2 v).2
  let ql : (F i).total := ⟨(v, (F i).lo v), lo_mem_supp hFi.2 v⟩
  let qh : (F i).total := ⟨(v, (F i).hi v), hi_mem_supp hFi.2 v⟩
  have hlc : (F i).lo v ≠ p.1.2 := hcut _ ((F i).mem_cutSet.2 ⟨0, hl₀, hl⟩)
  have hhc : (F i).hi v ≠ p.1.2 := hcut _ ((F i).mem_cutSet.2 ⟨_, Nat.sub_lt hh₀ one_pos, hh⟩)
  have h₁ := (c i).mono ql p rfl ((F i).lo_le_of_mem p.2)
  have h₂ := (c i).mono p qh rfl ((F i).le_hi_of_mem p.2)
  have hl' := F'.lo_le_of_mem ((c i).toFun ql).2
  have hh' := F'.le_hi_of_mem ((c i).toFun qh).2
  rw [hfst ql rfl] at hl'
  rw [hfst qh rfl] at hh'
  exact ⟨hl'.trans_lt (lt_of_le_of_ne h₁ (hne ql rfl hlc)),
    (lt_of_le_of_ne h₂ (hne qh rfl hhc).symm).trans_le hh'⟩

theorem lo_hi_mem_imgCuts (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
    (hc : ∀ i, Function.Injective (c i).toFun) (hcov : ∀ z : F'.total, ∃ i p, (c i).toFun p = z)
    (b : B') : F'.lo b ∈ imgCuts c b ∧ F'.hi b ∈ imgCuts c b := by
  obtain ⟨i, p, hp⟩ := hcov ⟨(b, F'.lo b), lo_mem_supp hF'.2 b⟩
  obtain ⟨j, q, hq⟩ := hcov ⟨(b, F'.hi b), hi_mem_supp hF'.2 b⟩
  refine ⟨⟨i, p, by_contra fun hs => ?_, congrArg Subtype.val hp⟩,
    ⟨j, q, by_contra fun hs => ?_, congrArg Subtype.val hq⟩⟩
  · have := (Hom.lt_of_not_isSing c (hF i) (hc i) hs).1
    rw [hp] at this
    exact lt_irrefl _ this
  · have := (Hom.lt_of_not_isSing c (hF j) (hc j) hs).2
    rw [hq] at this
    exact lt_irrefl _ this

theorem mem_Icc_of_mem_imgCuts {b : B'} {y : ℝ} (hy : y ∈ imgCuts c b) :
    F'.lo b ≤ y ∧ y ≤ F'.hi b := by
  obtain ⟨i, p, -, hp⟩ := hy
  have h := ((c i).toFun p).2
  change ((c i).toFun p).1.2 ∈ F'.supp ((c i).toFun p).1.1 at h
  rw [hp] at h
  exact ⟨F'.lo_le_of_mem h, F'.le_hi_of_mem h⟩

/-- **The image cuts over a refined stratum are continuous graphs.** Let `ρ` be a stratification
of the base of `F'` such that the `ρ`-stratum of a point `β i v` lies in the image of the stratum
of `v`, and let the images of the total strata of the pieces partition the total space of `F'`.
Then over the `ρ`-stratum `A` of `b₀` the image cuts are the values of finitely many functions
continuous on `A` (one for each image cut over `b₀`: follow its image stratum), any two of which
agree everywhere on `A` once they agree at one point; each of them follows the images of the
points of one sheet of a piece. -/
theorem exists_graphs_imgCuts [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B']
    (hβ : ∀ i, Function.Injective (β i).toFun) {R : Type*} (ρ : B' → R)
    (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
    (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) (b₀ : B') :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → B' → ℝ), (∀ k, ContinuousOn (g k) (ρ ⁻¹' {ρ b₀})) ∧
      (∀ b ∈ ρ ⁻¹' {ρ b₀}, (finite_imgCuts c hβ b).toFinset = Finset.univ.image (g · b)) ∧
      (∀ k k', ∀ b ∈ ρ ⁻¹' {ρ b₀}, ∀ b' ∈ ρ ⁻¹' {ρ b₀}, g k b = g k' b → g k b' = g k' b') ∧
      ∀ k, ∀ b ∈ ρ ⁻¹' {ρ b₀}, ∀ b' ∈ ρ ⁻¹' {ρ b₀}, ∀ i (x x' : (F i).total),
        (F i).tot x' = (F i).tot x → ((c i).toFun x).1 = (b, g k b) →
          ((c i).toFun x').1.1 = b' → ((c i).toFun x').1.2 = g k b' := by
  classical
  set A := ρ ⁻¹' {ρ b₀}
  have hex : ∀ i (p : (F i).total), ((c i).toFun p).1.1 = b₀ → ∀ b ∈ A,
      ∃ q : (F i).total, ((c i).toFun q).1.1 = b ∧ (F i).tot q = (F i).tot p := by
    intro i p hp b hb
    have : ρ b = ρ ((β i).toFun p.1.1) := by rw [← (c i).fst, hp]; exact hb
    obtain ⟨v', hv', hbv'⟩ := hρ i p.1.1 b this
    obtain ⟨q, hq, hqt⟩ := (F i).exists_tot_eq p (b := v') hv'
    exact ⟨q, by rw [(c i).fst, hq, hbv'], hqt⟩
  have hy : ∀ y : {y // y ∈ (finite_imgCuts c hβ b₀).toFinset}, ∃ i, ∃ p : (F i).total,
      (F i).IsSing ((F i).tot p) ∧ ((c i).toFun p).1 = (b₀, y.1) := fun y =>
    (finite_imgCuts c hβ b₀).mem_toFinset.1 y.2
  choose I P hPs hPb using hy
  have hP₀ : ∀ y, ((c (I y)).toFun (P y)).1.1 = b₀ := fun y => congrArg Prod.fst (hPb y)
  let g : {y // y ∈ (finite_imgCuts c hβ b₀).toFinset} → B' → ℝ := fun y b =>
    if h : ∃ q : (F (I y)).total, ((c (I y)).toFun q).1.1 = b ∧ (F (I y)).tot q = (F (I y)).tot (P y)
    then ((c (I y)).toFun h.choose).1.2 else 0
  have hval : ∀ y (q : (F (I y)).total), (F (I y)).tot q = (F (I y)).tot (P y) →
      g y ((c (I y)).toFun q).1.1 = ((c (I y)).toFun q).1.2 := by
    intro y q hq
    have h : ∃ q' : (F (I y)).total, ((c (I y)).toFun q').1.1 = ((c (I y)).toFun q).1.1 ∧
        (F (I y)).tot q' = (F (I y)).tot (P y) := ⟨q, rfl, hq⟩
    simp only [g, h, ↓reduceDIte]
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    rw [Hom.eq_of_isSing c hβ (by rw [h₂]; exact hPs y) (h₂.trans hq.symm) h₁]
  refine ⟨_, inferInstance, g, fun y => ?_, fun b hb => ?_, fun y y' b hb b' hb' hbb => ?_,
    fun y b hb b' hb' i x x' hxx' hx hx'b => ?_⟩
  · -- continuity: follow the cut through the inverse of the closed embedding `β i`
    obtain ⟨m, hm, hm2⟩ := hPs y
    set i := I y
    set s := ((F i).tot (P y)).1
    have emb := (β i).continuous.isClosedEmbedding (hβ i)
    let H := emb.isEmbedding.toHomeomorph
    have hrange : ∀ b ∈ A, b ∈ range (β i).toFun := fun b hb => by
      obtain ⟨q, hq, -⟩ := hex i (P y) (hP₀ y) b hb
      exact ⟨q.1.1, by rw [← (c i).fst, hq]⟩
    let v : A → B i := fun a => H.symm ⟨a.1, hrange a.1 a.2⟩
    have hβv : ∀ a, (β i).toFun (v a) = a.1 := fun a =>
      congrArg Subtype.val (H.apply_symm_apply ⟨a.1, hrange a.1 a.2⟩)
    have hσv : ∀ a, σ i (v a) = s := fun a => by
      obtain ⟨q, hq, hqt⟩ := hex i (P y) (hP₀ y) a.1 a.2
      have : v a = q.1.1 := hβ i (by rw [hβv, ← (c i).fst, hq])
      rw [this]
      exact congrArg Prod.fst hqt
    have hcv : Continuous v :=
      H.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
    let pt : A → (F i).total := fun a => ⟨(v a, (F i).cut s m (v a)), by
      have h := (F i).cut_mem (v a) (i := m) (by rw [hσv]; exact hm)
      rw [hσv] at h
      show (F i).cut s m (v a) ∈ (F i).supp (v a)
      simp only [MeshFamily.supp, Set.mem_ofPred_eq, hσv]
      exact h⟩
    have hpt : Continuous pt := (hcv.prodMk (((F i).continuousOn_cut s m hm).comp_continuous hcv
      fun a => hσv a)).subtype_mk _
    have hpts : ∀ a, (F i).tot (pt a) = (F i).tot (P y) := fun a =>
      ((F i).tot_eq_sing_iff.2 ⟨hσv a, hm, rfl⟩).trans (Prod.ext rfl hm2.symm)
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict (g y) = fun a => ((c i).toFun (pt a)).1.2 := by
      funext a
      have h := hval y (pt a) (hpts a)
      have h' : ((c i).toFun (pt a)).1.1 = a.1 := by rw [(c i).fst]; exact hβv a
      rw [h'] at h
      exact h
    rw [this]
    exact continuous_snd.comp (continuous_subtypeVal.comp ((c i).continuous.comp hpt))
  · ext z
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨j, q, hqs, hqz⟩
      have hqb : ((c j).toFun q).1.1 = b := congrArg Prod.fst hqz
      have : ρ b₀ = ρ ((β j).toFun q.1.1) := by rw [← (c j).fst, hqb]; exact hb.symm
      obtain ⟨v'', hv'', hbv''⟩ := hρ j q.1.1 b₀ this
      obtain ⟨q'', hq'', hq''t⟩ := (F j).exists_tot_eq q (b := v'') hv''
      have hq''b : ((c j).toFun q'').1.1 = b₀ := by rw [(c j).fst, hq'', hbv'']
      have hmem : ((c j).toFun q'').1.2 ∈ (finite_imgCuts c hβ b₀).toFinset :=
        (finite_imgCuts c hβ b₀).mem_toFinset.2
          ⟨j, q'', by rw [hq''t]; exact hqs, Prod.ext hq''b rfl⟩
      set y : {y // y ∈ (finite_imgCuts c hβ b₀).toFinset} := ⟨_, hmem⟩
      refine ⟨y, Finset.mem_univ _, ?_⟩
      have hPq : (c (I y)).toFun (P y) = (c j).toFun q'' :=
        Subtype.ext ((hPb y).trans (Prod.ext hq''b.symm rfl))
      obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
      obtain ⟨x₂, hx₂t, hx₂⟩ := hT.2 (I y) j (P y) q'' hPq q₁ hq₁t
      beta_reduce at hx₂t hx₂
      have hx₂q : (c j).toFun x₂ = (c j).toFun q :=
        Hom.eq_of_isSing c hβ (by rw [hx₂t, hq''t]; exact hqs) (hx₂t.trans hq''t)
          (by rw [← hx₂, hq₁, hqb])
      have h := hval y q₁ hq₁t
      rw [hq₁] at h
      rw [h, hx₂, hx₂q]
      exact congrArg Prod.snd hqz
    · rintro ⟨y, -, rfl⟩
      obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
      have h := hval y q₁ hq₁t
      rw [hq₁] at h
      exact ⟨I y, q₁, by rw [hq₁t]; exact hPs y, Prod.ext hq₁ h.symm⟩
  · obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
    obtain ⟨q₂, hq₂, hq₂t⟩ := hex (I y') (P y') (hP₀ y') b hb
    obtain ⟨q₁', hq₁', hq₁'t⟩ := hex (I y) (P y) (hP₀ y) b' hb'
    have h₁ := hval y q₁ hq₁t
    have h₂ := hval y' q₂ hq₂t
    rw [hq₁] at h₁
    rw [hq₂] at h₂
    have h₁₂ : (c (I y)).toFun q₁ = (c (I y')).toFun q₂ :=
      Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) (h₁.symm.trans (hbb.trans h₂)))
    obtain ⟨x, hxt, hx⟩ := hT.2 (I y) (I y') q₁ q₂ h₁₂ q₁' (hq₁'t.trans hq₁t.symm)
    beta_reduce at hxt hx
    have h₃ := hval y q₁' hq₁'t
    have h₄ := hval y' x (hxt.trans hq₂t)
    rw [hq₁'] at h₃
    rw [← hx, hq₁'] at h₄
    rw [h₃, h₄, hx]
  · obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
    have h₁ := hval y q₁ hq₁t
    rw [hq₁] at h₁
    have hxq : (c i).toFun x = (c (I y)).toFun q₁ :=
      Subtype.ext (Prod.ext ((congrArg Prod.fst hx).trans hq₁.symm)
        ((congrArg Prod.snd hx).trans h₁))
    obtain ⟨w, hwt, hw⟩ := hT.2 i (I y) x q₁ hxq x' hxx'
    beta_reduce at hwt hw
    have h₂ := hval y w (hwt.trans hq₁t)
    rw [← hw, hx'b] at h₂
    rw [h₂, hw]

variable [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type*} {ρ : B' → R}

/-- **The refined cut data of a stage** (step L2 of DD's outline for Lemma 4.133): the closed
family over `(B', ρ)` with the framing bounds of `F'` and with the image cuts of the pieces
`c i : F i → F'` as cuts. Over each `ρ`-stratum the image cuts are continuous graphs
(`exists_graphs_imgCuts`), so their number is constant and their sorted values are continuous. -/
def refineData (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
    (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
    (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
    (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) : ClosedCutData ρ where
  lo := F'.lo
  hi := F'.hi
  C b := (finite_imgCuts c hβ b).toFinset
  lo_mem b := (Set.Finite.mem_toFinset _).2 (lo_hi_mem_imgCuts c hF' hF hc hT.1 b).1
  hi_mem b := (Set.Finite.mem_toFinset _).2 (lo_hi_mem_imgCuts c hF' hF hc hT.1 b).2
  mem_Icc b _ hy := mem_Icc_of_mem_imgCuts c ((Set.Finite.mem_toFinset _).1 hy)
  card_eq b b' h := by
    obtain ⟨κ, _, g, -, hC, hag, -⟩ := exists_graphs_imgCuts c hβ ρ hρ hT b
    exact card_eq_of_graphs hC hag rfl h.symm
  continuousOn_lo _ := hF'.1.continuous_lo.continuousOn
  continuousOn_hi _ := hF'.1.continuous_hi.continuousOn
  continuousOn_cut r j := by
    by_cases h : ∃ b₀, ρ b₀ = r
    · obtain ⟨b₀, rfl⟩ := h
      obtain ⟨κ, _, g, hg, hC, hag, -⟩ := exists_graphs_imgCuts c hβ ρ hρ hT b₀
      exact continuousOn_sortedAt_of_graphs hg hC hag j
    · have : ρ ⁻¹' {r} = ∅ := eq_empty_of_forall_notMem fun b hb => h ⟨b, hb⟩
      rw [this]
      exact continuousOn_empty _

variable (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))

/-- The refined stage has the same total space as `F'`. -/
theorem total_refineData : (refineData c hF' hF hβ hc hρ hT).toFamily.total = F'.total := by
  ext q
  exact (ClosedCutData.mem_supp_toFamily _).trans (mem_supp_iff_of_closed hF'.2).symm

/-- The cuts of the refined stage over `b` are the image cuts over `b`. -/
theorem cutSet_refineData (b : B') :
    ((refineData c hF' hF hβ hc hρ hT).toFamily.cutSet b : Set ℝ) = imgCuts c b := by
  rw [ClosedCutData.cutSet_toFamily]
  exact Set.Finite.coe_toFinset _

end MeshFamily

/-! ### The strata of the refined stage -/


section Pattern

variable {B : Type u} [TopologicalSpace B]

/-- **On a preconnected set, two continuous functions that never cross keep their order.** -/
lemma lt_iff_lt_of_isPreconnected {A : Set B} (hA : IsPreconnected A) {f g : B → ℝ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (hag : ∀ b ∈ A, ∀ b' ∈ A, f b = g b → f b' = g b') {b b' : B} (hb : b ∈ A) (hb' : b' ∈ A) :
    f b < g b ↔ f b' < g b' := by
  have key : ∀ {b b'}, b ∈ A → b' ∈ A → f b < g b → f b' < g b' := fun {b b'} hb hb' hlt => by
    by_contra hge
    rcases (not_lt.1 hge).lt_or_eq with hgt | heq
    · have hsub := hA.intermediate_value hb' hb (hg.sub hf)
      have h0 : (0 : ℝ) ∈ Icc ((g - f) b') ((g - f) b) :=
        ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩
      obtain ⟨c, hc, hc0⟩ := hsub h0
      simp only [Pi.sub_apply] at hc0
      have := hag c hc b hb (by linarith)
      linarith
    · have := hag b' hb' b hb heq.symm
      linarith
  exact ⟨key hb hb', key hb' hb⟩

variable {C : B → Finset ℝ} {κ : Type*} [Fintype κ] {f : κ → B → ℝ}

/-- **Ranks of continuous graphs are constant on a preconnected set.** -/
lemma sortedAt_eq_of_isPreconnected {A : Set B} (hA : IsPreconnected A)
    (hf : ∀ k, ContinuousOn (f k) A) (hC : ∀ b ∈ A, C b = Finset.univ.image (f · b))
    (hag : ∀ k k', ∀ b ∈ A, ∀ b' ∈ A, f k b = f k' b → f k b' = f k' b') {b b' : B}
    (hb : b ∈ A) (hb' : b' ∈ A) {j : ℕ} {k : κ} (hj : j < (C b).card)
    (hk : sortedAt (C b) j = f k b) : sortedAt (C b') j = f k b' := by
  rw [hC b hb] at hj hk
  rw [hC b' hb']
  exact sortedAt_image_of_lt_iff (fun k₁ k₂ => lt_iff_lt_of_isPreconnected hA (hf k₁) (hf k₂)
    (hag k₁ k₂) hb hb') hk hj

end Pattern

/-- Each element of a finite set of reals is sorted at its place. -/
lemma exists_sortedAt_eq {C : Finset ℝ} {y : ℝ} (hy : y ∈ C) : ∃ j < C.card, sortedAt C j = y := by
  have : y ∈ Set.range (C.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨i, rfl⟩ := this
  exact ⟨i, i.2, by rw [sortedAt_eq rfl i.2]⟩

/-- The next sorted element is the least one above. -/
lemma sortedAt_succ_le {C : Finset ℝ} {j : ℕ} {y : ℝ} (hy : y ∈ C) (hj : j < C.card)
    (hjy : sortedAt C j < y) :
    j + 1 < C.card ∧ sortedAt C (j + 1) ≤ y := by
  obtain ⟨k, hk, rfl⟩ := exists_sortedAt_eq hy
  have hjk : j < k := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | rfl
    · exact lt_asymm hjy (sortedAt_lt h hj)
    · exact lt_irrefl _ hjy
  refine ⟨by omega, ?_⟩
  rcases (show j + 1 ≤ k by omega).lt_or_eq with h | h
  · exact (sortedAt_lt h hk).le
  · rw [h]

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {G : MeshFamily σ}

/-- In a closed fibre a point of even height `2 (j + 1)` lies strictly between the cuts `j` and
`j + 1`. -/
lemma between_of_height_eq (hcl : ∀ b, G.loClosed (σ b) ∧ G.hiClosed (σ b)) {b : B} {y : ℝ}
    (hy : y ∈ G.supp b) {j : ℕ} (h : G.height b y = 2 * (j + 1)) :
    j + 1 < G.ncut (σ b) ∧ G.cut (σ b) j b < y ∧ y < G.cut (σ b) (j + 1) b := by
  have hnc : y ∉ G.cutSet b := fun hc => by
    obtain ⟨k, hk, rfl⟩ := G.mem_cutSet.1 hc
    rw [(G.height_eq_odd_iff (i := k)).2 ⟨hk, rfl⟩] at h
    omega
  rw [G.height_even_of_notMem hnc] at h
  have hbel : G.below b y = j + 1 := by omega
  obtain ⟨hh₀, hh⟩ := G.hi_cut b (hcl b).2
  have hlt : ¬ G.cut (σ b) (G.ncut (σ b) - 1) b < y := by
    rw [hh]; exact not_lt.2 (G.le_hi_of_mem hy)
  rw [G.cut_lt_iff_below (Nat.sub_lt hh₀ one_pos)] at hlt
  have hj : j + 1 < G.ncut (σ b) := by omega
  refine ⟨hj, (G.cut_lt_iff_below (by omega)).2 (by omega), ?_⟩
  have h₂ := (G.cut_lt_iff_below (y := y) hj).not.2 (by omega)
  rcases (not_lt.1 h₂).lt_or_eq with h₂ | h₂
  · exact h₂
  · exact absurd (G.mem_cutSet.2 ⟨j + 1, hj, h₂.symm⟩) hnc

/-- **A non-cut sheet meets each fibre in more than one point.** -/
lemma exists_ne_tot_eq (hcl : ∀ b, G.loClosed (σ b) ∧ G.hiClosed (σ b)) {x : G.total}
    (hs : ¬ G.IsSing (G.tot x)) : ∃ x₂ : G.total, x₂.1.1 = x.1.1 ∧ G.tot x₂ = G.tot x ∧ x₂ ≠ x := by
  set b := x.1.1
  have hnc : x.1.2 ∉ G.cutSet b := fun h => hs ((G.isSing_tot_iff x).2 h)
  have hmin := minH_le_height (F := G) x.2
  rw [minH, ite_eq_left (hcl b).1] at hmin
  rw [G.height_even_of_notMem hnc] at hmin
  obtain ⟨j, hj⟩ : ∃ j, G.below b x.1.2 = j + 1 := ⟨G.below b x.1.2 - 1, by omega⟩
  have hh : G.height b x.1.2 = 2 * (j + 1) := by rw [G.height_even_of_notMem hnc, hj]
  obtain ⟨hjn, h₁, h₂⟩ := between_of_height_eq hcl x.2 hh
  set y₂ := (x.1.2 + G.cut (σ b) (j + 1) b) / 2
  have hy₂ : y₂ ∈ G.supp b := by
    rw [mem_supp_iff_of_closed hcl]
    exact ⟨(G.lo_le_of_mem x.2).trans (by simp only [y₂]; linarith),
      (show y₂ ≤ G.cut (σ b) (j + 1) b by simp only [y₂]; linarith).trans
        (G.le_hi_of_mem (G.cut_mem b hjn))⟩
  refine ⟨⟨(b, y₂), hy₂⟩, rfl, Prod.ext rfl ?_, fun h => ?_⟩
  · change G.height b y₂ = G.height b x.1.2
    rw [hh, height_eq_of_between hjn.le (fun j' hj' => by
      obtain rfl : j' = j := by omega
      exact h₁.trans (by simp only [y₂]; linarith)) (fun _ => by simp only [y₂]; linarith)]
  · have := congrArg (fun z : G.total => z.1.2) h
    simp only [y₂] at this
    linarith

/-- **Intermediate values along a fibre**: a map of 1-mesh families takes every height between
the images of two points of one fibre on the segment between them. -/
lemma Hom.exists_eq_of_le {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    {H : MeshFamily σ'} {f : StratMap σ σ'} (d : Hom G H f) {a a' : G.total}
    (hb : a.1.1 = a'.1.1) (haa : a.1.2 ≤ a'.1.2) {z : ℝ} (h₁ : (d.toFun a).1.2 ≤ z)
    (h₂ : z ≤ (d.toFun a').1.2) :
    ∃ u : G.total, u.1.1 = a.1.1 ∧ a.1.2 ≤ u.1.2 ∧ u.1.2 ≤ a'.1.2 ∧ (d.toFun u).1.2 = z := by
  have ha' : a'.1.2 ∈ G.supp a.1.1 := by rw [hb]; exact a'.2
  let seg : Icc a.1.2 a'.1.2 → G.total := fun t =>
    ⟨(a.1.1, t.1), (G.fib a.1.1).ordConnected.out a.2 ha' t.2⟩
  have hseg : Continuous seg :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have : PreconnectedSpace (Icc a.1.2 a'.1.2) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hφ : Continuous fun t => (d.toFun (seg t)).1.2 :=
    continuous_snd.comp (continuous_subtypeVal.comp (d.continuous.comp hseg))
  have e₁ : seg ⟨a.1.2, le_rfl, haa⟩ = a := Subtype.ext (Prod.ext rfl rfl)
  have e₂ : seg ⟨a'.1.2, haa, le_rfl⟩ = a' := Subtype.ext (Prod.ext hb rfl)
  obtain ⟨t, ht⟩ := intermediate_value_univ (⟨a.1.2, le_rfl, haa⟩ : Icc a.1.2 a'.1.2)
    ⟨a'.1.2, haa, le_rfl⟩ hφ ⟨by simp only [e₁]; exact h₁, by simp only [e₂]; exact h₂⟩
  exact ⟨seg t, rfl, t.2.1, t.2.2, ht⟩

end MeshFamily

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- The `m`-th cut point of the fibre through `p`. -/
def cutPoint (G : MeshFamily σ) (p : G.total) (m : ℕ) (hm : m < G.ncut (σ p.1.1)) : G.total :=
  ⟨(p.1.1, G.cut (σ p.1.1) m p.1.1), G.cut_mem _ hm⟩

lemma tot_cutPoint (G : MeshFamily σ) (p : G.total) {m : ℕ} (hm : m < G.ncut (σ p.1.1)) :
    G.tot (G.cutPoint p m hm) = (σ p.1.1, 2 * m + 1) :=
  G.tot_eq_sing_iff.2 ⟨rfl, hm, rfl⟩

lemma isSing_tot_cutPoint (G : MeshFamily σ) (p : G.total) {m : ℕ} (hm : m < G.ncut (σ p.1.1)) :
    G.IsSing (G.tot (G.cutPoint p m hm)) := by
  rw [tot_cutPoint]; exact ⟨m, hm, rfl⟩

/-- A point of a closed family that is not a cut has an even height `2 (m + 1)`. -/
lemma exists_height_eq_of_not_isSing {G : MeshFamily σ}
    (hcl : ∀ b, G.loClosed (σ b) ∧ G.hiClosed (σ b)) {x : G.total}
    (hs : ¬ G.IsSing (G.tot x)) : ∃ m, G.height x.1.1 x.1.2 = 2 * (m + 1) := by
  have hnc : x.1.2 ∉ G.cutSet x.1.1 := fun h => hs ((G.isSing_tot_iff x).2 h)
  have hmin := minH_le_height (F := G) x.2
  rw [minH, ite_eq_left (hcl _).1, G.height_even_of_notMem hnc] at hmin
  exact ⟨G.below x.1.1 x.1.2 - 1, by rw [G.height_even_of_notMem hnc]; omega⟩

end MeshFamily

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))

/-- **Images of non-cut points are not image cuts**: otherwise the image of the non-cut sheet,
which meets the fibre in more than one point, would be the image of a cut sheet, which meets it
once. -/
theorem notMem_imgCuts_of_not_isSing (hF : ∀ i, (F i).IsClosedBundle)
    (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
    (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) {i : ι}
    {x : (F i).total} (hs : ¬ (F i).IsSing ((F i).tot x)) :
    ((c i).toFun x).1.2 ∉ imgCuts c ((c i).toFun x).1.1 := by
  rintro ⟨j, w, hws, hw⟩
  have hxw : (c i).toFun x = (c j).toFun w := Subtype.ext (hw.trans rfl).symm
  obtain ⟨x₂, hx₂b, hx₂t, hx₂ne⟩ := exists_ne_tot_eq (hF i).2 hs
  obtain ⟨w₂, hw₂t, hw₂⟩ := hT.2 i j x w hxw x₂ hx₂t
  beta_reduce at hw₂t hw₂
  have hww : (c j).toFun w₂ = (c j).toFun w :=
    Hom.eq_of_isSing c hβ (by rw [hw₂t]; exact hws) hw₂t (by
      rw [← hw₂, ← hxw, (c i).fst, (c i).fst, hx₂b])
  exact hx₂ne (hc i (hw₂.trans (hww.trans hxw.symm)))

/-- **No image cut lies strictly between the images of two consecutive cuts of a piece**: by
intermediate values it would be the image of a non-cut point. -/
theorem not_between_imgCuts (hF : ∀ i, (F i).IsClosedBundle)
    (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
    (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) {i : ι}
    (p : (F i).total) {m : ℕ} (hm : m + 1 < (F i).ncut (σ i p.1.1)) {z : ℝ}
    (hz : z ∈ imgCuts c ((c i).toFun p).1.1)
    (h₁ : ((c i).toFun ((F i).cutPoint p m (by omega))).1.2 < z)
    (h₂ : z < ((c i).toFun ((F i).cutPoint p (m + 1) hm)).1.2) : False := by
  set a := (F i).cutPoint p m (by omega)
  set a' := (F i).cutPoint p (m + 1) hm
  have hcl : (F i).cut (σ i p.1.1) m p.1.1 < (F i).cut (σ i p.1.1) (m + 1) p.1.1 :=
    (F i).cut_lt _ (Nat.lt_succ_self m) hm
  obtain ⟨u, hub, hu₁, hu₂, huz⟩ := Hom.exists_eq_of_le (c i) (a := a) (a' := a') rfl hcl.le
    h₁.le h₂.le
  have hne : ∀ q : (F i).total, q.1.1 = p.1.1 → ((c i).toFun q).1.2 ≠ z → u.1.2 ≠ q.1.2 :=
    fun q hq hqz he => by
      have hq' : u = q := Subtype.ext (Prod.ext (hub.trans hq.symm) he)
      rw [hq'] at huz
      exact hqz huz
  have hu₁' := lt_of_le_of_ne hu₁ (hne a rfl h₁.ne).symm
  have hu₂' := lt_of_le_of_ne hu₂ (hne a' rfl h₂.ne')
  have hub' : u.1.1 = p.1.1 := hub
  have hh : (F i).height u.1.1 u.1.2 = 2 * (m + 1) := by
    have hσ : σ i u.1.1 = σ i p.1.1 := by rw [hub']
    refine height_eq_of_between (by rw [hσ]; exact hm.le) (fun j hj => ?_) (fun _ => ?_)
    · obtain rfl : j = m := by omega
      rw [hσ, hub']; exact hu₁'
    · rw [hσ, hub']; exact hu₂'
  have hs : ¬ (F i).IsSing ((F i).tot u) := by
    rintro ⟨k, -, hk⟩
    change (F i).height u.1.1 u.1.2 = 2 * k + 1 at hk
    omega
  refine notMem_imgCuts_of_not_isSing c hF hβ hc hT hs ?_
  rw [huz, (c i).fst, hub', ← (c i).fst]
  exact hz

lemma fst_cutPoint {i : ι} (p : (F i).total) {m : ℕ} (hm : m < (F i).ncut (σ i p.1.1)) :
    ((c i).toFun ((F i).cutPoint p m hm)).1.1 = ((c i).toFun p).1.1 := by
  rw [(c i).fst, (c i).fst]; rfl

end MeshFamily

namespace ClosedCutData

variable {B : Type u} [TopologicalSpace B] {R : Type v} {ρ : B → R} (D : ClosedCutData ρ)

lemma height_sortedAt {b : B} {j : ℕ} (hj : j < (D.C b).card) :
    D.toFamily.height b (sortedAt (D.C b) j) = 2 * j + 1 := by
  have hn : D.toFamily.ncut (ρ b) = (D.C b).card := D.ncut_eq b
  exact (D.toFamily.height_eq_odd_iff (i := j)).2 ⟨by rw [hn]; exact hj, rfl⟩

lemma height_eq_of_between {b : B} {y : ℝ} {j : ℕ} (hj : j + 1 < (D.C b).card)
    (h₁ : sortedAt (D.C b) j < y) (h₂ : y < sortedAt (D.C b) (j + 1)) :
    D.toFamily.height b y = 2 * (j + 1) := by
  have hn : D.toFamily.ncut (ρ b) = (D.C b).card := D.ncut_eq b
  refine MeshFamily.height_eq_of_between (by rw [hn]; exact hj.le) (fun j' hj' => ?_)
    (fun _ => h₂)
  obtain rfl : j' = j := by omega
  exact h₁

lemma between_of_height_eq {b : B} {y : ℝ} (hy : y ∈ D.toFamily.supp b) {j : ℕ}
    (h : D.toFamily.height b y = 2 * (j + 1)) :
    j + 1 < (D.C b).card ∧ sortedAt (D.C b) j < y ∧ y < sortedAt (D.C b) (j + 1) := by
  have hn : D.toFamily.ncut (ρ b) = (D.C b).card := D.ncut_eq b
  have := MeshFamily.between_of_height_eq (G := D.toFamily) (fun _ => ⟨trivial, trivial⟩) hy h
  rw [hn] at this
  exact this

end ClosedCutData

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))
  [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type*} {ρ : B' → R}
  (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))

/-- The image of a point of a piece, as a point of the refined stage. -/
def toRefine {i : ι} (x : (F i).total) : (refineData c hF' hF hβ hc hρ hT).toFamily.total :=
  ⟨((c i).toFun x).1, by rw [total_refineData]; exact ((c i).toFun x).2⟩

lemma mem_C_refineData {i : ι} {x : (F i).total} (hs : (F i).IsSing ((F i).tot x)) :
    ((c i).toFun x).1.2 ∈ (refineData c hF' hF hβ hc hρ hT).C ((c i).toFun x).1.1 :=
  (Set.Finite.mem_toFinset _).2 ⟨i, x, hs, rfl⟩

/-- **The refined height of the image of a non-cut point**: if the image of the cut below it is
the `j`-th refined cut, the image of the cut above it is the `(j + 1)`-th, and the point has
refined height `2 (j + 1)`. -/
theorem height_refine_of_not_isSing {i : ι} {x : (F i).total} {m : ℕ}
    (hm : (F i).height x.1.1 x.1.2 = 2 * (m + 1)) (hmn : m + 1 < (F i).ncut (σ i x.1.1)) {j : ℕ}
    (hj : j < ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun x).1.1).card)
    (hja : sortedAt ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun x).1.1) j =
      ((c i).toFun ((F i).cutPoint x m (by omega))).1.2) :
    j + 1 < ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun x).1.1).card ∧
      sortedAt ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun x).1.1) (j + 1) =
        ((c i).toFun ((F i).cutPoint x (m + 1) hmn)).1.2 ∧
      (refineData c hF' hF hβ hc hρ hT).toFamily.height ((c i).toFun x).1.1
        ((c i).toFun x).1.2 = 2 * (j + 1) := by
  set D := refineData c hF' hF hβ hc hρ hT
  set b := ((c i).toFun x).1.1
  obtain ⟨-, hx₁, hx₂⟩ := between_of_height_eq (hF i).2 x.2 hm
  set a := (F i).cutPoint x m (by omega)
  set a' := (F i).cutPoint x (m + 1) hmn
  have hne : ∀ q : (F i).total, q.1.1 = x.1.1 → q.1.2 ≠ x.1.2 →
      ((c i).toFun q).1.2 ≠ ((c i).toFun x).1.2 := fun q hq hqx h =>
    hqx (congrArg (fun r : (F i).total => r.1.2) (hc i (Subtype.ext (Prod.ext
      (by rw [(c i).fst, (c i).fst, hq]) h))))
  have hax : ((c i).toFun a).1.2 < ((c i).toFun x).1.2 :=
    lt_of_le_of_ne ((c i).mono a x rfl hx₁.le) (hne a rfl hx₁.ne)
  have hxa : ((c i).toFun x).1.2 < ((c i).toFun a').1.2 :=
    lt_of_le_of_ne ((c i).mono x a' rfl hx₂.le) (hne a' rfl hx₂.ne').symm
  have ha'm : ((c i).toFun a').1.2 ∈ D.C b := by
    have := mem_C_refineData c hF' hF hβ hc hρ hT ((F i).isSing_tot_cutPoint x hmn)
    rwa [fst_cutPoint] at this
  obtain ⟨hj1, hle⟩ := sortedAt_succ_le ha'm hj (by rw [hja]; exact hax.trans hxa)
  have heq : sortedAt (D.C b) (j + 1) = ((c i).toFun a').1.2 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    refine not_between_imgCuts c hF hβ hc hT x hmn ?_ ?_ hlt
    · exact (Set.Finite.mem_toFinset _).1 (sortedAt_mem hj1)
    · rw [← hja]; exact sortedAt_lt (Nat.lt_succ_self j) hj1
  refine ⟨hj1, heq, D.height_eq_of_between hj1 (by rw [hja]; exact hax) (by rw [heq]; exact hxa)⟩

/-- **Ranks of image cuts are constant along their image strata**, over a preconnected refined
stratum. -/
theorem sortedAt_refine_transport (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) {i : ι}
    {p p' : (F i).total} (ht : (F i).tot p' = (F i).tot p)
    (hρb : ρ ((c i).toFun p').1.1 = ρ ((c i).toFun p).1.1) {j : ℕ}
    (hj : j < ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun p).1.1).card)
    (hjp : sortedAt ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun p).1.1) j =
      ((c i).toFun p).1.2) :
    sortedAt ((refineData c hF' hF hβ hc hρ hT).C ((c i).toFun p').1.1) j =
      ((c i).toFun p').1.2 := by
  set b := ((c i).toFun p).1.1
  obtain ⟨κ, _, g, hg, hC, hag, hfol⟩ := exists_graphs_imgCuts c hβ ρ hρ hT b
  have hmem : ((c i).toFun p).1.2 ∈ Finset.univ.image (g · b) := by
    rw [← hC b rfl, ← hjp]; exact sortedAt_mem hj
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
  have h' := hfol k b rfl _ hρb i p p' ht (Prod.ext rfl hk.symm) rfl
  rw [h']
  exact sortedAt_eq_of_isPreconnected (hpc (ρ b)) hg hC hag rfl hρb hj (hjp.trans hk.symm)

/-- **Images of a sheet of a piece lie in one refined stratum.** -/
theorem tot_toRefine_eq
    (hρ' : ∀ i v v', σ i v = σ i v' → ρ ((β i).toFun v) = ρ ((β i).toFun v'))
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) {i : ι} {x x' : (F i).total}
    (ht : (F i).tot x' = (F i).tot x) :
    (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT x') =
      (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT x) := by
  set D := refineData c hF' hF hβ hc hρ hT
  have hσ : σ i x'.1.1 = σ i x.1.1 := congrArg Prod.fst ht
  have hρb : ρ ((c i).toFun x').1.1 = ρ ((c i).toFun x).1.1 := by
    rw [(c i).fst, (c i).fst]; exact hρ' i _ _ hσ
  refine Prod.ext hρb ?_
  change D.toFamily.height ((c i).toFun x').1.1 ((c i).toFun x').1.2 =
    D.toFamily.height ((c i).toFun x).1.1 ((c i).toFun x).1.2
  by_cases hs : (F i).IsSing ((F i).tot x)
  · obtain ⟨j, hj, hjx⟩ := exists_sortedAt_eq (mem_C_refineData c hF' hF hβ hc hρ hT hs)
    have h' := sortedAt_refine_transport c hF' hF hβ hc hρ hT hpc ht hρb hj hjx
    have hj' : j < (D.C ((c i).toFun x').1.1).card := by rw [D.card_eq _ _ hρb]; exact hj
    rw [← h', ← hjx, D.height_sortedAt hj, D.height_sortedAt hj']
  · have hs' : ¬ (F i).IsSing ((F i).tot x') := by rwa [ht]
    obtain ⟨m, hm⟩ := exists_height_eq_of_not_isSing (hF i).2 hs
    have hm' : (F i).height x'.1.1 x'.1.2 = 2 * (m + 1) := (congrArg Prod.snd ht).trans hm
    have hmn := (between_of_height_eq (hF i).2 x.2 hm).1
    have hmn' := (between_of_height_eq (hF i).2 x'.2 hm').1
    have hma := mem_C_refineData c hF' hF hβ hc hρ hT ((F i).isSing_tot_cutPoint x
      (m := m) (by omega))
    rw [fst_cutPoint] at hma
    obtain ⟨j, hj, hja⟩ := exists_sortedAt_eq hma
    have hjb : sortedAt (D.C ((c i).toFun ((F i).cutPoint x m (by omega))).1.1) j =
        ((c i).toFun ((F i).cutPoint x m (by omega))).1.2 := by rw [fst_cutPoint]; exact hja
    have hjc : j < (D.C ((c i).toFun ((F i).cutPoint x m (by omega))).1.1).card := by
      rw [fst_cutPoint]; exact hj
    have h' := sortedAt_refine_transport c hF' hF hβ hc hρ hT hpc
      (p := (F i).cutPoint x m (by omega)) (p' := (F i).cutPoint x' m (by omega))
      (by rw [tot_cutPoint, tot_cutPoint, hσ]) (by rw [fst_cutPoint, fst_cutPoint]; exact hρb) hjc hjb
    rw [fst_cutPoint] at h'
    have hj' : j < (D.C ((c i).toFun x').1.1).card := by rw [D.card_eq _ _ hρb]; exact hj
    rw [(height_refine_of_not_isSing c hF' hF hβ hc hρ hT hm hmn hj hja).2.2,
      (height_refine_of_not_isSing c hF' hF hβ hc hρ hT hm' hmn' hj' h').2.2]

/-- **A refined stratum through the image of a sheet of a piece lies in the image of that
sheet.** With `tot_toRefine_eq`: the strata of the refined stage that meet the image of a piece
are the images of the sheets of the piece. -/
theorem exists_of_tot_toRefine_eq
    (hρ' : ∀ i v v', σ i v = σ i v' → ρ ((β i).toFun v) = ρ ((β i).toFun v'))
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) {i : ι} {x : (F i).total}
    (q : (refineData c hF' hF hβ hc hρ hT).toFamily.total)
    (hq : (refineData c hF' hF hβ hc hρ hT).toFamily.tot q =
      (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT x)) :
    ∃ x' : (F i).total, (F i).tot x' = (F i).tot x ∧ ((c i).toFun x').1 = q.1 := by
  have hρq : ρ q.1.1 = ρ ((c i).toFun x).1.1 := congrArg Prod.fst hq
  have hhq : (refineData c hF' hF hβ hc hρ hT).toFamily.height q.1.1 q.1.2 =
      (refineData c hF' hF hβ hc hρ hT).toFamily.height ((c i).toFun x).1.1 ((c i).toFun x).1.2 := congrArg Prod.snd hq
  obtain ⟨v', hv', hbv'⟩ := hρ i x.1.1 q.1.1 (by rw [← (c i).fst]; exact hρq)
  obtain ⟨x', hx'b, hx't⟩ := (F i).exists_tot_eq x (b := v') hv'
  have hx'q : ((c i).toFun x').1.1 = q.1.1 := by rw [(c i).fst, hx'b, hbv']
  have hA := congrArg Prod.snd (tot_toRefine_eq c hF' hF hβ hc hρ hT hρ' hpc hx't)
  change (refineData c hF' hF hβ hc hρ hT).toFamily.height ((c i).toFun x').1.1 ((c i).toFun x').1.2 =
    (refineData c hF' hF hβ hc hρ hT).toFamily.height ((c i).toFun x).1.1 ((c i).toFun x).1.2 at hA
  rw [hx'q] at hA
  have hh' : (refineData c hF' hF hβ hc hρ hT).toFamily.height q.1.1 q.1.2 = (refineData c hF' hF hβ hc hρ hT).toFamily.height q.1.1 ((c i).toFun x').1.2 := by
    rw [hhq, hA]
  by_cases hs : (F i).IsSing ((F i).tot x')
  · refine ⟨_, hx't, ?_⟩
    obtain ⟨j, hj, hjx⟩ := exists_sortedAt_eq (mem_C_refineData c hF' hF hβ hc hρ hT hs)
    rw [hx'q] at hj hjx
    have hqh : (refineData c hF' hF hβ hc hρ hT).toFamily.height q.1.1 q.1.2 = 2 * j + 1 := by
      rw [hh', ← hjx, (refineData c hF' hF hβ hc hρ hT).height_sortedAt hj]
    have := (((refineData c hF' hF hβ hc hρ hT).toFamily.height_eq_odd_iff (i := j)).1 hqh).2
    exact Prod.ext hx'q (hjx.symm.trans this.symm)
  · obtain ⟨m, hm⟩ := exists_height_eq_of_not_isSing (hF i).2 hs
    have hmn := (between_of_height_eq (hF i).2 x'.2 hm).1
    set a := (F i).cutPoint x' m (by omega)
    set a' := (F i).cutPoint x' (m + 1) hmn
    have hma := mem_C_refineData c hF' hF hβ hc hρ hT ((F i).isSing_tot_cutPoint x'
      (m := m) (by omega))
    rw [fst_cutPoint] at hma
    obtain ⟨j, hj, hja⟩ := exists_sortedAt_eq hma
    obtain ⟨hj1, heq, hhx⟩ := height_refine_of_not_isSing c hF' hF hβ hc hρ hT hm hmn hj hja
    rw [hx'q] at hj1 heq hhx hja
    have hqh : (refineData c hF' hF hβ hc hρ hT).toFamily.height q.1.1 q.1.2 = 2 * (j + 1) := by
      rw [hh', hhx]
    obtain ⟨-, h₁, h₂⟩ := (refineData c hF' hF hβ hc hρ hT).between_of_height_eq q.2 hqh
    rw [hja] at h₁
    rw [heq] at h₂
    obtain ⟨u, hub, hu₁, hu₂, huq⟩ := Hom.exists_eq_of_le (c i) (a := a) (a' := a') rfl
      ((F i).cut_lt _ (Nat.lt_succ_self m) hmn).le h₁.le h₂.le
    have hub' : u.1.1 = x'.1.1 := hub
    have hne : ∀ r : (F i).total, r.1.1 = x'.1.1 → ((c i).toFun r).1.2 ≠ q.1.2 →
        u.1.2 ≠ r.1.2 := fun r hr hrq he => by
      have : u = r := Subtype.ext (Prod.ext (hub'.trans hr.symm) he)
      rw [this] at huq
      exact hrq huq
    have hu₁' := lt_of_le_of_ne hu₁ (hne a rfl h₁.ne).symm
    have hu₂' := lt_of_le_of_ne hu₂ (hne a' rfl h₂.ne')
    have hσ : σ i u.1.1 = σ i x'.1.1 := by rw [hub']
    have hh : (F i).height u.1.1 u.1.2 = 2 * (m + 1) := by
      refine height_eq_of_between (by rw [hσ]; exact hmn.le) (fun j' hj' => ?_) (fun _ => ?_)
      · obtain rfl : j' = m := by omega
        rw [hσ, hub']; exact hu₁'
      · rw [hσ, hub']; exact hu₂'
    have hut : (F i).tot u = (F i).tot x' := Prod.ext hσ (hh.trans hm.symm)
    exact ⟨u, hut.trans hx't, Prod.ext (by rw [(c i).fst, hub', ← (c i).fst, hx'q]) huq⟩

end MeshFamily

/-! ### Preconnected strata -/


namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- **Sheets over preconnected strata are preconnected** (closed fibres): a cut sheet is the
graph of a cut over its base stratum, and an interval sheet is swept out by the segments between
two consecutive cuts. -/
theorem isPreconnected_tot_preimage {G : MeshFamily σ}
    (hcl : ∀ b, G.loClosed (σ b) ∧ G.hiClosed (σ b)) (hpc : ∀ s, IsPreconnected (σ ⁻¹' {s}))
    (t : S × ℕ) : IsPreconnected (G.tot ⁻¹' {t}) := by
  rcases (G.tot ⁻¹' {t}).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he]; exact isPreconnected_empty
  obtain ⟨s, h⟩ := t
  have hp₀ : G.tot p₀ = (s, h) := hp₀
  have hs₀ : σ p₀.1.1 = s := congrArg Prod.fst hp₀
  have : PreconnectedSpace (σ ⁻¹' {s}) := Subtype.preconnectedSpace (hpc s)
  have hσa : ∀ a : σ ⁻¹' {s}, σ a.1 = s := fun a => a.2
  rcases Nat.even_or_odd' h with ⟨k, rfl | rfl⟩
  · -- an interval sheet
    have hp₀' : G.height p₀.1.1 p₀.1.2 = 2 * k := congrArg Prod.snd hp₀
    have hk : k ≠ 0 := by
      rintro rfl
      have := minH_le_height (F := G) p₀.2
      rw [minH, ite_eq_left (hcl _).1] at this
      omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hmn : m + 1 < G.ncut s := by
      rw [← hs₀]; exact (between_of_height_eq hcl p₀.2 hp₀').1
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    let lo' : σ ⁻¹' {s} → ℝ := fun a => G.cut s m a.1
    let hi' : σ ⁻¹' {s} → ℝ := fun a => G.cut s (m + 1) a.1
    have hlh : ∀ a, lo' a < hi' a := fun a => by
      have := G.cut_lt a.1 (Nat.lt_succ_self m) (by rw [hσa]; exact hmn)
      rwa [hσa] at this
    let φ : (σ ⁻¹' {s}) × Ioo (0 : ℝ) 1 → B × ℝ := fun at' =>
      (at'.1.1, lo' at'.1 + at'.2.1 * (hi' at'.1 - lo' at'.1))
    have hφ₁ : ∀ at', lo' at'.1 < (φ at').2 := fun at' => by
      have := hlh at'.1
      have := at'.2.2.1
      simp only [φ]; nlinarith
    have hφ₂ : ∀ at', (φ at').2 < hi' at'.1 := fun at' => by
      have := hlh at'.1
      have := at'.2.2.2
      simp only [φ]; nlinarith
    have hmem : ∀ at', φ at' ∈ G.total := fun at' => by
      change (φ at').2 ∈ G.supp at'.1.1
      rw [mem_supp_iff_of_closed hcl]
      have h₁ := G.lo_le_of_mem (G.cut_mem at'.1.1 (i := m) (by rw [hσa]; omega))
      have h₂ := G.le_hi_of_mem (G.cut_mem at'.1.1 (i := m + 1) (by rw [hσa]; exact hmn))
      rw [hσa] at h₁ h₂
      exact ⟨h₁.trans (hφ₁ at').le, (hφ₂ at').le.trans h₂⟩
    have hcont : Continuous fun at' => (⟨φ at', hmem at'⟩ : G.total) := by
      have hlo : Continuous lo' := by
        have := (G.continuousOn_cut s m (by omega))
        exact continuousOn_iff_continuous_domRestrict.1 this
      have hhi : Continuous hi' := by
        have := (G.continuousOn_cut s (m + 1) hmn)
        exact continuousOn_iff_continuous_domRestrict.1 this
      refine Continuous.subtype_mk ?_ _
      refine (continuous_subtypeVal.comp continuous_fst).prodMk ?_
      exact (hlo.comp continuous_fst).add ((continuous_subtypeVal.comp continuous_snd).mul
        ((hhi.comp continuous_fst).sub (hlo.comp continuous_fst)))
    convert isPreconnected_range hcont using 1
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_range]
    constructor
    · intro hp
      have hps : σ p.1.1 = s := congrArg Prod.fst hp
      have hph : G.height p.1.1 p.1.2 = 2 * (m + 1) := congrArg Prod.snd hp
      obtain ⟨-, h₁, h₂⟩ := between_of_height_eq hcl p.2 hph
      rw [hps] at h₁ h₂
      set a : σ ⁻¹' {s} := ⟨p.1.1, hps⟩
      have hla := hlh a
      refine ⟨(a, ⟨(p.1.2 - lo' a) / (hi' a - lo' a), div_pos (by simp only [lo', a]; linarith)
        (by linarith), (div_lt_one (by linarith)).2 (by simp only [hi', lo', a]; linarith)⟩),
        Subtype.ext (Prod.ext rfl ?_)⟩
      simp only [φ]
      field_simp
      ring
    · rintro ⟨at', rfl⟩
      refine Prod.ext (hσa at'.1) ?_
      change G.height at'.1.1 (φ at').2 = 2 * (m + 1)
      refine height_eq_of_between (by rw [hσa]; exact hmn.le) (fun j hj => ?_) (fun _ => ?_)
      · obtain rfl : j = m := by omega
        rw [hσa]; exact hφ₁ at'
      · rw [hσa]; exact hφ₂ at'
  · -- a cut sheet
    have hp₀' : G.tot p₀ = (s, 2 * k + 1) := hp₀
    have hk : k < G.ncut s := by
      have := (G.tot_eq_sing_iff.1 hp₀').2.1; exact this
    let φ : σ ⁻¹' {s} → G.total := fun a => ⟨(a.1, G.cut s k a.1), by
      have h := G.cut_mem a.1 (i := k) (by rw [hσa]; exact hk)
      rw [hσa] at h
      show G.cut s k a.1 ∈ G.supp a.1
      simp only [MeshFamily.supp, Set.mem_ofPred_eq, hσa]
      exact h⟩
    have hcont : Continuous φ :=
      (continuous_subtypeVal.prodMk (continuousOn_iff_continuous_domRestrict.1
        (G.continuousOn_cut s k hk))).subtype_mk _
    convert isPreconnected_range hcont using 1
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_range]
    constructor
    · intro hp
      obtain ⟨hps, -, hpc'⟩ := G.tot_eq_sing_iff.1 hp
      exact ⟨⟨p.1.1, hps⟩, Subtype.ext (Prod.ext rfl hpc'.symm)⟩
    · rintro ⟨a, rfl⟩
      exact G.tot_eq_sing_iff.2 ⟨hσa a, hk, rfl⟩

end MeshFamily

/-- **The strata of a closed tower over a base with preconnected strata are preconnected**, on
the top level (and so, applied to the upper parts, on every level). -/
theorem MeshTower.isPreconnected_topStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (T : MeshTower n σ) → T.IsClosedTower →
    (∀ s, IsPreconnected (σ ⁻¹' {s})) → ∀ t, IsPreconnected (T.topStrat ⁻¹' {t})
  | 0, _, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, ⟨_, T⟩, hT, h =>
    MeshTower.isPreconnected_topStrat T hT.2 (MeshFamily.isPreconnected_tot_preimage hT.1.2 h)

/-- **The strata of a closed mesh are preconnected.** -/
theorem NMesh.isPreconnected_topStrat {n : ℕ} (M : NMesh n) (hM : M.IsClosedTower)
    (t : M.TopLab) : IsPreconnected (M.topStrat ⁻¹' {t}) :=
  MeshTower.isPreconnected_topStrat M hM
    (fun _ => (Set.subsingleton_of_subsingleton).isPreconnected) t


/-! ### Constructibility of the refined stage -/

section EntrTransport

variable {X : Type*} [TopologicalSpace X] {X' : Type*} [TopologicalSpace X'] {I : Type*}
  {I' : Type*} {τ : X → I} {τ' : X' → I'} {g : X → X'}

/-- **Entrance chains push forward** along a continuous map that sends each stratum into one
stratum, starting from the stratum of a given point. -/
theorem Entr.exists_push (hg : Continuous g) (hcomp : ∀ x y, τ x = τ y → τ' (g x) = τ' (g y))
    {x₀ : X} {a : I} (h : Entr τ (τ x₀) a) : ∃ x, τ x = a ∧ Entr τ' (τ' (g x₀)) (τ' (g x)) := by
  induction h with
  | refl => exact ⟨x₀, rfl, .refl⟩
  | tail _ hcm ih =>
    obtain ⟨x, hx, he⟩ := ih
    obtain ⟨z, hzc, hzs⟩ := hcm
    refine ⟨z, hzs, he.tail ⟨g z, map_mem_closure hg hzc fun y hy => ?_, rfl⟩⟩
    have hy : τ y = τ x := (mem_singleton_iff.1 hy).trans hx.symm
    exact hcomp y x hy

/-- **Entrance chains pull back** along a closed embedding whose image is a union of strata,
each the image of one stratum: an entrance chain of the target that starts in the image stays in
it, and comes from an entrance chain of the source. -/
theorem Entr.exists_pull (hg : IsClosedEmbedding g)
    (hcomp : ∀ x y, τ x = τ y → τ' (g x) = τ' (g y))
    (hsat : ∀ x q, τ' q = τ' (g x) → ∃ x', τ x' = τ x ∧ g x' = q) {x₀ : X} {b : I'}
    (h : Entr τ' (τ' (g x₀)) b) : ∃ x, τ' (g x) = b ∧ Entr τ (τ x₀) (τ x) := by
  induction h with
  | refl => exact ⟨x₀, rfl, .refl⟩
  | tail _ hcm ih =>
    obtain ⟨x, hx, he⟩ := ih
    obtain ⟨q, hqc, hqs⟩ := hcm
    have himg : τ' ⁻¹' {τ' (g x)} = g '' (τ ⁻¹' {τ x}) := by
      ext q'
      refine ⟨fun hq' => ?_, ?_⟩
      · obtain ⟨x', hx', rfl⟩ := hsat x q' hq'
        exact ⟨x', hx', rfl⟩
      · rintro ⟨x', hx', rfl⟩
        exact hcomp x' x hx'
    rw [← hx, himg, hg.closure_image_eq] at hqc
    obtain ⟨x', hx'c, rfl⟩ := hqc
    exact ⟨x', hqs, he.tail ⟨x', hx'c, rfl⟩⟩

end EntrTransport

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))
  [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type*} {ρ : B' → R}
  (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))

/-- The image map of a piece into the refined stage is a closed embedding. -/
theorem isClosedEmbedding_toRefine (i : ι) :
    IsClosedEmbedding (toRefine c hF' hF hβ hc hρ hT (i := i)) := by
  have := compactSpace_total (hF i).2 (hF i).1
  refine Continuous.isClosedEmbedding ?_ fun x y hxy => hc i (Subtype.ext ?_)
  · exact (continuous_subtypeVal.comp (c i).continuous).subtype_mk _
  · have h := congrArg Subtype.val hxy
    exact h

/-- **The refined stage is a closed 1-mesh bundle** (step L3 of DD's outline for Lemma 4.133).
Its framing bounds are those of `F'`. For constructibility, a singular refined point is the image
of a singular point of some piece; an entrance chain of the base starting in the image of that
piece stays in it (the image is closed, and `ρ`-strata meeting it lie in it), so it comes from an
entrance chain of the base of the piece. The constructibility of the piece gives a lift, which is
pushed forward; uniqueness holds because entrance chains of the refined total space starting in
the image of the piece stay in it, by `exists_of_tot_toRefine_eq`. -/
theorem isClosedBundle_refineData
    (hρ' : ∀ i v v', σ i v = σ i v' → ρ ((β i).toFun v) = ρ ((β i).toFun v'))
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) :
    (refineData c hF' hF hβ hc hρ hT).toFamily.IsClosedBundle := by
  refine ⟨⟨hF'.1.continuous_lo, hF'.1.continuous_hi, ?_⟩, fun _ => ⟨trivial, trivial⟩⟩
  intro r s hrs p hp hsing
  rw [isSing_tot_iff, ClosedCutData.cutSet_toFamily] at hsing
  obtain ⟨i, x, hxs, hxp⟩ := (Set.Finite.mem_toFinset _).1 hsing
  have hpx : toRefine c hF' hF hβ hc hρ hT x = p := Subtype.ext hxp
  subst hpx
  have hcomp : ∀ y y' : (F i).total, (F i).tot y = (F i).tot y' →
      (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT y) =
        (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT y') :=
    fun y y' h => tot_toRefine_eq c hF' hF hβ hc hρ hT hρ' hpc h
  have hsat : ∀ (y : (F i).total) (q : (refineData c hF' hF hβ hc hρ hT).toFamily.total),
      (refineData c hF' hF hβ hc hρ hT).toFamily.tot q =
        (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT y) →
      ∃ y', (F i).tot y' = (F i).tot y ∧ toRefine c hF' hF hβ hc hρ hT y' = q := fun y q h => by
    obtain ⟨y', hy', hy'q⟩ := exists_of_tot_toRefine_eq c hF' hF hβ hc hρ hT hρ' hpc q h
    exact ⟨y', hy', Subtype.ext hy'q⟩
  have hbx : ((c i).toFun x).1.1 = (β i).toFun x.1.1 := (c i).fst x
  -- the strata of the base of the piece and the `ρ`-strata of its image correspond
  have hσρ : ∀ v w : B i, ρ ((β i).toFun v) = ρ ((β i).toFun w) → σ i v = σ i w := fun v w h => by
    obtain ⟨v', hv', hv'w⟩ := hρ i w ((β i).toFun v) h
    rw [← hβ i hv'w]; exact hv'
  -- pull the base chain back into the piece
  have hemb := (β i).continuous.isClosedEmbedding (hβ i)
  have hrs' : Entr ρ (ρ ((β i).toFun x.1.1)) s := by rw [← hbx]; exact hp ▸ hrs
  obtain ⟨w, hws, hwe⟩ := Entr.exists_pull (τ := σ i) hemb (fun v v' h => hρ' i v v' h)
    (fun v q h => hρ i v q h) hrs'
  obtain ⟨u, ⟨hu1, hue, hus⟩, huniq⟩ := (hF i).1.constructible _ _ hwe x rfl hxs
  -- push the lift forward
  obtain ⟨xu, hxu, hxue⟩ := Entr.exists_push (isClosedEmbedding_toRefine c hF' hF hβ hc hρ hT i).continuous
    hcomp hue
  have hxuσ : σ i xu.1.1 = σ i w := (congrArg Prod.fst hxu).trans hu1
  refine ⟨(refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT xu),
    ⟨?_, hxue, ?_⟩, fun v hv hve => ?_⟩
  · change ρ ((c i).toFun xu).1.1 = s
    rw [(c i).fst, ← hws]
    exact hρ' i _ _ hxuσ
  · rw [isSing_tot_iff, ClosedCutData.cutSet_toFamily]
    exact mem_C_refineData c hF' hF hβ hc hρ hT (hxu ▸ hus)
  · obtain ⟨x₁, hx₁v, hx₁e⟩ := Entr.exists_pull
      (isClosedEmbedding_toRefine c hF' hF hβ hc hρ hT i) hcomp hsat hve
    have hx₁σ : ((F i).tot x₁).1 = σ i w := by
      refine hσρ _ _ ?_
      have h₁ : ρ ((c i).toFun x₁).1.1 = v.1 := congrArg Prod.fst hx₁v
      rw [(c i).fst, hv, ← hws] at h₁
      exact h₁
    have := huniq _ hx₁σ hx₁e
    rw [← hx₁v]
    exact hcomp _ _ (this.trans hxu.symm)

end MeshFamily

end FCT.Mesh
