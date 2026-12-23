module

public import FCT.Geometry.BlockSets

/-!
# Framed regular cell complexes and regular block sets (DD Thm 3.3)

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Thm 3.3.

* `FrCellComplex.fr_eq_of_injective`, `FrCellComplex.isFinalVec_of_injective`: an injective final-vector
  map of framed regular cells preserves frames and reflects final frame vectors.
* **`FrCellComplex.exists_factor`**, `FaceCplx.exists_factor`: a face map of cells whose image
  lies in the image of an injective one factors through it by a face map.
* `GlueData`: a regular presheaf on framed regular cells and face maps with finitely many
  generators.  **`GlueData.cplx`**: the framed regular cell complex glued from the generators
  along their common faces, whose cells are the elements of the presheaf up to isomorphism.
  **`GlueData.nerveIso`**: its nerve is the presheaf.
* **`FaceCplx.nerveEquivalence`**: framed regular cell complexes with face maps are equivalent to
  regular finitely generated presheaves on framed regular cells, by the nerve.
* **`FaceCplx.blockSetEquivalence`** (DD Thm 3.3): framed regular cell complexes with face
  maps are equivalent to regular block sets.
-/

@[expose] public section

noncomputable section

universe u

open Set CategoryTheory Opposite

namespace FCT.Geometry

/-- **A finite nonempty chain has a least element.** -/
lemma exists_le_of_isChain {α : Type*} [PartialOrder α] [Finite α] {s : Set α} (hne : s.Nonempty)
    (hc : IsChain (· ≤ ·) s) : ∃ a ∈ s, ∀ b ∈ s, a ≤ b := by
  obtain ⟨a, ha⟩ := exists_minimal_of_wellFoundedLT (· ∈ s) hne
  refine ⟨a, ha.1, fun b hb => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact le_rfl
  · exact (hc ha.1 hb hab).elim id fun h => ha.2 hb h

lemma comp_vec_pair {α β : Type*} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

/-! ### Injective final-vector maps of cells -/

namespace FrCellComplex

variable {n : ℕ} {B C D : FrCellComplex.{u} n}

lemma isSimplex_pair_iff_of_injective (hC : C.IsCell) (hD : D.IsCell) {f : C.X → D.X}
    (hf : IsFinalVecMap f) (hinj : Function.Injective f) (a b : C.X) :
    D.K.IsSimplex ![f a, f b] ↔ C.K.IsSimplex ![a, b] := by
  rw [← comp_vec_pair]
  exact isSimplex_iff_of_injective hC hD hf hinj _

/-- **An injective final-vector map of framed regular cells preserves frames.** -/
theorem fr_eq_of_injective (hC : C.IsCell) (hD : D.IsCell) {f : C.X → D.X} (hf : IsFinalVecMap f)
    (hinj : Function.Injective f) {m : ℕ} {x : Fin (m + 1) → C.X} (hx : C.K.IsSimplex x)
    (hx' : D.K.IsSimplex (f ∘ x)) : D.F.fr (f ∘ x) hx' = C.F.fr x hx :=
  EmbFrame.ext_label fun _ _ hab => by
    rw [D.F.label_eq_lab, C.F.label_eq_lab]
    exact lab_eq_of_injective hC hD hf hinj _ _

/-- **An injective final-vector map of framed regular cells reflects final frame vectors.** -/
theorem isFinalVec_of_injective (hC : C.IsCell) (hD : D.IsCell) {f : C.X → D.X}
    (hf : IsFinalVecMap f) (hinj : Function.Injective f) {x a b : C.X} (h : C.K.IsSimplex ![a, b])
    (h' : D.K.IsSimplex ![f a, f b]) (hx : D.IsFinalVec (f x) h') : C.IsFinalVec x h := by
  obtain ⟨x₀, hx₀⟩ := hC
  have hle : ∀ y z, f y ≤ f z ↔ y ≤ z := fun y z =>
    hf.1.le_iff_of_injOn hinj.injOn (hx₀ y) (hx₀ z)
  obtain ⟨hab, hxa, hxb, hmax⟩ := hx
  refine ⟨hab.imp (fun e => hinj e) (fun e => hinj e), (hle _ _).1 hxa, (hle _ _).1 hxb,
    fun c d h'' hc hd => ?_⟩
  have h''' := (isSimplex_pair_iff_of_injective ⟨x₀, hx₀⟩ hD hf hinj c d).2 h''
  rw [← lab_eq_of_injective ⟨x₀, hx₀⟩ hD hf hinj h'' h''',
    ← lab_eq_of_injective ⟨x₀, hx₀⟩ hD hf hinj h h']
  exact hmax h''' ((hle _ _).2 hc) ((hle _ _).2 hd)

/-- **Factoring through an injective final-vector map of cells**: a final-vector map whose image lies in the
image of an injective final-vector map of framed regular cells factors through it by a final-vector map. -/
theorem exists_factor {A : FrCellComplex.{u} n} (hB : B.IsCell) (hD : D.IsCell) {ψ : B.X → D.X}
    (hψ : IsFinalVecMap ψ) (hψi : Function.Injective ψ) {φ : A.X → D.X} (hφ : IsFinalVecMap φ)
    (hr : ∀ a, φ a ∈ range ψ) : ∃ χ : A.X → B.X, IsFinalVecMap χ ∧ ψ ∘ χ = φ := by
  choose χ hχ using hr
  obtain ⟨b₀, hb₀⟩ := hB
  have hle : ∀ y z, ψ y ≤ ψ z ↔ y ≤ z := fun y z =>
    hψ.1.le_iff_of_injOn hψi.injOn (hb₀ y) (hb₀ z)
  have hcomp : ψ ∘ χ = φ := funext hχ
  refine ⟨χ, ⟨⟨fun a a' h => (hle _ _).1 (by rw [hχ, hχ]; exact hφ.1.1 h), fun a => ?_⟩,
    fun x => ?_⟩, hcomp⟩
  · apply hψi.image_injective
    rw [← image_comp, hcomp, hφ.1.2, ← hχ, hψ.1.2]
  · rcases hφ.2 x with h | h
    · exact Or.inl fun a b hab hx => hψi (by rw [hχ, hχ]; exact h hab hx)
    · refine Or.inr fun a b hab hx => ?_
      obtain ⟨h', hax, hl⟩ := h hab hx
      obtain ⟨h'', hax'', hl''⟩ :=
        exists_isFinalVec_of_eq hax (hχ x).symm (hχ a).symm (hχ b).symm
      have hB' := (isSimplex_pair_iff_of_injective ⟨b₀, hb₀⟩ hD hψ hψi _ _).1 h''
      exact ⟨hB', isFinalVec_of_injective ⟨b₀, hb₀⟩ hD hψ hψi hB' h'' hax'',
        (lab_eq_of_injective ⟨b₀, hb₀⟩ hD hψ hψi hB' h'').symm.trans (hl''.trans hl)⟩

end FrCellComplex

namespace FaceCplx

variable {n : ℕ}

lemma mem_range_of_le {B : FaceCell.{u} n} {D : FaceCplx.{u} n} (ψ : B.obj ⟶ D)
    {b₀ : B.obj.toCplx.X} {z : D.toCplx.X} (hz : ψ.1 b₀ ≤ z) :
    z ∈ range ψ.1 := by
  have : z ∈ ψ.1 '' Ici b₀ := by rw [ψ.2.1.1.2 b₀]; exact hz
  obtain ⟨y, -, rfl⟩ := this
  exact ⟨y, rfl⟩

/-- **Factoring face maps of cells**: a face map of framed regular cells whose image lies in the
image of another factors through it. -/
theorem exists_factor {A B D : FaceCell.{u} n} (ψ : B ⟶ D) (φ : A ⟶ D)
    (h : ∀ a, φ.hom.1 a ∈ range ψ.hom.1) : ∃ χ : A ⟶ B, χ ≫ ψ = φ := by
  obtain ⟨χ, hχ, e⟩ := FrCellComplex.exists_factor B.property D.property ψ.hom.2.1
    (ψ.hom.2.injective B.property) φ.hom.2.1 h
  refine ⟨ObjectProperty.homMk ⟨χ, FrCellComplex.isFaceMap_of_injective hχ fun a a' h' =>
    φ.hom.2.injective A.property (by rw [← e]; exact congrArg ψ.hom.1 h')⟩, ?_⟩
  exact ObjectProperty.hom_ext _ (FaceCplx.hom_ext fun a => congrFun e a)

end FaceCplx

/-! ### Gluing a framed regular cell complex from a regular presheaf -/

/-- A regular presheaf on framed regular cells and face maps with finitely many generators. -/
structure GlueData (n : ℕ) : Type (u + 1) where
  /-- The presheaf. -/
  X : (FaceCell.{u} n)ᵒᵖ ⥤ Type u
  /-- The number of generators. -/
  k : ℕ
  /-- The shapes of the generators. -/
  D : Fin k → FaceCell.{u} n
  /-- The generators. -/
  d : ∀ i, X.obj (op (D i))
  reg : IsRegularPsh X
  gen : ∀ (B : FaceCell.{u} n) (b : X.obj (op B)), ∃ i, ∃ F : B ⟶ D i, X.map F.op (d i) = b

namespace GlueData

variable {n : ℕ} (G : GlueData.{u} n)

/-- The framed regular cell of the `i`-th generator. -/
abbrev C (i : Fin G.k) : FrCellComplex.{u} n := (G.D i).obj.toCplx

lemma isCell (i : Fin G.k) : (G.C i).IsCell := (G.D i).property

lemma map_comp_op {B B' B'' : FaceCell.{u} n} (f : B ⟶ B') (g : B' ⟶ B'')
    (x : G.X.obj (op B'')) : G.X.map (f ≫ g).op x = G.X.map f.op (G.X.map g.op x) := by
  rw [op_comp, Functor.map_comp_apply]

/-- The points of the generators. -/
def Pt : Type u := Σ i, (G.C i).X

/-- `(i, x) ≤ (j, y)` when some face map of cells is a face of the generators `i` and `j`, with
bottom above `x` and sent to `y`. -/
def Rel (p q : G.Pt) : Prop :=
  ∃ (B : FaceCell.{u} n) (b₀ : B.obj.toCplx.X) (φ : B ⟶ G.D p.1) (ψ : B ⟶ G.D q.1),
    (∀ y, b₀ ≤ y) ∧ G.X.map φ.op (G.d p.1) = G.X.map ψ.op (G.d q.1) ∧ p.2 ≤ φ.hom.1 b₀ ∧
      ψ.hom.1 b₀ = q.2

lemma rel_refl (p : G.Pt) : G.Rel p p :=
  ⟨(G.D p.1).obj.cell p.2, (G.D p.1).obj.cellBot p.2,
    ObjectProperty.homMk ((G.D p.1).obj.incl p.2), ObjectProperty.homMk ((G.D p.1).obj.incl p.2),
    fun y => y.2, rfl, le_rfl, rfl⟩

lemma rel_trans {p q r : G.Pt} (h₁ : G.Rel p q) (h₂ : G.Rel q r) : G.Rel p r := by
  obtain ⟨B, b₀, φ, ψ, hb₀, e, hp, hq⟩ := h₁
  obtain ⟨B', b₀', φ', ψ', hb₀', e', hq', hr⟩ := h₂
  obtain ⟨χ, hχ⟩ := FaceCplx.exists_factor ψ φ' fun a => FaceCplx.mem_range_of_le ψ.hom
    (hq.trans_le (hq'.trans (φ'.hom.2.1.1.1 (hb₀' a))))
  refine ⟨B', b₀', χ ≫ φ, ψ', hb₀', ?_, hp.trans (φ.hom.2.1.1.1 (hb₀ _)), hr⟩
  rw [G.map_comp_op, e, ← G.map_comp_op, hχ, e']

instance : Preorder G.Pt where
  le := G.Rel
  le_refl := G.rel_refl
  le_trans _ _ _ := G.rel_trans

/-- The points of the glued complex. -/
abbrev P : Type u := Antisymmetrization G.Pt (· ≤ ·)

instance : Finite G.P := by
  have : Finite G.Pt := inferInstanceAs (Finite (Σ i, (G.C i).X))
  exact inferInstanceAs (Finite (Quotient _))

/-- The inclusion of the `i`-th generator. -/
def κ (i : Fin G.k) (x : (G.C i).X) : G.P := toAntisymmetrization _ (⟨i, x⟩ : G.Pt)

lemma κ_eq_iff {i j : Fin G.k} {x : (G.C i).X} {y : (G.C j).X} :
    G.κ i x = G.κ j y ↔ G.Rel ⟨i, x⟩ ⟨j, y⟩ ∧ G.Rel ⟨j, y⟩ ⟨i, x⟩ :=
  Quotient.eq

lemma exists_κ (p : G.P) : ∃ i x, G.κ i x = p := by
  induction p using Antisymmetrization.ind with
  | _ a => exact ⟨a.1, a.2, rfl⟩

/-- **Faces of the generators along one face map are identified.** -/
lemma κ_triple {B : FaceCell.{u} n} {i j : Fin G.k} (φ : B ⟶ G.D i) (ψ : B ⟶ G.D j)
    (e : G.X.map φ.op (G.d i) = G.X.map ψ.op (G.d j)) (b : B.obj.toCplx.X) :
    G.κ i (φ.hom.1 b) = G.κ j (ψ.hom.1 b) := by
  let ι : B.obj.cell b ⟶ B := ObjectProperty.homMk (B.obj.incl b)
  refine G.κ_eq_iff.2 ⟨⟨_, B.obj.cellBot b, ι ≫ φ, ι ≫ ψ, fun y => y.2, ?_, le_rfl, rfl⟩,
    ⟨_, B.obj.cellBot b, ι ≫ ψ, ι ≫ φ, fun y => y.2, ?_, le_rfl, rfl⟩⟩
  · rw [G.map_comp_op, G.map_comp_op, e]
  · rw [G.map_comp_op, G.map_comp_op, e]

lemma κ_le_iff (i : Fin G.k) {x y : (G.C i).X} : G.κ i x ≤ G.κ i y ↔ x ≤ y := by
  refine toAntisymmetrization_le_toAntisymmetrization_iff.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨B, b₀, φ, ψ, -, e, hp, hq⟩
    obtain rfl : φ = ψ := G.reg (G.d i) e
    exact hp.trans_eq hq
  · exact ⟨_, (G.D i).obj.cellBot y, ObjectProperty.homMk ((G.D i).obj.incl y),
      ObjectProperty.homMk ((G.D i).obj.incl y), fun z => z.2, rfl, h, rfl⟩

lemma κ_mono (i : Fin G.k) : Monotone (G.κ i) := fun _ _ h => (G.κ_le_iff i).2 h

lemma κ_injective (i : Fin G.k) : Function.Injective (G.κ i) := fun _ _ e =>
  le_antisymm ((G.κ_le_iff i).1 e.le) ((G.κ_le_iff i).1 e.ge)

/-- **The generators are glued along up-sets.** -/
lemma κ_upset {i : Fin G.k} {x : (G.C i).X} {q : G.P} (h : G.κ i x ≤ q) :
    ∃ y, x ≤ y ∧ G.κ i y = q := by
  induction q using Antisymmetrization.ind with
  | _ a =>
    obtain ⟨B, b₀, φ, ψ, -, e, hp, hq⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.1 h
    refine ⟨φ.hom.1 b₀, hp, ?_⟩
    rw [G.κ_triple φ ψ e b₀, hq]
    rfl

/-! #### Simplices and frames -/

/-- The simplices of the glued complex: the images of simplices of the generators. -/
def IsSimp {m : ℕ} (y : Fin (m + 1) → G.P) : Prop :=
  ∃ i, ∃ v : Fin (m + 1) → (G.C i).X, (G.C i).K.IsSimplex v ∧ G.κ i ∘ v = y

/-- **Simplices and frames agree on overlaps of the generators.** -/
theorem transfer {i j : Fin G.k} {m : ℕ} {v : Fin (m + 1) → (G.C i).X}
    {w : Fin (m + 1) → (G.C j).X} (hv : (G.C i).K.IsSimplex v) (hvw : G.κ i ∘ v = G.κ j ∘ w) :
    ∃ hw : (G.C j).K.IsSimplex w, (G.C j).F.fr w hw = (G.C i).F.fr v hv := by
  have hc : IsChain (· ≤ ·) (range v) := (((G.C i).isFace_iff _).1 ⟨m, v, hv, rfl⟩).2
  obtain ⟨_, ⟨l₀, rfl⟩, hl₀⟩ := exists_le_of_isChain (range_nonempty v) hc
  have hl₀ : ∀ l, v l₀ ≤ v l := fun l => hl₀ _ ⟨l, rfl⟩
  have hκ : ∀ l, G.κ i (v l) = G.κ j (w l) := fun l => congrFun hvw l
  obtain ⟨B, b₀, φ, ψ, hb₀, e, -, hq⟩ := (G.κ_eq_iff.1 (hκ l₀)).1
  have hφψ := G.κ_triple φ ψ e
  have hφ₀ : φ.hom.1 b₀ = v l₀ := G.κ_injective i (by rw [hφψ, hq, hκ])
  have hr : ∀ l, ∃ b, φ.hom.1 b = v l := fun l =>
    FaceCplx.mem_range_of_le φ.hom (hφ₀.trans_le (hl₀ l))
  choose v' hv' using hr
  have hw' : ∀ l, ψ.hom.1 (v' l) = w l := fun l =>
    G.κ_injective j (by rw [← hφψ, hv', hκ])
  have ev : φ.hom.1 ∘ v' = v := funext hv'
  have ew : ψ.hom.1 ∘ v' = w := funext hw'
  have hφi := φ.hom.2.injective B.property
  have hψi := ψ.hom.2.injective B.property
  have hv₀ : (G.C i).K.IsSimplex (φ.hom.1 ∘ v') := by rw [ev]; exact hv
  have hB := (FrCellComplex.isSimplex_iff_of_injective B.property (G.isCell i) φ.hom.2.1 hφi
    v').1 hv₀
  have hw₀ := (FrCellComplex.isSimplex_iff_of_injective B.property (G.isCell j) ψ.hom.2.1 hψi
    v').2 hB
  have hw : (G.C j).K.IsSimplex w := by rw [← ew]; exact hw₀
  refine ⟨hw, ?_⟩
  calc (G.C j).F.fr w hw = (G.C j).F.fr (ψ.hom.1 ∘ v') hw₀ := ((G.C j).F.fr_congr hw₀ ew).symm
    _ = B.obj.toCplx.F.fr v' hB :=
      FrCellComplex.fr_eq_of_injective B.property (G.isCell j) ψ.hom.2.1 hψi hB hw₀
    _ = (G.C i).F.fr (φ.hom.1 ∘ v') hv₀ :=
      (FrCellComplex.fr_eq_of_injective B.property (G.isCell i) φ.hom.2.1 hφi hB hv₀).symm
    _ = (G.C i).F.fr v hv := (G.C i).F.fr_congr hv₀ ev

/-- The ordered simplicial complex of the glued complex. -/
def K : OrdComplex G.P where
  IsSimplex y := G.IsSimp y
  injective := by
    rintro m _ ⟨i, v, hv, rfl⟩
    exact (G.κ_injective i).comp ((G.C i).K.injective hv)
  face := by
    rintro m j _ ⟨i, v, hv, rfl⟩ f
    exact ⟨i, v ∘ f, (G.C i).K.face hv f, rfl⟩
  vertex p := by
    obtain ⟨i, x, rfl⟩ := G.exists_κ p
    exact ⟨i, fun _ => x, (G.C i).K.vertex x, rfl⟩
  ordered := by
    rintro m _ _ ⟨i, v, hv, rfl⟩ ⟨j, w, hw, rfl⟩ hr
    have : ∀ l, ∃ l', G.κ i (v l') = G.κ j (w l) := fun l => by
      have : G.κ j (w l) ∈ range (G.κ i ∘ v) := by rw [hr]; exact ⟨l, rfl⟩
      exact this
    choose c hc using this
    have hc' : G.κ i ∘ (v ∘ c) = G.κ j ∘ w := funext hc
    obtain ⟨hw', -⟩ := G.transfer hw hc'.symm
    have hvc : v ∘ c = v := (G.C i).K.ordered hw' hv (by
      apply (G.κ_injective i).image_injective
      rw [← range_comp, ← range_comp, hc', hr])
    calc G.κ i ∘ v = G.κ i ∘ (v ∘ c) := by rw [hvc]
      _ = G.κ j ∘ w := hc'

lemma isSimplex_iff {m : ℕ} {y : Fin (m + 1) → G.P} : G.K.IsSimplex y ↔ G.IsSimp y := Iff.rfl

/-- The frame of a simplex of the glued complex. -/
def fr {m : ℕ} (y : Fin (m + 1) → G.P) (hy : G.IsSimp y) : EmbFrame n m :=
  (G.C hy.choose).F.fr hy.choose_spec.choose hy.choose_spec.choose_spec.1

lemma fr_eq {m : ℕ} {y : Fin (m + 1) → G.P} (hy : G.IsSimp y) {i : Fin G.k}
    {v : Fin (m + 1) → (G.C i).X} (hv : (G.C i).K.IsSimplex v) (e : G.κ i ∘ v = y) :
    G.fr y hy = (G.C i).F.fr v hv :=
  (G.transfer hv (e.trans hy.choose_spec.choose_spec.2.symm)).2

/-- The framing of the glued complex. -/
def F : Framing G.K n where
  fr y hy := G.fr y hy
  restrict y hy f := by
    obtain ⟨hv, e⟩ := hy.choose_spec.choose_spec
    rw [G.fr_eq (G.K.face hy f) ((G.C _).K.face hv f) (congrArg (· ∘ ⇑f) e), (G.C _).F.restrict]
    rfl

theorem isFace_iff (σ : Set G.P) : G.K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ := by
  constructor
  · rintro ⟨m, _, ⟨i, v, hv, rfl⟩, rfl⟩
    have := ((G.C i).isFace_iff _).1 ⟨m, v, hv, rfl⟩
    refine ⟨range_nonempty _, ?_⟩
    rw [range_comp]
    exact this.2.image_of_map_rel _ _ _ fun _ _ h => G.κ_mono i h
  · rintro ⟨hne, hc⟩
    obtain ⟨a, ha, hmin⟩ := exists_le_of_isChain hne hc
    obtain ⟨i, x, rfl⟩ := G.exists_κ a
    have hsub : σ ⊆ range (G.κ i) := fun s hs => by
      obtain ⟨y, -, e⟩ := G.κ_upset (hmin s hs)
      exact ⟨y, e⟩
    have hσ : G.κ i '' (G.κ i ⁻¹' σ) = σ := image_preimage_eq_of_subset hsub
    obtain ⟨m, v, hv, hr⟩ := ((G.C i).isFace_iff (G.κ i ⁻¹' σ)).2
      ⟨⟨x, ha⟩, fun a ha b hb hab => (hc ha hb fun e => hab (G.κ_injective i e)).imp
        (G.κ_le_iff i).1 (G.κ_le_iff i).1⟩
    exact ⟨m, G.κ i ∘ v, ⟨i, v, hv, rfl⟩, by rw [range_comp, hr, hσ]⟩

lemma isSimplex_comp_iff (i : Fin G.k) {m : ℕ} (v : Fin (m + 1) → (G.C i).X) :
    G.K.IsSimplex (G.κ i ∘ v) ↔ (G.C i).K.IsSimplex v :=
  ⟨fun ⟨_, _, hw, e⟩ => (G.transfer hw e).1, fun h => ⟨i, v, h, rfl⟩⟩

lemma isSimplex_pair_iff (i : Fin G.k) (a b : (G.C i).X) :
    G.K.IsSimplex ![G.κ i a, G.κ i b] ↔ (G.C i).K.IsSimplex ![a, b] := by
  rw [← comp_vec_pair]
  exact G.isSimplex_comp_iff i _

lemma lab_eq (i : Fin G.k) {a b : (G.C i).X} (h : G.K.IsSimplex ![G.κ i a, G.κ i b])
    (h' : (G.C i).K.IsSimplex ![a, b]) : G.F.lab h = (G.C i).F.lab h' := by
  show G.fr _ h 0 = (G.C i).F.fr _ h' 0
  rw [G.fr_eq h h' (comp_vec_pair _ _ _)]

/-- The closed cells of the glued complex are those of the generators. -/
def iciIso (i : Fin G.k) (x : (G.C i).X) : Ici x ≃o Ici (G.κ i x) where
  toEquiv := Equiv.ofBijective (fun z => ⟨G.κ i z, (G.κ_le_iff i).2 z.2⟩)
    ⟨fun _ _ e => Subtype.ext (G.κ_injective i (congrArg Subtype.val e)), fun q => by
      obtain ⟨y, hy, e⟩ := G.κ_upset q.2
      exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
  map_rel_iff' := G.κ_le_iff i

lemma κ_iciIso_symm (i : Fin G.k) (x : (G.C i).X) (z : Ici (G.κ i x)) :
    G.κ i ((G.iciIso i x).symm z).1 = z.1 :=
  congrArg Subtype.val ((G.iciIso i x).apply_symm_apply z)

/-- **The glued framed regular cell complex.** -/
def cplx : FrCellComplex.{u} n where
  X := G.P
  plCellular := IsPLCellular.of_Ici fun p => by
    obtain ⟨i, x, rfl⟩ := G.exists_κ p
    exact IsPLCellular.of_orderIso (G.iciIso i x) ((G.C i).plCellular.Ici x)
  K := G.K
  isFace_iff := G.isFace_iff
  F := G.F
  cell p := by
    obtain ⟨i, x, rfl⟩ := G.exists_κ p
    let e : Ici (G.κ i x) ≃ Ici x := (G.iciIso i x).symm.toEquiv
    have hκe : ∀ z, G.κ i (e z).1 = z.1 := G.κ_iciIso_symm i x
    have hv : ∀ {m : ℕ} (y : Fin (m + 1) → Ici (G.κ i x)),
        G.κ i ∘ (Subtype.val ∘ (e ∘ y)) = Subtype.val ∘ y := fun y => funext fun l => hκe (y l)
    refine IsCombFlat.of_equiv e (fun y => ?_) (fun a b hab hab' => ?_) ((G.C i).cell x)
    · show G.K.IsSimplex (Subtype.val ∘ y) ↔ (G.C i).K.IsSimplex (Subtype.val ∘ (e ∘ y))
      rw [← hv, G.isSimplex_comp_iff]
    · rw [Framing.lab_induce _ _ hab (OrdComplex.isSimplex_induce_pair.1 hab),
        Framing.lab_induce _ _ hab' (OrdComplex.isSimplex_induce_pair.1 hab'),
        G.F.lab_congr _ (hκe a).symm (hκe b).symm]
      exact G.lab_eq i _ _

lemma cplx_isSimplex_pair_iff (i : Fin G.k) (a b : (G.C i).X) :
    G.cplx.K.IsSimplex ![G.κ i a, G.κ i b] ↔ (G.C i).K.IsSimplex ![a, b] :=
  G.isSimplex_pair_iff i a b

lemma cplx_lab_eq (i : Fin G.k) {a b : (G.C i).X} (h : G.cplx.K.IsSimplex ![G.κ i a, G.κ i b])
    (h' : (G.C i).K.IsSimplex ![a, b]) : G.cplx.F.lab h = (G.C i).F.lab h' :=
  G.lab_eq i h h'

/-- **The generators are faces of the glued complex.** -/
theorem isFinalVecMap_κ (i : Fin G.k) : FrCellComplex.IsFinalVecMap (C := G.C i) (D := G.cplx) (G.κ i) := by
  refine ⟨⟨G.κ_mono i, fun x => ?_⟩, fun x => Or.inr fun a b hab hx => ?_⟩
  · ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (G.κ_le_iff i).2 hy
    · intro hq
      obtain ⟨y, hy, e⟩ := G.κ_upset (show G.κ i x ≤ q from hq)
      exact ⟨y, hy, e⟩
  · have h' := (G.cplx_isSimplex_pair_iff i a b).2 hab
    refine ⟨h', ⟨hx.1.imp (congrArg _) (congrArg _), (G.κ_le_iff i).2 hx.2.1,
      (G.κ_le_iff i).2 hx.2.2.1, fun c d hcd hc hd => ?_⟩, G.cplx_lab_eq i h' hab⟩
    obtain ⟨c', -, rfl⟩ := G.κ_upset hc
    obtain ⟨d', -, rfl⟩ := G.κ_upset hd
    have hcd' := (G.cplx_isSimplex_pair_iff i c' d').1 hcd
    rw [G.cplx_lab_eq i hcd hcd', G.cplx_lab_eq i h' hab]
    exact hx.2.2.2 hcd' ((G.κ_le_iff i).1 hc) ((G.κ_le_iff i).1 hd)

/-- The glued complex with face maps. -/
def glued : FaceCplx.{u} n := ⟨G.cplx⟩

/-- The inclusion of the `i`-th generator, as a face map. -/
def ι (i : Fin G.k) : (G.D i).obj ⟶ G.glued :=
  ⟨G.κ i, FrCellComplex.isFaceMap_of_injective (G.isFinalVecMap_κ i) (G.κ_injective i)⟩

/-! #### The nerve of the glued complex -/

/-- The face map of an element of the presheaf. -/
def toHom (B : FaceCell.{u} n) (b : G.X.obj (op B)) : B.obj ⟶ G.glued :=
  (G.gen B b).choose_spec.choose.hom ≫ G.ι (G.gen B b).choose

lemma toHom_eq {B : FaceCell.{u} n} {i : Fin G.k} (F : B ⟶ G.D i) :
    G.toHom B (G.X.map F.op (G.d i)) = F.hom ≫ G.ι i :=
  FaceCplx.hom_ext fun b =>
    G.κ_triple _ F (G.gen B (G.X.map F.op (G.d i))).choose_spec.choose_spec b

lemma toHom_naturality {B B' : FaceCell.{u} n} (H : B' ⟶ B) (b : G.X.obj (op B)) :
    G.toHom B' (G.X.map H.op b) = H.hom ≫ G.toHom B b := by
  obtain ⟨i, F, rfl⟩ := G.gen B b
  rw [← G.map_comp_op, G.toHom_eq, G.toHom_eq]
  rfl

lemma toHom_injective (B : FaceCell.{u} n) : Function.Injective (G.toHom B) := by
  intro b b' h
  obtain ⟨i, F, rfl⟩ := G.gen B b
  obtain ⟨j, F', rfl⟩ := G.gen B b'
  rw [G.toHom_eq, G.toHom_eq] at h
  have hκ : ∀ a, G.κ i (F.hom.1 a) = G.κ j (F'.hom.1 a) := fun a =>
    congrFun (congrArg Subtype.val h) a
  obtain ⟨β, hβ⟩ := B.property
  obtain ⟨B'', b₀, φ, ψ, hb₀, e, -, hq⟩ := (G.κ_eq_iff.1 (hκ β)).1
  have hq : ψ.hom.1 b₀ = F'.hom.1 β := hq
  have hφ₀ : φ.hom.1 b₀ = F.hom.1 β :=
    G.κ_injective i (by rw [G.κ_triple φ ψ e, hq, hκ])
  obtain ⟨χ, hχ⟩ := FaceCplx.exists_factor φ F fun a =>
    FaceCplx.mem_range_of_le φ.hom (hφ₀.trans_le (F.hom.2.1.1.1 (hβ a)))
  obtain ⟨χ', hχ'⟩ := FaceCplx.exists_factor ψ F' fun a =>
    FaceCplx.mem_range_of_le ψ.hom (hq.trans_le (F'.hom.2.1.1.1 (hβ a)))
  have : χ = χ' := by
    refine ObjectProperty.hom_ext _ (FaceCplx.hom_ext fun a => ?_)
    have e₁ : φ.hom.1 (χ.hom.1 a) = F.hom.1 a := congrArg (fun f => f.hom.1 a) hχ
    have e₂ : ψ.hom.1 (χ'.hom.1 a) = F'.hom.1 a := congrArg (fun f => f.hom.1 a) hχ'
    have h₁ : G.κ i (φ.hom.1 (χ.hom.1 a)) = G.κ i (φ.hom.1 (χ'.hom.1 a)) := by
      rw [G.κ_triple φ ψ e (χ'.hom.1 a), e₁, e₂, hκ]
    exact φ.hom.2.injective B''.property (G.κ_injective i h₁)
  subst this
  rw [← hχ, ← hχ', G.map_comp_op, G.map_comp_op, e]

lemma toHom_surjective (B : FaceCell.{u} n) : Function.Surjective (G.toHom B) := by
  intro Φ
  obtain ⟨β, hβ⟩ := B.property
  obtain ⟨i, x, hx⟩ := G.exists_κ (Φ.1 β)
  have hc : ∀ z : ((G.C i).subcell x).X, Φ.1 β ≤ G.κ i z.1 := fun z =>
    hx ▸ (G.κ_le_iff i).2 z.2
  have hψ := G.cplx.isFinalVecMap_corestrict (((G.C i).isFinalVecMap_val x).comp (G.isFinalVecMap_κ i)) hc
  have hφ := G.cplx.isFinalVecMap_corestrict Φ.2.1 fun a => Φ.2.1.1.1 (hβ a)
  obtain ⟨χ, hχ, eχ⟩ := FrCellComplex.exists_factor ⟨_, ((G.C i).subcell_bot x)⟩
    ⟨_, G.cplx.subcell_bot (Φ.1 β)⟩ hψ
    (fun a b e => Subtype.ext (G.κ_injective i (congrArg Subtype.val e))) hφ fun a => by
      obtain ⟨y, hy, e⟩ := G.κ_upset (hx ▸ Φ.2.1.1.1 (hβ a) : G.κ i x ≤ Φ.1 a)
      exact ⟨⟨y, hy⟩, Subtype.ext e⟩
  have he : ∀ a, G.κ i (χ a).1 = Φ.1 a := fun a => congrArg Subtype.val (congrFun eχ a)
  let F : B ⟶ G.D i := ObjectProperty.homMk ⟨Subtype.val ∘ χ,
    FrCellComplex.isFaceMap_of_injective (hχ.comp ((G.C i).isFinalVecMap_val x)) fun a a' h' =>
      Φ.2.injective B.property (by rw [← he, ← he]; exact congrArg (G.κ i) h')⟩
  refine ⟨G.X.map F.op (G.d i), ?_⟩
  rw [G.toHom_eq]
  exact FaceCplx.hom_ext he

/-- **The nerve of the glued complex is the presheaf.** -/
def nerveIso : (FaceCplx.nerve n).obj G.glued ≅ G.X :=
  (NatIso.ofComponents (fun B => (Equiv.ofBijective (G.toHom B.unop)
    ⟨G.toHom_injective _, G.toHom_surjective _⟩).toIso) fun {B B'} H => by
      ext b
      exact G.toHom_naturality H.unop b).symm

end GlueData

/-! ### The equivalence -/

namespace FaceCplx

variable {n : ℕ}

instance (n : ℕ) : (regNerve.{u} n).EssSurj where
  mem_essImage Y := by
    obtain ⟨k, D, d, hgen⟩ := Y.property.2
    let G : GlueData.{u} n := ⟨Y.obj, k, D, d, Y.property.1, hgen⟩
    exact ⟨G.glued, ⟨ObjectProperty.isoMk _ G.nerveIso⟩⟩

instance (n : ℕ) : (regNerve.{u} n).IsEquivalence where

/-- **Framed regular cell complexes are regular presheaves on framed regular cells**, by the
nerve. -/
def nerveEquivalence (n : ℕ) : FaceCplx.{u} n ≌ RegCellPsh.{u} n :=
  (regNerve n).asEquivalence

/-- **Framed regular cell complexes are regular block sets** (DD Thm 3.3). -/
def blockSetEquivalence (n : ℕ) : FaceCplx.{u} n ≌ RegBlockSet.{u} n :=
  (nerveEquivalence n).trans (regBlockCellEquivalence n).symm

end FaceCplx

end FCT.Geometry
