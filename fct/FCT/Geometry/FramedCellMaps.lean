module

public import FCT.Geometry.TrussCells
public import FCT.Geometry.ClosedBundle
public import FCT.Truss.TowerCoarsening

/-!
# Framed cellular maps and singular truss maps

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.3 and §3.2.

* `IsCellularMap`: cellular maps of cellular posets (Def 1.211, *upper-closure preserving*
  poset maps), with identities and composites.
* `FrCellComplex.IsFinalVec`: the **final frame vectors** of a cell `x` (Term 1.235): the vectors of
  the closed cell `Ici x` through `x` whose label is the top label of the cell.
* **`FrCellComplex.IsFramedCellMap`**: **framed cellular maps** (Def 1.239, Def 1.257): cellular maps which,
  on every cell, either preserve the final frame vectors with their labels and orientations, or send
  them to a point.
* `FrCellComplex.IsFinalVecMap`: framed cellular maps sending preserved final frame vectors to final frame vectors
  of the image cell.  These compose (`IsFinalVecMap.comp`) and imply framed cellularity
  (`IsFinalVecMap.isFramedCellMap`).
* `OneTrussStr.Hom.exists_apply_eq`: a 1-truss map takes every value between its values at two
  elements on the frame interval between them.
* `STower.IsSingMap`: **singular maps of towers** (levelwise bundle maps, fibrewise singular),
  with identities and composites.
* **`STower.IsSingMap.image_Ici`**: a singular map of closed towers is cellular, it maps every
  closed cell onto the closed cell of the image.
* `STower.Partners`, **`STower.exists_partners`**, `STower.Partners.unique`: every element of a
  closed truss over a point is a point or has exactly two final-vector partners, joined to it by vectors
  of the top label of its closed cell (DD Cor 3.26 for closed trusses), and these are its
  final frame vectors in the gradient framing (`STower.Partners.eq_of_isFinalVec`).
* **`STower.IsSingMap.isFinalVecMap`**: the gradient of a singular map of closed trusses is a final-vector
  map, in particular a framed cellular map (DD Constr 3.34).
* The categories `FrCellComplex n` (final-vector maps), `FlFrCellComplex n` (combinatorially flat complexes) and
  `ClTruss n` (closed trusses over a point and singular maps), and the faithful **proframed complex
  translation functor** `ClTruss.gradCell : ClTruss n ⥤ FrCellComplex n` (DD Constr 3.33–3.34), with its lift
  `ClTruss.flGradCell` to combinatorially flat complexes.

**Final-vector maps and DD's framed cellular maps.**  The morphisms of the cell category are the final-vector
maps.  DD Def 1.239 and Def 1.257 ask of a cellular map that on each cell it either collapses the
final frame vectors to a point or restricts to a framed isomorphism from the final frame vectors
onto their image; they do not ask that this image be the final frame vectors of the image cell,
which `IsFinalVecMap` adds.  The two notions differ exactly when the kept final frame vectors of a
cell `x`, of label `k`, go to vectors of label `k` through `f x` while the
top label of the cell `f x` is larger than `k`.  For example, in a `3`-framing, map the square
spanned by the first two frame directions onto the bigon spanned by the second and third
directions, collapsing the two edges along the first direction to the two vertices of the bigon
and sending the two other edges to the two edges of the bigon.  This is cellular and framed
cellular in DD's sense: the final frame vectors of the square, of label `2`, go to the two vectors from the
centre of the bigon to its vertices, which have label `2`.  But the final frame vectors of the bigon have label
`3`, so the map is not a final-vector map, and by `STower.IsSingMap.isFinalVecMap` it is not the gradient of a
singular map of trusses: the square is a section cell at the top level and the bigon a spacer
cell.  Thus with DD's literal morphisms the proframed complex translation functor is not full, and the integral of
this map (DD Constr 3.31) is a truss map that is not singular.  Final-vector maps compose
(`IsFinalVecMap.comp`) and the gradient produces final-vector maps; composition of DD's literal framed
cellular maps is not settled here.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u v w

open Set

/-! ### Cellular maps -/

/-- A **cellular map** of cellular posets: a poset map sending every closed cell `Ici x` onto
the closed cell of its image. -/
def IsCellularMap {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] (f : X → Y) :
    Prop :=
  Monotone f ∧ ∀ x, f '' Ici x = Ici (f x)

lemma isCellularMap_id {X : Type u} [PartialOrder X] : IsCellularMap (id : X → X) :=
  ⟨monotone_id, fun _ => image_id _⟩

lemma IsCellularMap.comp {X : Type u} {Y : Type v} {Z : Type w} [PartialOrder X] [PartialOrder Y]
    [PartialOrder Z] {f : X → Y} {g : Y → Z} (hf : IsCellularMap f) (hg : IsCellularMap g) :
    IsCellularMap (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x => by rw [image_comp, hf.2, hg.2]; rfl⟩

/-! ### Final frame vectors and framed cellular maps -/

namespace FrCellComplex

variable {n : ℕ} (C D E : FrCellComplex.{u} n)

/-- A **final frame vector** of the cell `x` (DD Term 1.235): a vector of the closed cell `Ici x`
through `x` whose label is the top label of the cell. -/
def IsFinalVec (x : C.X) {a b : C.X} (h : C.K.IsSimplex ![a, b]) : Prop :=
  (a = x ∨ b = x) ∧ x ≤ a ∧ x ≤ b ∧
    ∀ ⦃c d : C.X⦄ (h' : C.K.IsSimplex ![c, d]), x ≤ c → x ≤ d → C.F.lab h' ≤ C.F.lab h

variable {C D E}

/-- A **framed cellular map** of framed regular cell complexes (DD Def 1.257): a cellular map which, on
every cell, either sends the final frame vectors to vectors with the same labels (a framed isomorphism
of the complex of final frame vectors onto its image), or sends them to a point. -/
def IsFramedCellMap (f : C.X → D.X) : Prop :=
  IsCellularMap f ∧ ∀ x : C.X,
    (∀ ⦃a b : C.X⦄ (h : C.K.IsSimplex ![a, b]), C.IsFinalVec x h → f a = f b) ∨
    (∀ ⦃a b : C.X⦄ (h : C.K.IsSimplex ![a, b]), C.IsFinalVec x h →
      ∃ h' : D.K.IsSimplex ![f a, f b], D.F.lab h' = C.F.lab h)

/-- A framed cellular map **sending preserved final frame vectors to final frame vectors** of the image
cell. -/
def IsFinalVecMap (f : C.X → D.X) : Prop :=
  IsCellularMap f ∧ ∀ x : C.X,
    (∀ ⦃a b : C.X⦄ (h : C.K.IsSimplex ![a, b]), C.IsFinalVec x h → f a = f b) ∨
    (∀ ⦃a b : C.X⦄ (h : C.K.IsSimplex ![a, b]), C.IsFinalVec x h →
      ∃ h' : D.K.IsSimplex ![f a, f b], D.IsFinalVec (f x) h' ∧ D.F.lab h' = C.F.lab h)

lemma IsFinalVecMap.isFramedCellMap {f : C.X → D.X} (hf : IsFinalVecMap f) : IsFramedCellMap f :=
  ⟨hf.1, fun x => (hf.2 x).imp id fun h a b hab hx => by
    obtain ⟨h', -, e⟩ := h hab hx
    exact ⟨h', e⟩⟩

lemma isFinalVecMap_id : IsFinalVecMap (C := C) (D := C) id :=
  ⟨isCellularMap_id, fun _ => Or.inr fun _ _ h hx => ⟨h, hx, rfl⟩⟩

lemma isFramedCellMap_id : IsFramedCellMap (C := C) (D := C) id :=
  isFinalVecMap_id.isFramedCellMap

/-- **Final-vector maps compose.** -/
theorem IsFinalVecMap.comp {f : C.X → D.X} {g : D.X → E.X} (hf : IsFinalVecMap f) (hg : IsFinalVecMap g) :
    IsFinalVecMap (g ∘ f) := by
  refine ⟨hf.1.comp hg.1, fun x => ?_⟩
  rcases hf.2 x with h | h
  · exact Or.inl fun a b hab hx => congrArg g (h hab hx)
  rcases hg.2 (f x) with h' | h'
  · exact Or.inl fun a b hab hx => by
      obtain ⟨hab', hx', -⟩ := h hab hx
      exact h' hab' hx'
  · exact Or.inr fun a b hab hx => by
      obtain ⟨hab', hx', e⟩ := h hab hx
      obtain ⟨hab'', hx'', e'⟩ := h' hab' hx'
      exact ⟨hab'', hx'', e'.trans e⟩

end FrCellComplex

end FCT.Geometry

/-! ### Intermediate values of 1-truss maps -/

namespace FCT.Truss.OneTrussStr

universe u v

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S}

/-- **A 1-truss map takes every intermediate value**: a value frame-between the values at `s ≼ s'`
is taken on the frame interval between `s` and `s'`. -/
theorem Hom.exists_apply_eq (φ : Hom X Y) {s s' : T} (hss : X.FLE s s') {b : S}
    (h1 : Y.FLE (φ.toFun s) b) (h2 : Y.FLE b (φ.toFun s')) :
    ∃ a, X.FLE s a ∧ X.FLE a s' ∧ φ.toFun a = b := by
  have := X.finite
  let M : Set T := {a | X.FLE s a ∧ X.FLE a s' ∧ Y.FLE (φ.toFun a) b}
  obtain ⟨a₀, ⟨h₁, h₂, h₃⟩, hmax⟩ := Set.exists_max_image M X.toFr (Set.toFinite M)
    ⟨s, X.fLE_refl s, hss, h1⟩
  refine ⟨a₀, h₁, h₂, ?_⟩
  by_contra hne
  have hlt : Y.FLT (φ.toFun a₀) b := Y.fLT_of_fLE_of_ne h₃ hne
  have ha₀ : X.FLT a₀ s' := X.fLT_of_fLE_of_ne h₂ fun e => hne (Y.fLE_antisymm' h₃ (e ▸ h2))
  obtain ⟨a₁, hcov, ha₁⟩ := X.exists_fCov_of_fLT ha₀
  have hb : Y.FLT b (φ.toFun a₁) := by
    rcases Y.fLT_or_fLE b (φ.toFun a₁) with h | h
    · exact h
    · exact absurd (hmax a₁ ⟨X.fLE_trans' h₁ (X.fLE_of_fLT (X.fLT_of_fCov hcov)), ha₁, h⟩)
        (X.not_fLE_of_fLT (X.fLT_of_fCov hcov))
  have hne' : φ.toFun a₀ ≠ φ.toFun a₁ := fun e =>
    Y.fLT_irrefl _ (Y.fLT_trans hlt (e ▸ hb))
  have hadj : Y.FAdj (φ.toFun a₀) (φ.toFun a₁) := by
    rcases (X.lt_or_gt_iff_fAdj a₀ a₁).2 (Or.inl hcov) with h | h
    · exact (Y.lt_or_gt_iff_fAdj _ _).1 (Or.inl (lt_of_le_of_ne (φ.face_mono h.le) hne'))
    · exact (Y.lt_or_gt_iff_fAdj _ _).1 (Or.inr (lt_of_le_of_ne (φ.face_mono h.le) hne'.symm))
  rcases hadj with h | h
  · exact h.2 hlt hb
  · exact Y.fLT_irrefl _ (Y.fLT_trans (Y.fLT_of_fCov h) (Y.fLT_trans hlt hb))

end FCT.Truss.OneTrussStr

/-! ### Singular maps of towers -/

namespace FCT.Truss

universe u

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- A map over a base map which is singular on every fibre sends singular elements to singular
elements. -/
lemma dim_eq_zero (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsSingular) {e : F}
    (he : p.dim e = 0) : p'.dim (c.toFun e) = 0 :=
  (Bundle.dim_mk (p := p') ⟨c.toFun e, (c.proj_toFun e).trans rfl⟩).trans (hc _ ⟨e, rfl⟩ he)

/-- Frame monotonicity of a map over a base map, on elements of a fibre. -/
lemma fLE_apply (c : HomOver p p' a) {x : E} {s t : F} (hs : p.proj s = x) (ht : p.proj t = x)
    (h : (p.fibre x).FLE ⟨s, hs⟩ ⟨t, ht⟩) :
    (p'.fibre (a x)).FLE ⟨c.toFun s, (c.proj_toFun s).trans (congrArg a hs)⟩
      ⟨c.toFun t, (c.proj_toFun t).trans (congrArg a ht)⟩ :=
  c.frame_mono x h

end Bundle.HomOver

namespace STower

variable {B : PartOrd.{u}}

/-- **Singular maps of towers**: `IsSingMap T T' f` says that `f` is the top total map of a
levelwise map of towers over `B`, a map of bundles over the map one level down at every level,
singular on every fibre (DD Term 2.186, Rmk 2.188). -/
def IsSingMap : {n : ℕ} → {F F' : PartOrd.{u}} → STower B n F → STower B n F' →
    (F →o F') → Prop
  | 0, _, _, base, base, f => f = OrderHom.id
  | _ + 1, _, _, snoc T p, snoc T' p', f =>
    ∃ a, IsSingMap T T' a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ ∀ x, (c.fib x).IsSingular

lemma IsSingMap.id {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.IsSingMap T OrderHom.id := by
  induction T with
  | base => rfl
  | snoc T p ih => exact ⟨_, ih, Bundle.HomOver.id p, rfl, fun _ _ h => h⟩

lemma IsSingMap.comp : {n : ℕ} → {F F' F'' : PartOrd.{u}} → {T : STower B n F} →
    {T' : STower B n F'} → {T'' : STower B n F''} → {f : F →o F'} → {g : F' →o F''} →
    T.IsSingMap T' f → T'.IsSingMap T'' g → T.IsSingMap T'' (g.comp f)
  | 0, _, _, _, base, base, base, f, g, hf, hg => by
    change f = OrderHom.id at hf
    change g = OrderHom.id at hg
    subst hf hg
    rfl
  | _ + 1, _, _, _, snoc T p, snoc T' p', snoc T'' p'', _, _, hf, hg => by
    obtain ⟨a, ha, c, hc, hcs⟩ := hf
    obtain ⟨b, hb, d, hd, hds⟩ := hg
    subst hc hd
    exact ⟨b.comp a, ha.comp hb, c.comp d, rfl, fun x s hs => hds (a x) _ (hcs x s hs)⟩

/-- **A singular map of closed towers is cellular**: it maps every closed cell `Ici x` onto the
closed cell `Ici (f x)`. -/
theorem IsSingMap.image_Ici : {n : ℕ} → {F F' : PartOrd.{u}} → {T : STower B n F} →
    {T' : STower B n F'} → {f : F →o F'} → T.IsSingMap T' f → T.IsFibClosed →
    T'.IsFibClosed → ∀ x, f '' Set.Ici x = Set.Ici (f x)
  | 0, _, _, base, base, f, hf, _, _, x => by
    change f = OrderHom.id at hf
    subst hf
    exact Set.image_id _
  | _ + 1, F, _, snoc T p, snoc T' p', _, hf, hT, hT', x => by
    obtain ⟨g, hg, c, hc, hcs⟩ := hf
    subst hc
    refine subset_antisymm (Set.image_subset_iff.2 fun y hy => c.toFun.monotone hy)
      fun y' hy' => ?_
    have hy'' : g (p.proj x) ≤ p'.proj y' := (c.proj_toFun x).symm.trans_le (p'.proj.monotone hy')
    obtain ⟨z, hz, hgz⟩ := (hg.image_Ici hT.1 hT'.1 (p.proj x)).symm.subset hy''
    have hxz : p.proj x ≤ z := hz
    have hcz : ∀ e, p.proj e = z → p'.proj (c.toFun e) = p'.proj y' := fun e he => by
      rw [c.proj_toFun, he, hgz]
    /- Over a singular element of the target fibre, the element above is unique. -/
    have key : ∀ e, p.proj e = z → x ≤ e → p'.dim (c.toFun x) = 0 → c.toFun e = y' :=
      fun e he hxe hd => by
        have hu := Bundle.existsUnique_up hT'.2 hd (p'.proj.monotone hy')
        exact hu.unique ⟨hcz e he, c.toFun.monotone hxe⟩ ⟨rfl, hy'⟩
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim x) with hx | hx
    · obtain ⟨h₁, h₂⟩ := Bundle.up_spec hT.2 hx hxz
      exact ⟨_, h₂, key _ h₁ h₂ (c.dim_eq_zero hcs hx)⟩
    obtain ⟨σ, σ', hσ, hσ', hxσ, hxσ', hσd, hσd'⟩ :=
      OneTrussStr.exists_neighbours (hT.2 (p.proj x)) (a := ⟨x, rfl⟩) hx
    have hσd₀ : p.dim σ.1 = 0 := by rw [Bundle.dim_mk]; exact hσd
    have hσd₀' : p.dim σ'.1 = 0 := by rw [Bundle.dim_mk]; exact hσd'
    have hσz : p.proj σ.1 ≤ z := σ.2.symm ▸ hxz
    have hσz' : p.proj σ'.1 ≤ z := σ'.2.symm ▸ hxz
    obtain ⟨hs₁, hs₂⟩ := Bundle.up_spec hT.2 hσd₀ hσz
    obtain ⟨hs₁', hs₂'⟩ := Bundle.up_spec hT.2 hσd₀' hσz'
    have hxs : x ≤ p.up σ.1 z := (show x ≤ σ.1 from hxσ.le).trans hs₂
    have hxs' : x ≤ p.up σ'.1 z := (show x ≤ σ'.1 from hxσ'.le).trans hs₂'
    rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim (c.toFun x)) with hfx | hfx
    · exact ⟨_, hxs, key _ hs₁ hxs hfx⟩
    /- The regular case: `y'` lies between the sheets of the images of the neighbours of `x`,
    and these sheets are the images of the sheets of the neighbours. -/
    let x₀ : {e : F // p.proj e = p.proj x} := ⟨x, rfl⟩
    have hcx : ∀ s : {e : F // p.proj e = p.proj x},
        p'.proj (c.toFun s.1) = g (p.proj x) := fun s => (c.proj_toFun _).trans (congrArg g s.2)
    let φ := c.fib (p.proj x)
    have hcσ : (p'.fibre (g (p.proj x))).FCov (φ.toFun σ) (φ.toFun x₀) := by
      have hfr := c.frame_mono _ ((p.fibre _).fLE_of_fLT ((p.fibre _).fLT_of_fCov hσ))
      have hlt : φ.toFun x₀ < φ.toFun σ := lt_of_le_of_ne (φ.face_mono hxσ.le) fun e => by
        have := hcs _ σ hσd
        rw [← e] at this
        have h0 : p'.dim (c.toFun x) = 0 := (Bundle.dim_mk (φ.toFun x₀)).trans this
        rw [h0] at hfx
        exact absurd hfx (by decide)
      rcases ((p'.fibre _).lt_or_gt_iff_fAdj _ _).1 (Or.inl hlt) with h | h
      · exact absurd hfr ((p'.fibre _).not_fLE_of_fLT ((p'.fibre _).fLT_of_fCov h))
      · exact h
    have hcσ' : (p'.fibre (g (p.proj x))).FCov (φ.toFun x₀) (φ.toFun σ') := by
      have hfr := c.frame_mono _ ((p.fibre _).fLE_of_fLT ((p.fibre _).fLT_of_fCov hσ'))
      have hlt : φ.toFun x₀ < φ.toFun σ' := lt_of_le_of_ne (φ.face_mono hxσ'.le) fun e => by
        have := hcs _ σ' hσd'
        rw [← e] at this
        have h0 : p'.dim (c.toFun x) = 0 := (Bundle.dim_mk (φ.toFun x₀)).trans this
        rw [h0] at hfx
        exact absurd hfx (by decide)
      rcases ((p'.fibre _).lt_or_gt_iff_fAdj _ _).1 (Or.inl hlt) with h | h
      · exact h
      · exact absurd hfr ((p'.fibre _).not_fLE_of_fLT ((p'.fibre _).fLT_of_fCov h))
    have hgz' : g (p.proj x) ≤ g z := g.monotone hxz
    have hup : ∀ s : {e : F // p.proj e = p.proj x}, p.dim s.1 = 0 →
        p'.up (c.toFun s.1) (g z) = c.toFun (p.up s.1 z) := fun s hs => by
      have hle : c.toFun s.1 ≤ c.toFun (p.up s.1 z) :=
        c.toFun.monotone (Bundle.up_spec hT.2 hs (s.2.symm ▸ hxz)).2
      have := Bundle.eq_up hT'.2 (c.dim_eq_zero hcs hs) hle
      rw [this, c.proj_toFun, (Bundle.up_spec hT.2 hs (s.2.symm ▸ hxz)).1]
    have hy'z : p'.proj y' = g z := hgz.symm
    obtain ⟨hlo, hhi⟩ := Bundle.fLE_up_of_le hT'.2 hgz' hcσ hcσ' (hcs _ σ hσd) (hcs _ σ' hσd')
      (e := ⟨y', hy'z⟩) hy'
      ((Bundle.up_spec hT'.2 (c.dim_eq_zero hcs hσd₀)
        ((hcx σ).trans_le hgz')).1)
      ((Bundle.up_spec hT'.2 (c.dim_eq_zero hcs hσd₀')
        ((hcx σ').trans_le hgz')).1)
    have hss : (p.fibre z).FLE ⟨_, hs₁⟩ ⟨_, hs₁'⟩ :=
      Bundle.fLE_up hT.2 hxz hσd hσd' ((p.fibre _).fLE_of_fLT ((p.fibre _).fLT_trans
        ((p.fibre _).fLT_of_fCov hσ) ((p.fibre _).fLT_of_fCov hσ'))) hs₁ hs₁'
    let ψ := c.fib z
    obtain ⟨⟨a, ha⟩, ha₁, ha₂, hae⟩ := ψ.exists_apply_eq hss (b := ⟨y', hy'z⟩)
      (by convert hlo using 1; exact Subtype.ext (hup σ hσd₀).symm)
      (by convert hhi using 1; exact Subtype.ext (hup σ' hσd₀').symm)
    refine ⟨a, ?_, congrArg Subtype.val hae⟩
    exact (p.arrow hxz).rel_of_fLE_of_fLE (a := x₀) (b₁ := ⟨_, hs₁⟩) (b₂ := ⟨_, hs₁'⟩)
      (b := ⟨a, ha⟩) hxs hxs' ha₁ ha₂

end STower

end FCT.Truss

/-! ### Final frame vectors of closed trusses -/

namespace FCT.Geometry.CTower

universe u

variable {n : ℕ} {V : Type u} {K : OrdComplex V}

theorem lev_comm : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → (T : CTower n V K) →
    (a b : V) → T.lev a b = T.lev b a
  | _, _, _, nil _ _, _, _ => rfl
  | _, _, _, cons p _ _ T, a, b => by
    rw [lev_cons, lev_cons]
    by_cases h : p a = p b
    · simp only [h, ite_true]
      by_cases h' : a = b
      · simp [h']
      · simp [h', Ne.symm h']
    · simp only [h, Ne.symm h, ite_false, lev_comm T (p a) (p b)]

lemma glab_comm (T : CTower n V K) {a b : V} (h : a ≠ b) : T.glab h = T.glab h.symm := by
  unfold glab
  congr 1
  exact lev_comm T a b

end FCT.Geometry.CTower

namespace FCT.Truss

universe u

open FCT.Geometry

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F] {p : Bundle E F}

/-- Above a singular element of a bundle with closed fibres, nothing else lies over its own base
point. -/
lemma eq_of_le_of_proj_eq (hc : ∀ y, (p.fibre y).IsClosed) {e e' : F} (he : p.dim e = 0)
    (hle : e ≤ e') (hp : p.proj e' = p.proj e) : e' = e :=
  (existsUnique_up hc he le_rfl).unique ⟨hp, hle⟩ ⟨rfl, le_rfl⟩

end Bundle

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- A fibrewise singular map keeps a singular frame neighbour of a regular element whose image is
regular: the image of the predecessor is the predecessor of the image. -/
lemma fCov_left (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsSingular) {x : E}
    {σ x₀ : {e : F // p.proj e = x}} (hσ : (p.fibre x).FCov σ x₀) (hσd : (p.fibre x).dim σ = 0)
    (hx : (p.fibre x).dim x₀ = 1) (hfx : (p'.fibre (a x)).dim ((c.fib x).toFun x₀) = 1) :
    (p'.fibre (a x)).FCov ((c.fib x).toFun σ) ((c.fib x).toFun x₀) := by
  have hxσ : x₀ < σ := OneTrussStr.lt_of_fAdj_of_dim_eq_one (Or.inr hσ) hx
  have hfr := (c.fib x).frame_mono ((p.fibre x).fLE_of_fLT ((p.fibre x).fLT_of_fCov hσ))
  have hlt : (c.fib x).toFun x₀ < (c.fib x).toFun σ :=
    lt_of_le_of_ne ((c.fib x).face_mono hxσ.le) fun e => by
      have := hc x σ hσd
      rw [← e, hfx] at this
      exact absurd this (by decide)
  rcases ((p'.fibre _).lt_or_gt_iff_fAdj _ _).1 (Or.inl hlt) with h | h
  · exact absurd hfr ((p'.fibre _).not_fLE_of_fLT ((p'.fibre _).fLT_of_fCov h))
  · exact h

/-- The image of the successor of a regular element with regular image is the successor of the
image. -/
lemma fCov_right (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsSingular) {x : E}
    {σ x₀ : {e : F // p.proj e = x}} (hσ : (p.fibre x).FCov x₀ σ) (hσd : (p.fibre x).dim σ = 0)
    (hx : (p.fibre x).dim x₀ = 1) (hfx : (p'.fibre (a x)).dim ((c.fib x).toFun x₀) = 1) :
    (p'.fibre (a x)).FCov ((c.fib x).toFun x₀) ((c.fib x).toFun σ) := by
  have hxσ : x₀ < σ := OneTrussStr.lt_of_fAdj_of_dim_eq_one (Or.inl hσ) hx
  have hfr := (c.fib x).frame_mono ((p.fibre x).fLE_of_fLT ((p.fibre x).fLT_of_fCov hσ))
  have hlt : (c.fib x).toFun x₀ < (c.fib x).toFun σ :=
    lt_of_le_of_ne ((c.fib x).face_mono hxσ.le) fun e => by
      have := hc x σ hσd
      rw [← e, hfx] at this
      exact absurd this (by decide)
  rcases ((p'.fibre _).lt_or_gt_iff_fAdj _ _).1 (Or.inl hlt) with h | h
  · exact h
  · exact absurd hfr ((p'.fibre _).not_fLE_of_fLT ((p'.fibre _).fLT_of_fCov h))

end Bundle.HomOver

namespace STower

variable {B : PartOrd.{u}} [Subsingleton B]

lemma glab_snoc_eq {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) {a b : F}
    (h : a ≠ b) (e : p.proj a = p.proj b) : (toCTower (snoc T p)).glab h = Fin.last n :=
  CTower.glab_cons_eq _ _ _ _ _ e

lemma glab_snoc_ne {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) {a b : F}
    (h : a ≠ b) (e : p.proj a ≠ p.proj b) :
    (toCTower (snoc T p)).glab h = ((toCTower T).glab e).castSucc :=
  CTower.glab_cons_ne _ _ _ _ _ e

/-- The `1`-simplices of the ordered nerve: comparable pairs, ordered lexicographically. -/
lemma isSimplex_pair_iff {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) {a b : F} :
    T.cplx.IsSimplex ![a, b] ↔ (a ≤ b ∨ b ≤ a) ∧ T.LexLT a b := by
  rw [cplx_isSimplex, OrdComplex.range_pair]
  constructor
  · rintro ⟨hc, hlt⟩
    refine ⟨?_, by simpa using hlt (show (0 : Fin 2) < 1 by decide)⟩
    by_cases hab : a = b
    · exact Or.inl hab.le
    exact hc (Set.mem_insert a _) (Set.mem_insert_of_mem _ (Set.mem_singleton b)) hab
  · rintro ⟨hc, hl⟩
    refine ⟨?_, fun i j hij => ?_⟩
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · exact hc
      · exact hc.symm
      · exact absurd rfl hne
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hl

/-- **The final-vector partners** `u`, `w` of `x`, with label `k` (DD Cor 3.26 for closed trusses): the
two elements above `x`, before and after it in the lexicographic frame order, joined to `x` by
vectors of label `k`, the top label of the closed cell `Ici x`, and the only elements above
`x` joined to it at that label. -/
structure Partners {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x u w : F) (k : Fin n) :
    Prop where
  lt_u : x < u
  lt_w : x < w
  lex_u : T.LexLT u x
  lex_w : T.LexLT x w
  glab_u : (toCTower T).glab lt_u.ne = k
  glab_w : (toCTower T).glab lt_w.ne = k
  le : ∀ ⦃c d : F⦄, x ≤ c → (h : c < d) → (toCTower T).glab h.ne ≤ k
  uniq : ∀ ⦃v : F⦄ (h : x < v), (toCTower T).glab h.ne = k → v = u ∨ v = w

/-- **Final-vector partners are unique.** -/
theorem Partners.unique {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w u' w' : F}
    {k k' : Fin n} (H : T.Partners x u w k) (H' : T.Partners x u' w' k') :
    u = u' ∧ w = w' ∧ k = k' := by
  have ho := isStrictTotalOrder_lexLT T
  have h₁ : k' ≤ k := H'.glab_u ▸ H.le le_rfl H'.lt_u
  have h₂ : k ≤ k' := H.glab_u ▸ H'.le le_rfl H.lt_u
  have hk : k = k' := le_antisymm h₂ h₁
  subst hk
  refine ⟨?_, ?_, rfl⟩
  · rcases H.uniq H'.lt_u H'.glab_u with e | e
    · exact e.symm
    · subst e
      exact (ho.irrefl _ (ho.trans _ _ _ H'.lex_u H.lex_w)).elim
  · rcases H.uniq H'.lt_w H'.glab_w with e | e
    · subst e
      exact (ho.irrefl _ (ho.trans _ _ _ H.lex_u H'.lex_w)).elim
    · exact e.symm

/-- **The final frame vectors of a regular element** of the top fibre: its two frame neighbours, with the top
label. -/
theorem partners_of_fCov {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) {y : E}
    {σ x₀ σ' : {e : F // p.proj e = y}} (hσ : (p.fibre y).FCov σ x₀)
    (hσ' : (p.fibre y).FCov x₀ σ') (hx : (p.fibre y).dim x₀ = 1) :
    (snoc T p).Partners x₀.1 σ.1 σ'.1 (Fin.last n) where
  lt_u := (OneTrussStr.lt_of_fAdj_of_dim_eq_one (Or.inr hσ) hx : x₀ < σ)
  lt_w := (OneTrussStr.lt_of_fAdj_of_dim_eq_one (Or.inl hσ') hx : x₀ < σ')
  lex_u := Or.inr ⟨y, σ.2, x₀.2, (p.fibre y).fLT_of_fCov hσ⟩
  lex_w := Or.inr ⟨y, x₀.2, σ'.2, (p.fibre y).fLT_of_fCov hσ'⟩
  glab_u := glab_snoc_eq T p _ (x₀.2.trans σ.2.symm)
  glab_w := glab_snoc_eq T p _ (x₀.2.trans σ'.2.symm)
  le _ _ _ _ := Fin.le_last _
  uniq v hv e := by
    have hpv : p.proj x₀.1 = p.proj v := by
      by_contra hne
      rw [glab_snoc_ne T p _ hne] at e
      exact Fin.castSucc_ne_last _ e
    let v₀ : {e : F // p.proj e = y} := ⟨v, hpv.symm.trans x₀.2⟩
    have hlt : x₀ < v₀ := hv
    rcases ((p.fibre y).lt_or_gt_iff_fAdj x₀ v₀).1 (Or.inl hlt) with h | h
    · exact Or.inr (congrArg Subtype.val (CovBy.unique_right (α := (p.fibre y).Fr) h hσ'))
    · exact Or.inl (congrArg Subtype.val (CovBy.unique_left (α := (p.fibre y).Fr) h hσ))

/-- **The final frame vectors of a singular element** of the top fibre are the lift of the final frame vectors of its
projection. -/
theorem Partners.snoc_sing {n : ℕ} {E F : PartOrd.{u}} {T : STower B n E} {p : Bundle E F}
    (hcl : ∀ y, (p.fibre y).IsClosed) {x : F} (hx : p.dim x = 0) {u₀ w₀ : E} {k : Fin n}
    (H : T.Partners (p.proj x) u₀ w₀ k) :
    (snoc T p).Partners x (p.up x u₀) (p.up x w₀) k.castSucc := by
  obtain ⟨hu₁, hu₂⟩ := Bundle.up_spec hcl hx H.lt_u.le
  obtain ⟨hw₁, hw₂⟩ := Bundle.up_spec hcl hx H.lt_w.le
  have hu : p.proj x ≠ p.proj (p.up x u₀) := hu₁.symm ▸ H.lt_u.ne
  have hw : p.proj x ≠ p.proj (p.up x w₀) := hw₁.symm ▸ H.lt_w.ne
  /- Distinct elements above `x` lie over distinct base points. -/
  have hsep : ∀ ⦃c d : F⦄, x ≤ c → x ≤ d → c ≠ d → p.proj c ≠ p.proj d := fun c d hc hd hcd e =>
    hcd ((Bundle.existsUnique_up hcl hx (p.proj.monotone hc)).unique ⟨rfl, hc⟩ ⟨e.symm, hd⟩)
  refine
    { lt_u := lt_of_le_of_ne hu₂ fun e => hu (congrArg p.proj e)
      lt_w := lt_of_le_of_ne hw₂ fun e => hw (congrArg p.proj e)
      lex_u := Or.inl ⟨Ne.symm hu, by rw [hu₁]; exact H.lex_u⟩
      lex_w := Or.inl ⟨hw, by rw [hw₁]; exact H.lex_w⟩
      glab_u := ?_
      glab_w := ?_
      le := fun c d hc hcd => ?_
      uniq := fun v hv e => ?_ }
  · rw [glab_snoc_ne T p _ hu]
    exact congrArg Fin.castSucc (((toCTower T).glab_congr hu rfl hu₁).trans H.glab_u)
  · rw [glab_snoc_ne T p _ hw]
    exact congrArg Fin.castSucc (((toCTower T).glab_congr hw rfl hw₁).trans H.glab_w)
  · have hne := hsep hc (hc.trans hcd.le) hcd.ne
    rw [glab_snoc_ne T p _ hne, Fin.castSucc_le_castSucc_iff]
    exact H.le (p.proj.monotone hc) (lt_of_le_of_ne (p.proj.monotone hcd.le) hne)
  · have hne := hsep le_rfl hv.le hv.ne
    rw [glab_snoc_ne T p _ hne, Fin.castSucc_inj] at e
    have hv' := Bundle.eq_up hcl hx hv.le
    rcases H.uniq (lt_of_le_of_ne (p.proj.monotone hv.le) hne) e with h | h
    · exact Or.inl (hv'.trans (congrArg _ h))
    · exact Or.inr (hv'.trans (congrArg _ h))

/-- **Every element of a closed truss is a point or has final-vector partners** (DD Cor 3.26). -/
theorem exists_partners : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) → T.IsFibClosed →
    ∀ x : F, (∀ v, x ≤ v → v = x) ∨ ∃ u w k, T.Partners x u w k
  | _, _, .base, _, x => Or.inl fun v _ => Subsingleton.elim v x
  | _, _, .snoc T p, hT, x => by
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim x) with hx | hx
    · rcases exists_partners T hT.1 (p.proj x) with h | ⟨u₀, w₀, k, H⟩
      · exact Or.inl fun v hv => Bundle.eq_of_le_of_proj_eq hT.2 hx hv (h _ (p.proj.monotone hv))
      · exact Or.inr ⟨_, _, _, H.snoc_sing hT.2 hx⟩
    · obtain ⟨σ, σ', hσ, hσ', -, -, -, -⟩ :=
        OneTrussStr.exists_neighbours (hT.2 (p.proj x)) (a := ⟨x, rfl⟩) hx
      exact Or.inr ⟨_, _, _, partners_of_fCov T p hσ hσ' hx⟩

/-- **Singular maps keep or collapse final frame vectors**: the final-vector partners of `x` go to `f x`, or to the final-vector
partners of `f x` with the same label (the final-vector part of Constr 3.34). -/
theorem IsSingMap.partners : {n : ℕ} → {F F' : PartOrd.{u}} → {T : STower B n F} →
    {T' : STower B n F'} → {f : F →o F'} → T.IsSingMap T' f → T.IsFibClosed →
    T'.IsFibClosed → ∀ {x u w : F} {k : Fin n}, T.Partners x u w k →
    (f u = f x ∧ f w = f x) ∨ T'.Partners (f x) (f u) (f w) k
  | 0, _, _, base, base, _, _, _, _, _, _, _, k, _ => k.elim0
  | n + 1, F, _, snoc T p, snoc T' p', _, hf, hT, hT', x, u, w, k, H => by
    obtain ⟨g, hg, c, hc, hcs⟩ := hf
    subst hc
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim x) with hx | hx
    · rcases exists_partners T hT.1 (p.proj x) with h | ⟨u₀, w₀, k₀, H₀⟩
      · exact absurd (Bundle.eq_of_le_of_proj_eq hT.2 hx H.lt_u.le
          (h _ (p.proj.monotone H.lt_u.le))) H.lt_u.ne'
      obtain ⟨rfl, rfl, rfl⟩ := (H₀.snoc_sing hT.2 hx).unique H
      have hfx := c.dim_eq_zero hcs hx
      obtain ⟨hu₁, hu₂⟩ := Bundle.up_spec hT.2 hx H₀.lt_u.le
      obtain ⟨hw₁, hw₂⟩ := Bundle.up_spec hT.2 hx H₀.lt_w.le
      have hpu : p'.proj (c.toFun (p.up x u₀)) = g u₀ := by rw [c.proj_toFun, hu₁]
      have hpw : p'.proj (c.toFun (p.up x w₀)) = g w₀ := by rw [c.proj_toFun, hw₁]
      have hpx : p'.proj (c.toFun x) = g (p.proj x) := c.proj_toFun x
      rcases hg.partners hT.1 hT'.1 H₀ with ⟨h₁, h₂⟩ | H₁
      · exact Or.inl ⟨Bundle.eq_of_le_of_proj_eq hT'.2 hfx (c.toFun.monotone hu₂)
          (hpu.trans (h₁.trans hpx.symm)),
          Bundle.eq_of_le_of_proj_eq hT'.2 hfx (c.toFun.monotone hw₂)
          (hpw.trans (h₂.trans hpx.symm))⟩
      · right
        rw [← hpu, ← hpw, ← hpx] at H₁
        have H₂ := H₁.snoc_sing hT'.2 hfx
        rwa [← Bundle.eq_up hT'.2 hfx (c.toFun.monotone hu₂),
          ← Bundle.eq_up hT'.2 hfx (c.toFun.monotone hw₂)] at H₂
    · obtain ⟨σ, σ', hσ, hσ', -, -, hσd, hσd'⟩ :=
        OneTrussStr.exists_neighbours (hT.2 (p.proj x)) (a := ⟨x, rfl⟩) hx
      obtain ⟨rfl, rfl, rfl⟩ := (partners_of_fCov T p hσ hσ' hx).unique H
      rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim (c.toFun x)) with hfx | hfx
      · have hσ₁ : (⟨x, rfl⟩ : {e : F // p.proj e = p.proj x}) < σ :=
          OneTrussStr.lt_of_fAdj_of_dim_eq_one (X := p.fibre (p.proj x)) (Or.inr hσ) hx
        have hσ₁' : (⟨x, rfl⟩ : {e : F // p.proj e = p.proj x}) < σ' :=
          OneTrussStr.lt_of_fAdj_of_dim_eq_one (X := p.fibre (p.proj x)) (Or.inl hσ') hx
        exact Or.inl ⟨Bundle.eq_of_le_of_proj_eq hT'.2 hfx (c.toFun.monotone hσ₁.le)
            (by rw [c.proj_toFun, c.proj_toFun, σ.2]),
          Bundle.eq_of_le_of_proj_eq hT'.2 hfx (c.toFun.monotone hσ₁'.le)
            (by rw [c.proj_toFun, c.proj_toFun, σ'.2])⟩
      · have hfx' : (p'.fibre (g (p.proj x))).dim ((c.fib (p.proj x)).toFun ⟨x, rfl⟩) = 1 :=
          (Bundle.dim_mk (p := p') _).symm.trans hfx
        exact Or.inr (partners_of_fCov T' p' (c.fCov_left hcs hσ hσd hx hfx')
          (c.fCov_right hcs hσ' hσd' hx hfx') hfx')

/-- The final frame vectors of the partners. -/
lemma Partners.isSimplex_u {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w : F} {k : Fin n}
    (H : T.Partners x u w k) : T.cplx.IsSimplex ![u, x] :=
  (isSimplex_pair_iff T).2 ⟨Or.inr H.lt_u.le, H.lex_u⟩

lemma Partners.isSimplex_w {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w : F} {k : Fin n}
    (H : T.Partners x u w k) : T.cplx.IsSimplex ![x, w] :=
  (isSimplex_pair_iff T).2 ⟨Or.inl H.lt_w.le, H.lex_w⟩

variable [Finite B]

lemma lab_toFrCellComplex {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibClosed)
    {a b : F} (h : T.cplx.IsSimplex ![a, b]) :
    (toFrCellComplex T hT).F.lab h = (toCTower T).glab (T.cplx.ne_of_isSimplex_pair h) :=
  CTower.lab_gradFraming _ _ h

/-- Every label of the closed cell `Ici x` is at most the final frame label. -/
lemma Partners.lab_le {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w : F} {k : Fin n}
    (H : T.Partners x u w k) (hT : T.IsFibClosed) {c d : F} (h : T.cplx.IsSimplex ![c, d])
    (hc : x ≤ c) (hd : x ≤ d) : (toFrCellComplex T hT).F.lab h ≤ k := by
  rw [lab_toFrCellComplex]
  have hne := T.cplx.ne_of_isSimplex_pair h
  rcases ((isSimplex_pair_iff T).1 h).1 with h' | h'
  · exact H.le hc (lt_of_le_of_ne h' hne)
  · rw [CTower.glab_comm]
    exact H.le hd (lt_of_le_of_ne h' hne.symm)

lemma Partners.isFinalVec_u {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w : F} {k : Fin n}
    (H : T.Partners x u w k) (hT : T.IsFibClosed) :
    (toFrCellComplex T hT).IsFinalVec x H.isSimplex_u ∧
      (toFrCellComplex T hT).F.lab H.isSimplex_u = k := by
  have hl : (toFrCellComplex T hT).F.lab H.isSimplex_u = k := by
    rw [lab_toFrCellComplex, CTower.glab_comm]
    exact H.glab_u
  exact ⟨⟨Or.inr rfl, H.lt_u.le, le_rfl, fun c d h hc hd => (H.lab_le hT h hc hd).trans hl.ge⟩, hl⟩

lemma Partners.isFinalVec_w {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w : F} {k : Fin n}
    (H : T.Partners x u w k) (hT : T.IsFibClosed) :
    (toFrCellComplex T hT).IsFinalVec x H.isSimplex_w ∧
      (toFrCellComplex T hT).F.lab H.isSimplex_w = k := by
  have hl : (toFrCellComplex T hT).F.lab H.isSimplex_w = k := by
    rw [lab_toFrCellComplex]
    exact H.glab_w
  exact ⟨⟨Or.inl rfl, le_rfl, H.lt_w.le, fun c d h hc hd => (H.lab_le hT h hc hd).trans hl.ge⟩, hl⟩

/-- **The final frame vectors of a cell are the two partner vectors.** -/
theorem Partners.eq_of_isFinalVec {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {x u w : F}
    {k : Fin n} (H : T.Partners x u w k) (hT : T.IsFibClosed) {a b : F}
    (h : T.cplx.IsSimplex ![a, b]) (hx : (toFrCellComplex T hT).IsFinalVec x h) :
    (a = u ∧ b = x) ∨ (a = x ∧ b = w) := by
  have ho := isStrictTotalOrder_lexLT T
  obtain ⟨hab, hxa, hxb, hmax⟩ := hx
  have hk : (toFrCellComplex T hT).F.lab h = k :=
    le_antisymm (H.lab_le hT h hxa hxb) ((H.isFinalVec_u hT).2 ▸ hmax H.isSimplex_u H.lt_u.le le_rfl)
  rw [lab_toFrCellComplex] at hk
  have hne := T.cplx.ne_of_isSimplex_pair h
  have hlex := ((isSimplex_pair_iff T).1 h).2
  rcases hab with rfl | rfl
  · refine Or.inr ⟨rfl, ?_⟩
    rcases H.uniq (lt_of_le_of_ne hxb hne) hk with e | e
    · subst e
      exact (ho.irrefl _ (ho.trans _ _ _ hlex H.lex_u)).elim
    · exact e
  · refine Or.inl ⟨?_, rfl⟩
    rw [CTower.glab_comm] at hk
    rcases H.uniq (lt_of_le_of_ne hxa hne.symm) hk with e | e
    · exact e
    · subst e
      exact (ho.irrefl _ (ho.trans _ _ _ hlex H.lex_w)).elim

/-- **The gradient of a singular map of closed trusses is a final-vector map**, in particular a framed
cellular map (DD Constr 3.34). -/
theorem IsSingMap.isFinalVecMap {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {T' : STower B n F'}
    {f : F →o F'} (hf : T.IsSingMap T' f) (hT : T.IsFibClosed) (hT' : T'.IsFibClosed) :
    FrCellComplex.IsFinalVecMap (C := toFrCellComplex T hT) (D := toFrCellComplex T' hT') f := by
  refine ⟨⟨f.monotone, hf.image_Ici hT hT'⟩, fun x => ?_⟩
  rcases exists_partners T hT x with h0 | ⟨u, w, k, H⟩
  · exact Or.inl fun a b _ hx => congrArg f ((h0 a hx.2.1).trans (h0 b hx.2.2.1).symm)
  rcases hf.partners hT hT' H with ⟨hu, hw⟩ | H'
  · refine Or.inl fun a b h hx => ?_
    rcases H.eq_of_isFinalVec hT h hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu
    · exact hw.symm
  · refine Or.inr fun a b h hx => ?_
    rcases H.eq_of_isFinalVec hT h hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h₁, h₂⟩ := H'.isFinalVec_u hT'
      exact ⟨H'.isSimplex_u, h₁, h₂.trans (H.isFinalVec_u hT).2.symm⟩
    · obtain ⟨h₁, h₂⟩ := H'.isFinalVec_w hT'
      exact ⟨H'.isSimplex_w, h₁, h₂.trans (H.isFinalVec_w hT).2.symm⟩

end STower

end FCT.Truss

/-! ### The proframed complex translation functor -/

namespace FCT.Geometry

universe u

open CategoryTheory FCT.Truss

/-- **The category of `n`-framed regular cell complexes** with final-vector maps (framed cellular maps,
DD Def 1.257, sending preserved final frame vectors to final frame vectors). -/
instance (n : ℕ) : Category (FrCellComplex.{u} n) where
  Hom C D := {f : C.X → D.X // FrCellComplex.IsFinalVecMap f}
  id _ := ⟨id, FrCellComplex.isFinalVecMap_id⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.comp g.2⟩

/-- **Combinatorially flat `n`-framed regular cell complexes** (compare DD Notn 1.258, `FrCDiag n`), a full
subcategory. -/
abbrev FlFrCellComplex (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun C : FrCellComplex.{u} n => C.IsCombFlat

/-- A **closed `n`-truss**: a fibrewise closed tower over a point. -/
structure ClTruss (n : ℕ) : Type (u + 1) where
  /-- The top total poset. -/
  F : PartOrd.{u}
  /-- The tower. -/
  T : STower (PartOrd.of PUnit.{u + 1}) n F
  closed : T.IsFibClosed

namespace ClTruss

/-- **The category of closed `n`-trusses and their singular maps** (DD Notn 2.189). -/
instance (n : ℕ) : Category (ClTruss.{u} n) where
  Hom X Y := {f : X.F →o Y.F // X.T.IsSingMap Y.T f}
  id X := ⟨OrderHom.id, STower.IsSingMap.id X.T⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩

/-- **The proframed complex translation functor** (DD Constr 3.33–3.34): a closed truss goes to its
gradient framed regular cell complex, a singular map to its top map, a final-vector map. -/
def gradCell (n : ℕ) : ClTruss.{u} n ⥤ FrCellComplex.{u} n where
  obj X := X.T.toFrCellComplex X.closed
  map {X Y} f := ⟨f.1, f.2.isFinalVecMap X.closed Y.closed⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The proframed complex translation functor is faithful. -/
instance (n : ℕ) : (gradCell.{u} n).Faithful where
  map_injective {X Y} _ _ h := Subtype.ext (OrderHom.ext _ _
    (congrArg (fun φ : (gradCell n).obj X ⟶ (gradCell n).obj Y => φ.1) h))

/-- The top poset of a tower over a point is nonempty. -/
instance nonempty_F {n : ℕ} (X : ClTruss.{u} n) : Nonempty X.F :=
  ⟨(X.T.proj_surjective PUnit.unit).choose⟩

/-- **The proframed complex translation functor lands in combinatorially flat complexes** (compare DD Constr 3.33 (3), which lands in flat complexes). -/
def flGradCell (n : ℕ) : ClTruss.{u} n ⥤ FlFrCellComplex.{u} n :=
  ObjectProperty.lift _ (gradCell n) fun X => STower.isCombFlat_toFrCellComplex X.T X.closed

end ClTruss

end FCT.Geometry
