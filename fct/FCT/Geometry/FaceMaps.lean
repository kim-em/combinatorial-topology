module

public import FCT.Geometry.IntegralMaps

/-!
# Face maps of truss blocks and framed regular cells

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §2.3 and Ch. 3.  The face maps of
truss blocks are their injective singular maps; on the cell side they are the injective final-vector maps
of framed regular cells.  This module shows that they are framed embeddings, and that blocks and
cells are rigid.

* **`STower.IsSingMap.injective_base`**: an injective singular map out of a block is injective on
  every level.  Above the singular element over the bottom of the base, there is one element
  over each base point, so two base points with the same image would give two elements of the
  top with the same image.
* **`STower.IsSingMap.lexLT_iff`**, **`STower.IsSingMap.glab_eq`**: an injective singular map of
  blocks preserves and reflects the lexicographic frame order and preserves the gradient labels.
  Hence it preserves and reflects the simplices of the ordered nerve
  (`STower.IsSingMap.isSimplex_iff`) and preserves labels (`STower.IsSingMap.lab_eq`).
* **`STower.IsSingMap.eq_self`** (rigidity of blocks): an injective singular self-map of a block
  is the identity.
* **`FrCellComplex.isSimplex_iff_of_injective`**, **`FrCellComplex.lab_eq_of_injective`**: an
  injective final-vector map of framed regular cells preserves and reflects simplices and preserves
  labels.  It is transported from blocks along `FrCellComplex.exists_framedBlock`.
* **`FrCellComplex.eq_id_of_injective`** (rigidity of framed regular cells): an injective final-vector
  self-map of a framed regular cell is the identity.
* `IsCellularMap.le_iff_of_injOn`: a cellular map injective on a closed cell reflects the order
  there.
-/

@[expose] public section

noncomputable section

universe u

open Set

namespace FCT.Geometry

/-- **A cellular map injective on a closed cell reflects the order there.** -/
lemma IsCellularMap.le_iff_of_injOn {X Y : Type*} [PartialOrder X] [PartialOrder Y] {f : X → Y}
    (hf : IsCellularMap f) {c : X} (hinj : InjOn f (Ici c)) {x y : X} (hx : c ≤ x) (hy : c ≤ y) :
    f x ≤ f y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => hf.1 h⟩
  obtain ⟨z, hz, e⟩ := (hf.2 x).symm.subset (show f y ∈ Ici (f x) from h)
  rw [hinj (hx.trans hz) hy e] at hz
  exact hz

end FCT.Geometry

namespace FCT.Truss

/-- A strictly frame-monotone self-map of a 1-truss is the identity. -/
lemma OneTrussStr.eq_self_of_injective {T : Type u} [PartialOrder T] (X : OneTrussStr T)
    {φ : T → T} (hφ : ∀ ⦃a b⦄, X.FLE a b → X.FLE (φ a) (φ b)) (hinj : Function.Injective φ)
    (a : T) : φ a = a := by
  have : Finite X.Fr := X.finite
  have hs : StrictMono (α := X.Fr) (β := X.Fr) φ :=
    @Monotone.strictMono_of_injective X.Fr X.Fr _ _ φ (fun _ _ h => hφ h) hinj
  exact le_antisymm (α := X.Fr) (StrictMono.le_apply (β := X.Frᵒᵈ) hs.dual) hs.le_apply

namespace STower

open FCT.Geometry

variable {B : PartOrd.{u}} [Subsingleton B]

omit [Subsingleton B] in
/-- **An injective singular map out of a block is injective on the base**, and the base is again
a block. -/
theorem IsSingMap.injective_base {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B n E'} {p : Bundle E F} {p' : Bundle E' F'} {f : F →o F'}
    (hf : (snoc T p).IsSingMap (snoc T' p') f) (hT : (snoc T p).IsFibClosed)
    (hT' : (snoc T' p').IsFibClosed) (hbot : ∃ x₀ : F, ∀ y, x₀ ≤ y)
    (hinj : Function.Injective f) :
    ∃ a : E →o E', T.IsSingMap T' a ∧ Function.Injective a ∧ (∃ y₀ : E, ∀ y, y₀ ≤ y) ∧
      ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ ∀ x, (c.fib x).IsSingular := by
  obtain ⟨a, ha, c, hc, hcs⟩ := hf
  subst hc
  obtain ⟨x₀, hx₀⟩ := hbot
  have hsurj : ∀ y : E, ∃ e, p.proj e = y := fun y => ⟨_, ((p.fibre y).nonempty.some).2⟩
  have hbot' : ∀ y, p.proj x₀ ≤ y := fun y => by
    obtain ⟨e, rfl⟩ := hsurj y
    exact p.proj.monotone (hx₀ e)
  refine ⟨a, ha, fun y₁ y₂ e => ?_, ⟨_, hbot'⟩, c, rfl, hcs⟩
  obtain ⟨σ, hσ, hσd⟩ := Bundle.exists_dim_eq_zero hT.2 (p.proj x₀)
  obtain ⟨h₁, h₂⟩ := Bundle.up_spec hT.2 hσd (hσ.symm ▸ hbot' y₁)
  obtain ⟨h₃, h₄⟩ := Bundle.up_spec hT.2 hσd (hσ.symm ▸ hbot' y₂)
  have hfσ := c.dim_eq_zero hcs hσd
  have hle : p'.proj (c.toFun σ) ≤ a y₁ := by
    rw [c.proj_toFun]; exact a.monotone (hσ.symm ▸ hbot' y₁)
  have := (Bundle.existsUnique_up hT'.2 hfσ hle).unique
    ⟨(c.proj_toFun _).trans (congrArg a h₁), c.toFun.monotone h₂⟩
    ⟨(c.proj_toFun _).trans ((congrArg a h₃).trans e.symm), c.toFun.monotone h₄⟩
  rw [← h₁, ← h₃, hinj this]

/-- **Injective singular maps of blocks preserve the lexicographic frame order and the gradient
labels.** -/
theorem IsSingMap.lexLT_glab : {n : ℕ} → {F F' : PartOrd.{u}} → {T : STower B n F} →
    {T' : STower B n F'} → {f : F →o F'} → T.IsSingMap T' f → T.IsFibClosed →
    T'.IsFibClosed → (∃ x₀ : F, ∀ y, x₀ ≤ y) → Function.Injective f →
    (∀ u v, T.LexLT u v → T'.LexLT (f u) (f v)) ∧
      ∀ ⦃u v : F⦄ (h : u ≠ v) (h' : f u ≠ f v), (toCTower T').glab h' = (toCTower T).glab h
  | 0, _, _, base, base, _, _, _, _, _, _ => ⟨fun _ _ h => h.elim, fun _ _ _ _ => by
      change (CTower.nil _ _).glab _ = (CTower.nil _ _).glab _
      exact Subsingleton.elim _ _⟩
  | n + 1, _, _, snoc T p, snoc T' p', f, hf, hT, hT', hbot, hinj => by
    obtain ⟨a, ha, hainj, hbot', c, hc, hcs⟩ := hf.injective_base hT hT' hbot hinj
    subst hc
    obtain ⟨ih₁, ih₂⟩ := lexLT_glab ha hT.1 hT'.1 hbot' hainj
    have hp : ∀ e, p'.proj (c.toFun e) = a (p.proj e) := c.proj_toFun
    refine ⟨fun u v h => ?_, fun u v h h' => ?_⟩
    · rcases h with ⟨hne, hl⟩ | ⟨x, hu, hv, hl⟩
      · refine Or.inl ⟨by rw [hp, hp]; exact fun e => hne (hainj e), ?_⟩
        rw [hp, hp]; exact ih₁ _ _ hl
      · have hle := c.frame_mono x ((p.fibre x).fLE_of_fLT hl)
        have huv : u ≠ v := fun e => by subst e; exact (p.fibre x).fLT_irrefl _ hl
        refine Or.inr ⟨a x, (hp u).trans (congrArg a hu), (hp v).trans (congrArg a hv),
          (p'.fibre _).fLT_of_fLE_of_ne hle fun e => huv (hinj (congrArg Subtype.val e))⟩
    · by_cases e : p.proj u = p.proj v
      · rw [glab_snoc_eq T p h e, glab_snoc_eq T' p' h' (by rw [hp, hp, e])]
      · have e' : p'.proj (c.toFun u) ≠ p'.proj (c.toFun v) := by
          rw [hp, hp]; exact fun e'' => e (hainj e'')
        rw [glab_snoc_ne T' p' h' e', glab_snoc_ne T p h e]
        refine congrArg Fin.castSucc ?_
        rw [(toCTower T').glab_congr e' (hp u) (hp v)]
        exact ih₂ e _

/-- **Injective singular maps of blocks preserve and reflect the lexicographic frame order.** -/
theorem IsSingMap.lexLT_iff {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {T' : STower B n F'}
    {f : F →o F'} (hf : T.IsSingMap T' f) (hT : T.IsFibClosed) (hT' : T'.IsFibClosed)
    (hbot : ∃ x₀ : F, ∀ y, x₀ ≤ y) (hinj : Function.Injective f) (u v : F) :
    T'.LexLT (f u) (f v) ↔ T.LexLT u v := by
  have h₁ := (hf.lexLT_glab hT hT' hbot hinj).1
  refine ⟨fun h => ?_, h₁ u v⟩
  have ho := isStrictTotalOrder_lexLT T
  have ho' := isStrictTotalOrder_lexLT T'
  by_contra hn
  have huv : u ≠ v := fun e => ho'.irrefl _ (e ▸ h)
  exact huv (ho.trichotomous u v hn fun h' => ho'.irrefl _ (ho'.trans _ _ _ h (h₁ _ _ h')))

variable [Finite B]

omit [Finite B] in
/-- **Injective singular maps of blocks preserve and reflect simplices** of the ordered nerve. -/
theorem IsSingMap.isSimplex_iff {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsSingMap T' f) (hT : T.IsFibClosed)
    (hT' : T'.IsFibClosed) (hbot : ∃ x₀ : F, ∀ y, x₀ ≤ y) (hinj : Function.Injective f) {m : ℕ}
    (x : Fin (m + 1) → F) : T'.cplx.IsSimplex (f ∘ x) ↔ T.cplx.IsSimplex x := by
  obtain ⟨x₀, hx₀⟩ := hbot
  have hcell := hf.image_Ici hT hT'
  have hle : ∀ u v, f u ≤ f v ↔ u ≤ v := fun u v =>
    IsCellularMap.le_iff_of_injOn ⟨f.monotone, hcell⟩ (c := x₀) hinj.injOn (hx₀ u) (hx₀ v)
  rw [cplx_isSimplex, cplx_isSimplex, range_comp]
  refine and_congr ⟨fun h => ?_, fun h => f.monotone.isChain_image h⟩ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rcases h (mem_image_of_mem f (mem_range_self i)) (mem_image_of_mem f (mem_range_self j))
      (fun e => hij (hinj e)) with h' | h'
    · exact Or.inl ((hle _ _).1 h')
    · exact Or.inr ((hle _ _).1 h')
  · exact forall₂_congr fun a b => imp_congr_right fun _ =>
      hf.lexLT_iff hT hT' ⟨x₀, hx₀⟩ hinj _ _

/-- **Injective singular maps of blocks preserve labels.** -/
theorem IsSingMap.lab_eq {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {T' : STower B n F'}
    {f : F →o F'} (hf : T.IsSingMap T' f) (hT : T.IsFibClosed) (hT' : T'.IsFibClosed)
    (hbot : ∃ x₀ : F, ∀ y, x₀ ≤ y) (hinj : Function.Injective f) {a b : F}
    (h : T.cplx.IsSimplex ![a, b]) (h' : T'.cplx.IsSimplex ![f a, f b]) :
    (toFrCellComplex T' hT').F.lab h' = (toFrCellComplex T hT).F.lab h := by
  rw [lab_toFrCellComplex, lab_toFrCellComplex]
  exact (hf.lexLT_glab hT hT' hbot hinj).2 _ _

omit [Subsingleton B] [Finite B] in
/-- **Blocks are rigid**: an injective singular self-map of a block is the identity. -/
theorem IsSingMap.eq_self : {n : ℕ} → {F : PartOrd.{u}} → {T : STower B n F} → {f : F →o F} →
    T.IsSingMap T f → T.IsFibClosed → (∃ x₀ : F, ∀ y, x₀ ≤ y) → Function.Injective f →
    ∀ x, f x = x
  | 0, _, base, f, hf, _, _, _, x => by
    change f = OrderHom.id at hf
    subst hf; rfl
  | n + 1, F, snoc T p, f, hf, hT, hbot, hinj, x => by
    obtain ⟨a, ha, hainj, hbot', c, hc, -⟩ := hf.injective_base hT hT hbot hinj
    subst hc
    have hid := eq_self ha hT.1 hbot' hainj
    have hp : ∀ e, p.proj (c.toFun e) = p.proj e := fun e => (c.proj_toFun e).trans (hid _)
    let φ : {e : F // p.proj e = p.proj x} → {e : F // p.proj e = p.proj x} :=
      fun s => ⟨c.toFun s.1, (hp s.1).trans s.2⟩
    have hφ : ∀ ⦃s t⦄, (p.fibre (p.proj x)).FLE s t →
        (p.fibre (p.proj x)).FLE (φ s) (φ t) := by
      intro s t hst
      have key : ∀ y (hy : y = p.proj x) (u v : F) (hu : p.proj u = y) (hv : p.proj v = y),
          (p.fibre y).FLE ⟨u, hu⟩ ⟨v, hv⟩ →
            (p.fibre (p.proj x)).FLE ⟨u, hu.trans hy⟩ ⟨v, hv.trans hy⟩ := by
        rintro y rfl u v hu hv h
        exact h
      exact key _ (hid _) _ _ _ _ (c.frame_mono _ hst)
    have := (p.fibre (p.proj x)).eq_self_of_injective hφ
      (fun s t e => Subtype.ext (hinj (congrArg Subtype.val e))) ⟨x, rfl⟩
    exact congrArg Subtype.val this

end STower

end FCT.Truss

namespace FCT.Geometry.FrCellComplex

open FCT.Truss

variable {n : ℕ} {C D : FrCellComplex.{u} n}

/-- An injective final-vector map of framed regular cells, read on translated blocks. -/
lemma exists_blocks_of_injective (hC : C.IsCell) (hD : D.IsCell) {f : C.X → D.X}
    (hf : IsFinalVecMap f) (hinj : Function.Injective f) :
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F) (hT : T.IsBlock)
      (e : F ≃o C.X) (F' : PartOrd.{u}) (T' : STower (PartOrd.of PUnit.{u + 1}) n F')
      (hT' : T'.IsBlock) (e' : F' ≃o D.X) (g : F →o F'),
      (∀ x, e' (g x) = f (e x)) ∧ T.IsSingMap T' g ∧ Function.Injective g ∧
      (∀ ⦃k : ℕ⦄ (x : Fin (k + 1) → F), T.cplx.IsSimplex x ↔ C.K.IsSimplex (e ∘ x)) ∧
      (∀ ⦃k : ℕ⦄ (x : Fin (k + 1) → F'), T'.cplx.IsSimplex x ↔ D.K.IsSimplex (e' ∘ x)) ∧
      (∀ ⦃a b : F⦄ (hab : T.cplx.IsSimplex ![a, b]) (hab' : C.K.IsSimplex ![e a, e b]),
        (STower.toFrCellComplex T hT.1).F.lab hab = C.F.lab hab') ∧
      ∀ ⦃a b : F'⦄ (hab : T'.cplx.IsSimplex ![a, b]) (hab' : D.K.IsSimplex ![e' a, e' b]),
        (STower.toFrCellComplex T' hT'.1).F.lab hab = D.F.lab hab' := by
  obtain ⟨F, T, hT, e, hK, hlab⟩ := exists_framedBlock C hC.isCombFlat hC
  obtain ⟨F', T', hT', e', hK', hlab'⟩ := exists_framedBlock D hD.isCombFlat hD
  have h₁ := isFinalVecMap_of_orderIso (C := T.toFrCellComplex hT.1) (D := C) e hK
    fun _ _ hab hab' => (hlab hab hab').symm
  have h₂ := isFinalVecMap_of_orderIso_symm (C := T'.toFrCellComplex hT'.1) (D := D) e' hK'
    fun _ _ hab hab' => (hlab' hab hab').symm
  have hg := (h₁.comp hf).comp h₂
  have hs := STower.isSingMap_of_isFinalVecMap T T' hT.1 hT'.1 hg
  refine ⟨F, T, hT, e, F', T', hT', e', _, fun x => e'.apply_symm_apply _, hs,
    fun x y h => e.injective (hinj (e'.symm.injective h)), hK, hK', hlab, hlab'⟩

/-- **Injective final-vector maps of framed regular cells preserve and reflect simplices.** -/
theorem isSimplex_iff_of_injective (hC : C.IsCell) (hD : D.IsCell) {f : C.X → D.X}
    (hf : IsFinalVecMap f) (hinj : Function.Injective f) {k : ℕ} (x : Fin (k + 1) → C.X) :
    D.K.IsSimplex (f ∘ x) ↔ C.K.IsSimplex x := by
  obtain ⟨F, T, hT, e, F', T', hT', e', g, hge, hs, hginj, hK, hK', -, -⟩ :=
    exists_blocks_of_injective hC hD hf hinj
  have h₁ : f ∘ x = e' ∘ (g ∘ (e.symm ∘ x)) := funext fun i => by simp [hge]
  have h₂ : x = e ∘ (e.symm ∘ x) := funext fun i => by simp
  rw [h₁, ← hK', hs.isSimplex_iff hT.1 hT'.1 hT.2 hginj, hK, ← h₂]

/-- **Injective final-vector maps of framed regular cells preserve labels.** -/
theorem lab_eq_of_injective (hC : C.IsCell) (hD : D.IsCell) {f : C.X → D.X}
    (hf : IsFinalVecMap f) (hinj : Function.Injective f) {a b : C.X} (h : C.K.IsSimplex ![a, b])
    (h' : D.K.IsSimplex ![f a, f b]) : D.F.lab h' = C.F.lab h := by
  obtain ⟨F, T, hT, e, F', T', hT', e', g, hge, hs, hginj, hK, hK', hlab, hlab'⟩ :=
    exists_blocks_of_injective hC hD hf hinj
  have hx : T.cplx.IsSimplex ![e.symm a, e.symm b] := (hK _).2 (by
    rwa [show (e : F → C.X) ∘ ![e.symm a, e.symm b] = ![a, b] by
      funext i; fin_cases i <;> simp])
  have hx' : T'.cplx.IsSimplex ![g (e.symm a), g (e.symm b)] := by
    have := (hs.isSimplex_iff hT.1 hT'.1 hT.2 hginj _).2 hx
    rwa [show (g : F → F') ∘ ![e.symm a, e.symm b] = ![g (e.symm a), g (e.symm b)] by
      funext i; fin_cases i <;> rfl] at this
  have hga : e' (g (e.symm a)) = f a := by rw [hge, e.apply_symm_apply]
  have hgb : e' (g (e.symm b)) = f b := by rw [hge, e.apply_symm_apply]
  have hd : D.K.IsSimplex ![e' (g (e.symm a)), e' (g (e.symm b))] := by rwa [hga, hgb]
  have hc : C.K.IsSimplex ![e (e.symm a), e (e.symm b)] := by simpa using h
  rw [D.F.lab_congr h' hga.symm hgb.symm, ← hlab' hx' hd, hs.lab_eq hT.1 hT'.1 hT.2 hginj hx hx',
    hlab hx hc]
  exact (C.F.lab_congr h (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm).symm

/-- **Framed regular cells are rigid**: an injective final-vector self-map of a framed regular cell is the
identity. -/
theorem eq_id_of_injective (hC : C.IsCell) {f : C.X → C.X} (hf : IsFinalVecMap (C := C) (D := C) f)
    (hinj : Function.Injective f) (x : C.X) : f x = x := by
  obtain ⟨F, T, hT, e, hK, hlab⟩ := exists_framedBlock C hC.isCombFlat hC
  have h₁ := isFinalVecMap_of_orderIso (C := T.toFrCellComplex hT.1) (D := C) e hK
    fun _ _ hab hab' => (hlab hab hab').symm
  have h₂ := isFinalVecMap_of_orderIso_symm (C := T.toFrCellComplex hT.1) (D := C) e hK
    fun _ _ hab hab' => (hlab hab hab').symm
  have hs := STower.isSingMap_of_isFinalVecMap T T hT.1 hT.1 ((h₁.comp hf).comp h₂)
  have := hs.eq_self hT.1 hT.2 (fun y z h => e.injective (hinj (e.symm.injective h))) (e.symm x)
  have := congrArg e this
  change e (e.symm (f (e (e.symm x)))) = e (e.symm x) at this
  simpa using this

end FCT.Geometry.FrCellComplex
