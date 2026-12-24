module

public import FCT.ManifoldDiagram.CompactConverse
public import FCT.Truss.CoarseningPushout

/-!
# Endpoint-preserving normal forms of corner products

Toward MD arXiv:2208.13758, Lemma 2.3.1 in the compact case (the corner model `𝕀^σ × cone` is
compact combinatorially conical along its cone stratum), as used in the framed ⇒ combinatorial
direction of Thm. 2.3.8: endpoint-preserving normal forms commute with corner levels.

* `STower.IsEPCOver.proj_apply`, `IsEPCOver.comp`, `isEPCOver_pullMap`: endpoint-preserving
  ladders lie over their base maps, compose, and include the top maps of pullbacks.
* `STower.pullMap_injOn`: the top map of a pullback is injective over each base point.
* `LSTower.Coarsening.IsEP.exists_pull`, `Coarsening.IsEP.cons`: endpoint-preserving coarsenings
  pull back and extend under a common bottom bundle.
* **`LSTower.injective_of_isEP_cons`**: an endpoint-preserving coarsening out of `A.cons p` is
  injective if endpoint-preserving coarsenings out of `p` are, and every point of the base of
  `A` lies on a section `s` along which `A` pulls back to a DD-normalized tower.  Two cells with
  the same image lie over the same point, hence on one section, and the restriction of the
  coarsening along the section is invertible.
* `LSTower.isIso_of_isEP_of_injective`: an injective endpoint-preserving coarsening is an
  isomorphism (by descent).
* **`LSTower.IsEPNormal.cornerCons`**: `𝕋^c × A` is DD-normalized if `A` is.  For the half-open
  corners the sections are the two constant sections of `halfBundle`; along them the pulled-back
  tower `A.pull halfProj` restricts to `A`.  This is the constancy of the coarsened tower above a
  half-open level, read off from DD-normality of `A`.
* **`LSTower.exists_isIso_epnf_cornerCons`**: `epnf (𝕋^c × D) ≅ 𝕋^c × epnf D`.
* **`LSTower.IsCornerCone.cornerCons`**, **`isCornerCone_epnf_cornerCons`**,
  **`isCornerCone_epnf_cornerShift`**: corner cones are stable under corner levels, so the
  endpoint-preserving normal form of `𝕋^σ × U` is a corner cone whenever that of `U` is.
* `LSTower.exists_isIso_localBraceOver_pull`, `exists_isIso_localBraceOver_cons`: local braces
  commute with pullbacks and with a bundle underneath.  `LSTower.compIsoPull`: pulling back along
  a projection with a top section does not change components.
* **`LSTower.isCompactCombConicalAt_cornerCons`**, **`isCompactCombConicalAt_cornerShift`**
  (Lemma 2.3.1 (1), compact case, in truss form): `𝕋^σ × U` is compact combinatorially conical at
  every *corner cell* (`IsCornerCellShift`: over the singular end of each half-open corner level)
  lying over a cell where `U` is.  The local brace at a corner cell is `𝕋^c ×` the local brace of
  the image cell, its component splitting is `𝕋^c ×` the component splitting of that brace, and
  normal forms commute with corner levels.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u u₁ v₁

namespace STower

/-- **Endpoint-preserving ladders lie over their base map.** -/
theorem IsEPCOver.proj_apply {k : ℕ} {E E' F F' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {a : E →o E'} {f : F →o F'} (h : IsEPCOver T T' a f) (x : F) :
    T'.proj (f x) = a (T.proj x) := by
  induction T generalizing F' with
  | base =>
    cases T'
    change f = a at h
    subst h
    rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨g, hg, c, rfl, -, -⟩ := h
    change T'.proj (p'.proj (c.toFun x)) = a (T.proj (p.proj x))
    rw [c.proj_toFun, ih hg]

/-- **Endpoint-preserving ladders compose.** -/
theorem IsEPCOver.comp {k : ℕ} {E E' E'' F F' F'' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {T'' : STower E'' k F''} {m : E →o E'} {m' : E' →o E''}
    {f : F →o F'} {f' : F' →o F''} (h : IsEPCOver T T' m f) (h' : IsEPCOver T' T'' m' f') :
    IsEPCOver T T'' (m'.comp m) (f'.comp f) := by
  induction T generalizing F' F'' with
  | base =>
    cases T'
    cases T''
    change f = m at h
    change f' = m' at h'
    subst h h'
    rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    cases T'' with | snoc T'' p'' =>
    obtain ⟨a, ha, c, rfl, hc, hce⟩ := h
    obtain ⟨b, hb, d, rfl, hd, hde⟩ := h'
    exact ⟨_, ih ha hb, c.comp d, rfl, hc.comp hd, Bundle.HomOver.IsEndPres.comp hc hce hde⟩

/-- **The top map of a pullback is an endpoint-preserving ladder over the base map**: its fibre
maps are isomorphisms. -/
theorem isEPCOver_pullMap {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E) :
    IsEPCOver (U.pull G) U G (pullMap U G) := by
  induction U with
  | base => rfl
  | snoc U q ih =>
    refine ⟨pullMap U G, ih, Bundle.pullbackFst q (pullMap U G), rfl,
      Bundle.isCoarsening_pullbackFst q _, (Bundle.HomOver.isEndPres_iff _).2 fun e he => ?_⟩
    exact (Bundle.pullback_dim q _ e).symm.trans he.dim_eq_zero

/-- **The top map of a pullback is injective over each base point.** -/
theorem pullMap_injOn {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E) :
    ∀ {x y : pullTop U G}, pullMap U G x = pullMap U G y →
      (U.pull G).proj x = (U.pull G).proj y → x = y := by
  induction U with
  | base => intro x y _ hp; exact hp
  | snoc U q ih =>
    rintro ⟨⟨x₁, e⟩, hx⟩ ⟨⟨y₁, e'⟩, hy⟩ h hp
    change e = e' at h
    subst h
    obtain rfl := ih (hx.trans hy.symm) hp
    rfl

end STower

namespace Bundle

variable {B : PartOrd.{u}} {E : Type u} [PartialOrder E] {d : Fin 2} {p : Bundle B E}

/-- The singular element of a half-open fibre is a singular endpoint. -/
lemma IsHalfOpen.isSE_of_dim_eq_zero (hp : p.IsHalfOpen d) {e : E} (he : p.dim e = 0) :
    p.IsSE e := by
  refine ⟨?_, he⟩
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · exact .inl fun b => (hp.fLE_iff _ b).2 (.inr he)
  · refine .inr fun b => (hp.fLE_iff b _).2 ?_
    rcases Fin.exists_fin_two.mp ⟨p.dim b.1, rfl⟩ with h | h
    · exact .inl (h.trans he.symm)
    · exact .inr h

/-- **Endpoint-preserving coarsenings out of a half-open bundle are injective**: they keep the
singular endpoint singular and the regular element regular. -/
theorem HomOver.injective_of_isHalfOpen (hp : p.IsHalfOpen d) {E' : Type u} [PartialOrder E']
    {q : Bundle B E'} (c : HomOver p q OrderHom.id) (hc : c.IsCoarsening) (hce : c.IsEndPres) :
    Function.Injective c.toFun := by
  intro e₁ e₂ h
  have hproj : p.proj e₁ = p.proj e₂ := by
    have := congrArg q.proj h
    rwa [c.proj_toFun, c.proj_toFun] at this
  have key : ∀ e, q.dim (c.toFun e) = p.dim e := by
    intro e
    rcases Fin.exists_fin_two.mp ⟨p.dim e, rfl⟩ with h0 | h1
    · rw [h0]
      exact (isEndPres_iff c).1 hce e (hp.isSE_of_dim_eq_zero h0)
    · rw [h1]
      exact dim_map_eq_one hc h1
  refine hp.eq_of_dim hproj ?_
  rw [← key, ← key, h]

/-- Coarsenings out of the unit bundle are injective: they lie over the identity. -/
theorem HomOver.injective_of_unit {E' : Type u} [PartialOrder E'] {q : Bundle B E'}
    (c : HomOver (unit B) q OrderHom.id) : Function.Injective c.toFun := fun e₁ e₂ h =>
  (c.proj_toFun e₁).symm.trans ((congrArg q.proj h).trans (c.proj_toFun e₂))

end Bundle

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]

/-- **DD-normality is invariant under isomorphism.** -/
theorem IsEPNormal.of_isIso {n : ℕ} {A A' : LSTower B n C} (hA : A.IsEPNormal)
    {c : Coarsening A A'} (hc : c.IsIso) : A'.IsEPNormal := fun R hR => by
  obtain ⟨d, hd⟩ := hc.exists_inv
  have h₁ : (c.comp R.map).IsIso := hA ⟨R.tgt, c.comp R.map⟩ (hc.isEP.comp hR)
  have e : d.comp (c.comp R.map) = R.map := Coarsening.ext fun x => by
    have := congrArg (fun k : Coarsening A' A' => k.toFun x) (Coarsening.eq_id (d.comp c))
    simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at this ⊢
    rw [this]
  rw [← e]
  exact hd.comp h₁

/-- **Endpoint-preserving coarsenings pull back.** -/
theorem Coarsening.IsEP.exists_pull {k : ℕ} {E E' : PartOrd.{u}} {A D : LSTower E k C}
    {c : Coarsening A D} (hc : c.IsEP) (G : E' →o E) :
    ∃ c' : Coarsening (A.pull G) (D.pull G), c'.IsEP ∧
      (STower.pullMap D.tower G).comp c'.toFun = c.toFun.comp (STower.pullMap A.tower G) := by
  obtain ⟨f', hf', he⟩ := ((STower.isEPCOver_pullMap A.tower G).comp
    (STower.IsEPCoarsening.isEPCOver hc)).lift G OrderHom.id rfl
  have hf'' := STower.IsEPCOver.isEPCoarsening hf'
  refine ⟨⟨f', hf''.isCoarsening, ?_⟩, hf'', he⟩
  refine (comp_label_eq (F₁ := f'.monotone.functor ⋙ (STower.pullMap D.tower G).monotone.functor)
    (F₂ := (STower.pullMap A.tower G).monotone.functor ⋙ c.toFun.monotone.functor)
    (fun x => DFunLike.congr_fun he x) D.label).trans ?_
  change (STower.pullMap A.tower G).monotone.functor ⋙ c.toFun.monotone.functor ⋙ D.label = _
  rw [c.label]
  rfl

/-- **Endpoint-preserving coarsenings extend under a common bottom bundle.** -/
theorem Coarsening.IsEP.cons {n : ℕ} {E : PartOrd.{u}} (p : Bundle B E) {A D : LSTower E n C}
    {c : Coarsening A D} (hc : c.IsEP) : (c.cons p).IsEP :=
  STower.IsEPCOver.isEPCoarsening (STower.IsEPCOver.cons (Bundle.HomOver.id p)
    Bundle.HomOver.isCoarsening_id (fun _ _ hs => hs.2) (STower.IsEPCoarsening.isEPCOver hc))

/-- **Endpoint-preserving coarsenings out of a tower with a bundle underneath are injective**, if
those out of the bundle are, and every point of the base of the upper tower `A` lies on a section
along which `A` pulls back to a DD-normalized tower.  Two cells with the same image lie over the
same point (the bottom map is injective), hence on one section `s`; the coarsening restricts
along `s` to an endpoint-preserving coarsening out of `A.pull s`, which is invertible, and the
pullback separates cells over the same point. -/
theorem injective_of_isEP_cons {n : ℕ} {E : PartOrd.{u}} {p : Bundle B E} {A : LSTower E n C}
    {D : LSTower B (n + 1) C} (R : Coarsening (A.cons p) D) (hR : R.IsEP)
    (hbot : ∀ {E' : PartOrd.{u}} {q : Bundle B E'} (c : Bundle.HomOver p q OrderHom.id),
      c.IsCoarsening → c.IsEndPres → Function.Injective c.toFun)
    (hsec : ∀ e : E, ∃ (s : B →o E) (b : B), s b = e ∧ (A.pull s).IsEPNormal) :
    Function.Injective R.toFun := by
  set q := D.tower.uncons.2.1
  set V := D.tower.uncons.2.2
  have hD : STower.cons q V = D.tower := STower.cons_uncons _
  have hR' : (STower.cons p A.tower).IsEPCoarsening (STower.cons q V) R.toFun := by
    rw [hD]; exact hR
  obtain ⟨c, hc, hce, hup⟩ := STower.IsEPCOver.uncons (STower.IsEPCoarsening.isEPCOver hR')
  intro e₁ e₂ he
  have hproj : A.tower.proj e₁ = A.tower.proj e₂ := by
    exact hbot c hc hce ((hup.proj_apply e₁).symm.trans
      ((congrArg V.proj he).trans (hup.proj_apply e₂)))
  obtain ⟨s, b, hsb, hN⟩ := hsec (A.tower.proj e₁)
  obtain ⟨x₁, hx₁, hb₁⟩ := STower.exists_pullMap_eq A.tower s (x := e₁) hsb.symm
  obtain ⟨x₂, hx₂, hb₂⟩ := STower.exists_pullMap_eq A.tower s (x := e₂) (hproj.symm.trans hsb.symm)
  obtain ⟨f', hf', hfe⟩ := ((STower.isEPCOver_pullMap A.tower s).comp hup).lift
    (c.toFun.comp s) OrderHom.id rfl
  let D' : LSTower D.tower.uncons.1 n C := ⟨D.top, V, D.label⟩
  let K : Coarsening (A.pull s) (D'.pull (c.toFun.comp s)) :=
    ⟨f', (STower.IsEPCOver.isEPCoarsening hf').isCoarsening, by
      refine (comp_label_eq
        (F₁ := f'.monotone.functor ⋙ (STower.pullMap V (c.toFun.comp s)).monotone.functor)
        (F₂ := (STower.pullMap A.tower s).monotone.functor ⋙ R.toFun.monotone.functor)
        (fun x => DFunLike.congr_fun hfe x) D.label).trans ?_
      exact congrArg ((STower.pullMap A.tower s).monotone.functor ⋙ ·) R.label⟩
  have hK : K.IsIso := hN ⟨_, K⟩ (STower.IsEPCOver.isEPCoarsening hf')
  have hk : f' x₁ = f' x₂ := by
    refine STower.pullMap_injOn V (c.toFun.comp s) ?_ ?_
    · have h₁ := DFunLike.congr_fun hfe x₁
      have h₂ := DFunLike.congr_fun hfe x₂
      simp only [OrderHom.comp_coe, Function.comp_apply] at h₁ h₂
      rw [h₁, h₂]
      exact (congrArg R.toFun hx₁).trans (he.trans (congrArg R.toFun hx₂).symm)
    · rw [hf'.proj_apply, hf'.proj_apply]
      exact hb₁.trans hb₂.symm
  have hx : x₁ = x₂ := hK.injective hk
  rw [← hx₁, ← hx₂, hx]

/-- **An injective endpoint-preserving coarsening is an isomorphism**, by descent of the
identity. -/
theorem isIso_of_isEP_of_injective {n : ℕ} {A D : LSTower B n C} (R : Coarsening A D)
    (hR : R.IsEP) (hinj : Function.Injective R.toFun) : R.IsIso := by
  obtain ⟨h, eh⟩ := R.exists_descend hR (Coarsening.id A) fun e e' he => hinj he
  exact Coarsening.isIso_of_comp_eq_id (d := h) eh

/-- A tower pulled back along a map with a section `s` pulls back along `s` to itself: it is
DD-normalized if the tower is. -/
theorem IsEPNormal.pull_pull {k : ℕ} {E : PartOrd.{u}} {A : LSTower B k C} (hA : A.IsEPNormal)
    (π : E →o B) (s : B →o E) (hs : π.comp s = OrderHom.id) : ((A.pull π).pull s).IsEPNormal := by
  obtain ⟨c₁, hc₁⟩ := exists_pullComp A π s
  obtain ⟨c₂, hc₂⟩ := exists_pullId A
  obtain ⟨d₁, hd₁⟩ := hc₁.exists_inv
  obtain ⟨d₂, hd₂⟩ := hc₂.exists_inv
  obtain ⟨d₂', hd₂'⟩ := (exists_isIso_congr (congrArg A.pull hs).symm).1 ⟨d₂, hd₂⟩
  exact hA.of_isIso (hd₂'.comp hd₁)

/-- The constant section of the half-open bundle at a dimension. -/
def halfSec (d δ : Fin 2) (B : PartOrd.{u}) : B →o halfTot.{u} d B :=
  ⟨fun b => Bundle.halfPt d b δ, fun _ _ h => ⟨h, le_rfl⟩⟩

lemma halfProj_comp_halfSec (d δ : Fin 2) : (halfProj d B).comp (halfSec d δ B) = OrderHom.id :=
  rfl

lemma exists_halfSec (d : Fin 2) (e : halfTot.{u} d B) :
    ∃ δ, halfSec d δ B e.1.1 = e :=
  ⟨(halfTruss.{u} d).dim e.1.2, Subtype.ext (Prod.ext rfl (HalfTruss.ofDim_dim _))⟩

/-- The sections hypothesis of `injective_of_isEP_cons` for the half-open corners. -/
lemma halfSec_hyp {m : ℕ} {A : LSTower B m C} (hA : A.IsEPNormal) (d : Fin 2)
    (e : halfTot.{u} d B) :
    ∃ (s : B →o halfTot.{u} d B) (b : B), s b = e ∧ ((A.pull (halfProj d B)).pull s).IsEPNormal := by
  obtain ⟨δ, hδ⟩ := exists_halfSec d e
  exact ⟨halfSec d δ B, e.1.1, hδ, hA.pull_pull _ _ (halfProj_comp_halfSec d δ)⟩

/-- **Corner levels keep DD-normality**: `𝕋^c × A` is DD-normalized if `A` is (MD
arXiv:2208.13758, Term. 2.2.14 with DD arXiv:2112.14700 Def. 5.3).  An endpoint-preserving
coarsening out of `𝕋^c × A` is injective (`injective_of_isEP_cons`): its bottom map keeps the
singular endpoint of a half-open fibre singular, and its restrictions along the constant
sections of the corner are endpoint-preserving coarsenings out of copies of `A`. -/
theorem IsEPNormal.cornerCons {m : ℕ} {A : LSTower B m C} (hA : A.IsEPNormal) (c : Corner) :
    (LSTower.cornerCons c A).IsEPNormal := by
  intro R hR
  refine isIso_of_isEP_of_injective R.map hR ?_
  cases c with
  | mid =>
    obtain ⟨g, hg⟩ := exists_pullId A
    obtain ⟨g', hg'⟩ := hg.exists_inv
    exact injective_of_isEP_cons (p := Bundle.unit B) (A := A) R.map hR
      (fun c _ _ => Bundle.HomOver.injective_of_unit c)
      fun e => ⟨OrderHom.id, e, rfl, hA.of_isIso hg'⟩
  | lo =>
    exact injective_of_isEP_cons (p := halfBundle 0 B) (A := A.pull (halfProj 0 B)) R.map hR
      (fun c hc hce => Bundle.HomOver.injective_of_isHalfOpen (Bundle.isHalfOpen_halfBundle 0)
        c hc hce) (halfSec_hyp hA 0)
  | hi =>
    exact injective_of_isEP_cons (p := halfBundle 1 B) (A := A.pull (halfProj 1 B)) R.map hR
      (fun c hc hce => Bundle.HomOver.injective_of_isHalfOpen (Bundle.isHalfOpen_halfBundle 1)
        c hc hce) (halfSec_hyp hA 1)

/-- **Corner levels carry endpoint-preserving coarsenings.** -/
theorem Coarsening.IsEP.exists_cornerCons {m : ℕ} {A D : LSTower B m C} {g : Coarsening A D}
    (hg : g.IsEP) (c : Corner) :
    ∃ g' : Coarsening (LSTower.cornerCons c A) (LSTower.cornerCons c D), g'.IsEP := by
  cases c with
  | mid => exact ⟨g.cons _, hg.cons _⟩
  | lo =>
    obtain ⟨h, hh, -⟩ := hg.exists_pull (halfProj 0 B)
    exact ⟨h.cons (halfBundle 0 B), hh.cons _⟩
  | hi =>
    obtain ⟨h, hh, -⟩ := hg.exists_pull (halfProj 1 B)
    exact ⟨h.cons (halfBundle 1 B), hh.cons _⟩

/-- **Endpoint-preserving normal forms commute with corner levels**:
`epnf (𝕋^c × D) ≅ 𝕋^c × epnf D`. -/
theorem exists_isIso_epnf_cornerCons {m : ℕ} (D : LSTower B m C) (c : Corner) :
    ∃ h : Coarsening (LSTower.cornerCons c D).epnf.tgt (LSTower.cornerCons c D.epnf.tgt),
      h.IsIso := by
  obtain ⟨g, hg⟩ := (isEPTop_epnf D).1.exists_cornerCons c
  obtain ⟨h, -, hh⟩ := exists_isIso_of_isEPNormal (LSTower.cornerCons c D).epnf.map g
    (isEPTop_epnf _).1 hg (isEPNormal_epnf _) ((isEPNormal_epnf D).cornerCons c)
  exact ⟨h, hh⟩

/-- **Corner cones are stable under corner levels**: `𝕋^c × (𝕋^σ × U) = 𝕋^{c σ} × U`. -/
theorem IsCornerCone.cornerCons {n : ℕ} {N : LSTower B n C} (h : N.IsCornerCone) (c : Corner) :
    (LSTower.cornerCons c N).IsCornerCone := by
  rcases h with ⟨σ, K, hK, g, hg⟩ | ⟨m, k, rfl, σ, U, hU, g, hg⟩
  · obtain ⟨g', hg'⟩ := exists_isIso_cornerCons_of_isIso c hg
    refine .inl ⟨Fin.cons c σ, K, hK, ?_⟩
    have e : cornerUnit K (n + 1) (Fin.cons c σ) = LSTower.cornerCons c (cornerUnit K n σ) := by
      change LSTower.cornerCons ((Fin.cons c σ : Fin (n + 1) → Corner) 0)
        (cornerUnit K n (Fin.tail (Fin.cons c σ : Fin (n + 1) → Corner))) = _
      rw [Fin.cons_zero, Fin.tail_cons]
    exact (exists_isIso_congr e).2 ⟨g', hg'⟩
  · obtain ⟨g', hg'⟩ := exists_isIso_cornerCons_of_isIso c hg
    refine .inr ⟨m, k + 1, rfl, Fin.cons c σ, U, hU, ?_⟩
    have e : U.cornerShift (k + 1) (Fin.cons c σ) = LSTower.cornerCons c (U.cornerShift k σ) := by
      change LSTower.cornerCons ((Fin.cons c σ : Fin (k + 1) → Corner) 0)
        (U.cornerShift k (Fin.tail (Fin.cons c σ : Fin (k + 1) → Corner))) = _
      rw [Fin.cons_zero, Fin.tail_cons]
    exact (exists_isIso_congr e).2 ⟨g', hg'⟩

/-- **The endpoint-preserving normal form of `𝕋^c × D` is a corner cone if that of `D` is.** -/
theorem isCornerCone_epnf_cornerCons {m : ℕ} {D : LSTower B m C} (h : D.epnf.tgt.IsCornerCone)
    (c : Corner) : (LSTower.cornerCons c D).epnf.tgt.IsCornerCone := by
  obtain ⟨g, hg⟩ := exists_isIso_epnf_cornerCons D c
  exact (h.cornerCons c).of_isIso hg

/-- **The endpoint-preserving normal form of `𝕋^σ × U` is a corner cone if that of `U` is.** -/
theorem isCornerCone_epnf_cornerShift {m : ℕ} {U : LSTower B (m + 1) C}
    (h : U.epnf.tgt.IsCornerCone) :
    (k : ℕ) → (σ : Fin k → Corner) → (U.cornerShift k σ).epnf.tgt.IsCornerCone
  | 0, _ => h
  | k + 1, σ => isCornerCone_epnf_cornerCons (isCornerCone_epnf_cornerShift h k (Fin.tail σ)) (σ 0)


/-- Relabelling along an order isomorphism keeps the corner cone property of the
endpoint-preserving normal form. -/
theorem isCornerCone_epnf_relabel {B : PartOrd.{0}} {n : ℕ} {P : Type u₁} [PartialOrder P]
    {Q : Type v₁} [PartialOrder Q] {Y : LSTower B n Q} (e : Q ≃o P)
    (h : Y.epnf.tgt.IsCornerCone) : (Y.relabel e.toHom').epnf.tgt.IsCornerCone := by
  obtain ⟨c, hc⟩ := exists_isIso_epnf_relabel Y e
  exact (h.relabel _ e.injective).of_isIso hc

end LSTower

/-! ### Local braces at corner cells -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {T' : Type v₁} [PartialOrder T']

/-- The restriction of a 1-truss along a surjective embedding is the 1-truss. -/
def restrictIsoOfSurjective (X : OneTrussStr T) (ι : T' ↪o T) (hι : X.IsFrameConvex ι)
    (hne : Nonempty T') (hs : Function.Surjective ι) : (X.restrict ι hι hne).Iso X where
  toOrderIso := RelIso.ofSurjective ι hs
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

end OneTrussStr

namespace Bundle

/-- **The half-open bundle restricted to the down-set of a singular cell is half-open**: the
singular cell of a half-open fibre lies above every cell of every earlier fibre. -/
theorem isHalfOpen_restrict_halfBundle (d : Fin 2) {B : PartOrd.{u}} (z : halfTot.{u} d B)
    (hz : (halfBundle d B).dim z = 0) : ((halfBundle d B).restrict z).IsHalfOpen d := by
  intro y
  obtain ⟨φ⟩ := isHalfOpen_halfBundle (B := B) d y.1
  refine ⟨(OneTrussStr.restrictIsoOfSurjective ((halfBundle d B).fibre y.1)
    ((halfBundle d B).restrictEmb z y) ((halfBundle d B).restrictEmb_convex z y)
    ((halfBundle d B).restrict_nonempty z y) fun w => ?_).trans φ⟩
  refine ⟨⟨⟨w.1, ⟨le_of_eq_of_le w.2 y.2, HalfTruss.le_iff.2 fun h => ?_⟩⟩, Subtype.ext w.2⟩, rfl⟩
  exact absurd (h.2.symm.trans hz) (by decide)

end Bundle

namespace STower

/-- **Endpoint-preserving ladders restrict to local braces.** -/
theorem IsEPCOver.localBraceOver {k : ℕ} {E E' F F' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {a : E →o E'} {f : F →o F'} (hf : IsEPCOver T T' a f) (x : F) (y : F')
    (hxy : f x = y) (b : E) (b' : E') (hab : a b = b') (hb : T.proj x = b)
    (hb' : T'.proj y = b') :
    IsEPCOver (T.localBraceOver x b hb) (T'.localBraceOver y b' hb')
      (a.restrictIic b b' hab.le) (f.restrictIic x y hxy.le) := by
  induction T generalizing F' b b' with
  | base =>
    cases T'
    change f = a at hf
    subst hf hxy
    cases hb
    cases hb'
    exact OrderHom.ext _ _ rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨g, hg, c, rfl, hc, he⟩ := hf
    have hpy : g (p.proj x) = p'.proj y := (c.proj_toFun x).symm.trans (congrArg p'.proj hxy)
    exact ⟨_, ih hg (p.proj x) (p'.proj y) hpy b b' hab hb hb', c.restrict x y hxy.le, rfl,
      hc.restrict x y hxy, he.restrict x y hxy.le⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]

/-- **The local brace of a pullback is the pullback of the local brace**, up to labelled
isomorphism: the restriction of the top map of the pullback to local braces lifts through the
pullback of the local brace, endpoint-preservingly and injectively. -/
theorem exists_isIso_localBraceOver_pull {k : ℕ} {E E' : PartOrd.{u}} (A : LSTower E k C)
    (G : E' →o E) (y : (A.pull G).top) (e' : E') (he : (A.pull G).tower.proj y = e') (e : E)
    (hGe : G e' = e) (hx : A.tower.proj (STower.pullMap A.tower G y) = e) :
    ∃ c : Coarsening ((A.pull G).localBraceOver y e' he)
      ((A.localBraceOver (STower.pullMap A.tower G y) e hx).pull (G.restrictIic e' e hGe.le)),
      c.IsIso := by
  let G' : PartOrd.of (Set.Iic e') →o PartOrd.of (Set.Iic e) := G.restrictIic e' e hGe.le
  let Tb := A.tower.localBraceOver (STower.pullMap A.tower G y) e hx
  have h₁ := (STower.isEPCOver_pullMap A.tower G).localBraceOver y _ rfl e' e hGe he hx
  obtain ⟨f', hf', hfe⟩ := h₁.lift G' OrderHom.id rfl
  have hf'' := STower.IsEPCOver.isEPCoarsening hf'
  have hval : ∀ w, (STower.pullMap Tb G' (f' w)).1 = STower.pullMap A.tower G w.1 := fun w => by
    have h := congrArg Subtype.val (DFunLike.congr_fun hfe w)
    exact h
  let c : Coarsening ((A.pull G).localBraceOver y e' he)
      ((A.localBraceOver (STower.pullMap A.tower G y) e hx).pull G') :=
    ⟨f', hf''.isCoarsening, comp_label_eq
      (F₁ := f'.monotone.functor ⋙ (STower.pullMap Tb G').monotone.functor ⋙
        (OrderHom.iicVal (STower.pullMap A.tower G y)).monotone.functor)
      (F₂ := (OrderHom.iicVal y).monotone.functor ⋙ (STower.pullMap A.tower G).monotone.functor)
      hval A.label⟩
  refine ⟨c, isIso_of_isEP_of_injective c hf'' fun w₁ w₂ h => ?_⟩
  have p₁ : STower.pullMap A.tower G w₁.1 = STower.pullMap A.tower G w₂.1 :=
    (hval w₁).symm.trans ((congrArg (fun t => (STower.pullMap Tb G' t).1) h).trans (hval w₂))
  have p₂ : (A.tower.pull G).proj w₁.1 = (A.tower.pull G).proj w₂.1 := by
    have e₁ := hf'.proj_apply w₁
    have e₂ := hf'.proj_apply w₂
    have e₃ : ((A.tower.pull G).localBraceOver y e' he).proj w₁ =
        ((A.tower.pull G).localBraceOver y e' he).proj w₂ :=
      e₁.symm.trans ((congrArg _ h).trans e₂)
    exact (STower.localBraceOver_proj_val _ _ _ _ w₁).symm.trans
      ((congrArg Subtype.val e₃).trans (STower.localBraceOver_proj_val _ _ _ _ w₂))
  exact Subtype.ext (STower.pullMap_injOn A.tower G p₁ p₂)

/-- **The labelled local brace in a tower with a bundle underneath** is the local brace in the
upper tower with the restricted bundle underneath. -/
theorem exists_isIso_localBraceOver_cons {n : ℕ} {E : PartOrd.{u}} (p : Bundle B E)
    (A : LSTower E n C) (y : A.top)
    (hb : (STower.cons p A.tower).proj y = p.proj (A.tower.proj y)) :
    ∃ c : Coarsening ((A.cons p).localBraceOver y _ hb)
      ((A.localBraceOver y _ rfl).cons (p.restrict (A.tower.proj y))), c.IsIso := by
  have hT := STower.localBraceOver_cons p A.tower y hb
  let i : Coarsening ((A.cons p).localBraceOver y _ hb)
      ((A.localBraceOver y _ rfl).cons (p.restrict (A.tower.proj y))) :=
    ⟨OrderHom.id, by
      change (STower.cons p A.tower).localBraceOver y _ hb |>.IsCoarsening _ _
      rw [hT]; exact .id _, rfl⟩
  let i' : Coarsening ((A.localBraceOver y _ rfl).cons (p.restrict (A.tower.proj y)))
      ((A.cons p).localBraceOver y _ hb) :=
    ⟨OrderHom.id, by
      change STower.IsCoarsening _ ((STower.cons p A.tower).localBraceOver y _ hb) _
      rw [hT]; exact .id _, rfl⟩
  exact ⟨i, Coarsening.isIso_of_comp_eq_id (d := i') (Coarsening.eq_id _)⟩

variable {P : Type u₁} [PartialOrder P]

section TopSection

variable {m : ℕ} {E : PartOrd.{u}} (L : LSTower B m P) (π : E →o B) (s : B →o E)
  (hs : ∀ b, π (s b) = b) (htop : ∀ e, e ≤ s (π e))

/-- The lift of a cell of `L` to `L.pull π` along a section `s`. -/
noncomputable def secLift (a : L.top) : (L.pull π).top :=
  (STower.exists_pullMap_eq L.tower π (x := a) (p := s (L.tower.proj a)) (hs _).symm).choose

lemma pullMap_secLift (a : L.top) : STower.pullMap L.tower π (secLift L π s hs a) = a :=
  (STower.exists_pullMap_eq L.tower π (x := a) (p := s (L.tower.proj a)) (hs _).symm).choose_spec.1

lemma proj_secLift (a : L.top) :
    (L.tower.pull π).proj (secLift L π s hs a) = s (L.tower.proj a) :=
  (STower.exists_pullMap_eq L.tower π (x := a) (p := s (L.tower.proj a)) (hs _).symm).choose_spec.2

include htop in
/-- A cell lies below the lift of its image along a top section. -/
lemma le_secLift (y : (L.pull π).top) : y ≤ secLift L π s hs (STower.pullMap L.tower π y) := by
  have hpy := STower.proj_pullMap L.tower π y
  obtain ⟨x', hx', hpx, hpp⟩ := STower.exists_pull_lift L.tower π
    (secLift L π s hs (STower.pullMap L.tower π y)) (x := STower.pullMap L.tower π y)
    (p := (L.tower.pull π).proj y) (by rw [pullMap_secLift])
    (by rw [proj_secLift, hpy]; exact htop _) hpy.symm
  obtain rfl : x' = y := STower.pullMap_injOn L.tower π hpx hpp
  exact hx'

/-- Lifts along a monotone section are monotone. -/
lemma secLift_mono {a a' : L.top} (h : a ≤ a') : secLift L π s hs a ≤ secLift L π s hs a' := by
  obtain ⟨x', hx', hpx, hpp⟩ := STower.exists_pull_lift L.tower π (secLift L π s hs a')
    (x := a) (p := s (L.tower.proj a)) (by rw [pullMap_secLift]; exact h)
    (by rw [proj_secLift]; exact s.monotone (L.tower.proj.monotone h)) (hs _)
  have : x' = secLift L π s hs a := STower.pullMap_injOn L.tower π
    (hpx.trans (pullMap_secLift L π s hs a).symm) (hpp.trans (proj_secLift L π s hs a).symm)
  exact this ▸ hx'

/-- **The components of a tower pulled back along a map with a top section are the components
of the tower.** -/
noncomputable def compIsoPull : Comp (L.pull π).labelHom ≃o Comp L.labelHom :=
  Comp.isoOf (L.pull π).labelHom L.labelHom (STower.pullMap L.tower π) (secLift L π s hs)
    (pullMap_secLift L π s hs)
    (fun _ _ hab hl => SameComp.of_le (.inl ((STower.pullMap L.tower π).monotone hab)) hl)
    (fun y y' hyy hl => SameComp.of_le (.inl (secLift_mono L π s hs hyy)) (by
      change L.labelHom (STower.pullMap L.tower π _) = L.labelHom (STower.pullMap L.tower π _)
      rw [pullMap_secLift, pullMap_secLift]
      exact hl))
    (fun a => (SameComp.of_le (.inl (le_secLift L π s hs htop a)) (by
      change L.labelHom (STower.pullMap L.tower π _) = L.labelHom (STower.pullMap L.tower π _)
      rw [pullMap_secLift])).symm)
    (fun _ _ hyy => (Comp.mk _).monotone (secLift_mono L π s hs hyy))

lemma compIsoPull_mk (y : (L.pull π).top) :
    compIsoPull L π s hs htop (Comp.mk _ y) = Comp.mk L.labelHom (STower.pullMap L.tower π y) :=
  rfl

end TopSection


/-- The singular constant section of the half-open bundle is a top section. -/
lemma le_halfSec (d : Fin 2) (E : PartOrd.{u}) (e : halfTot.{u} d E) :
    e ≤ halfSec d 0 E (halfProj d E e) :=
  ⟨le_rfl, HalfTruss.le_iff.2 fun h => absurd h.2 (by
    change (halfTruss.{u} d).dim (HalfTruss.ofDim d 0) ≠ 1
    rw [HalfTruss.dim_ofDim]; decide)⟩

/-- **The component splitting of a half-open corner level** is the corner level of the
component splitting, relabelled along the isomorphism of components. -/
lemma ccs_cons_half {m : ℕ} (d : Fin 2) {E : PartOrd.{u}} (L : LSTower E m P) :
    (LSTower.cons (E := halfTot d E) (halfBundle d E) (L.pull (halfProj d E))).ccs =
      (LSTower.cons (E := halfTot d E) (halfBundle d E) (L.ccs.pull (halfProj d E))).relabel
        (compIsoPull L (halfProj d E) (halfSec d 0 E) (fun _ => rfl)
          (le_halfSec d E)).symm.toHom' :=
  congrArg (LSTower.mk _ _) (StratCoarsening.functor_ext fun w =>
    ((compIsoPull L (halfProj d E) (halfSec d 0 E) (fun _ => rfl)
      (le_halfSec d E)).symm_apply_apply (Comp.mk _ w)).symm)

end LSTower

/-! ### Compact combinatorial conicality at corner cells -/

namespace LSTower

variable {B : PartOrd.{0}} {C : Type u₁} [Category.{v₁} C] {P : Type u₁} [PartialOrder P]

/-- Both half-open corner levels keep corner cones in normal form. -/
theorem isCornerCone_epnf_cons_half {m : ℕ} (d : Fin 2) {E : PartOrd.{0}} {D : LSTower E m C}
    (h : D.epnf.tgt.IsCornerCone) :
    (LSTower.cons (E := halfTot d E) (halfBundle d E)
      (D.pull (halfProj d E))).epnf.tgt.IsCornerCone := by
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · exact isCornerCone_epnf_cornerCons h .lo
  · exact isCornerCone_epnf_cornerCons h .hi

/-- **Compact combinatorial conicality at a corner cell of a half-open level** (MD
arXiv:2208.13758, Lemma 2.3.1 (1), compact case, one half-open level): at a cell of
`𝕋^± × A` over the singular end of the corner, the local brace is `𝕋^± × ` the local brace of the
image cell, and normal forms commute with corner levels. -/
theorem isCompactCombConicalAt_cons_half {m : ℕ} (d : Fin 2) (A : LSTower B m P)
    (y : (A.pull (halfProj d B)).top)
    (hy : (halfBundle d B).dim ((A.tower.pull (halfProj d B)).proj y) = 0)
    (hA : A.IsCompactCombConicalAt (STower.pullMap A.tower (halfProj d B) y)) :
    (LSTower.cons (E := halfTot d B) (halfBundle d B)
      (A.pull (halfProj d B))).IsCompactCombConicalAt y := by
  set z := (A.tower.pull (halfProj d B)).proj y
  set x := STower.pullMap A.tower (halfProj d B) y
  have hx : A.tower.proj x = halfProj d B z := STower.proj_pullMap A.tower _ y
  have hb : (STower.cons (halfBundle d B) (A.pull (halfProj d B)).tower).proj y =
      (halfBundle d B).proj z := by
    rw [STower.proj_cons]; rfl
  rw [isCompactCombConicalAt_iff_over (LSTower.cons (E := halfTot d B) (halfBundle d B)
    (A.pull (halfProj d B))) y _ hb]
  obtain ⟨i, hi⟩ := exists_isIso_localBraceOver_cons (halfBundle d B) (A.pull (halfProj d B)) y hb
  obtain ⟨g, hg⟩ := exists_isIso_localBraceOver_pull A (halfProj d B) y z rfl _ rfl hx
  have hp := Bundle.isHalfOpen_restrict_halfBundle d z hy
  have hV : ∃ g : Coarsening ((A.pull (halfProj d B)).localBraceOver y z rfl)
      ((A.localBraceOver x _ hx).pull ((halfBundle d B).restrict z).proj), g.IsIso := ⟨g, hg⟩
  obtain ⟨j, hj⟩ := exists_isIso_cons_pull hp.toHalf hp.isCoarsening_toHalf hp.ofHalf
    hp.isCoarsening_ofHalf hV
  refine (isCornerCone_epnf_ccs_iff (i.comp j).compIso (i.comp j).toFun (hi.comp hj).isEP
    fun _ => rfl).1 ?_
  refine (congrArg (fun L => L.epnf.tgt.IsCornerCone)
    (ccs_cons_half d (A.localBraceOver x _ hx))).mpr ?_
  refine isCornerCone_epnf_relabel _ (isCornerCone_epnf_cons_half d ?_)
  exact (isCompactCombConicalAt_iff_over A x _ hx).1 hA

/-- **Compact combinatorial conicality at a cell of an open corner level** (MD
arXiv:2208.13758, Lemma 2.3.1 (1), one open level): the local brace of `𝕋 × A` at a cell is `𝕋 ×`
the local brace in `A`. -/
theorem isCompactCombConicalAt_cons_unit {m : ℕ} (A : LSTower B m P) (y : A.top)
    (hA : A.IsCompactCombConicalAt y) : (A.cons (Bundle.unit B)).IsCompactCombConicalAt y := by
  have hb : (STower.cons (Bundle.unit B) A.tower).proj y =
      (Bundle.unit B).proj (A.tower.proj y) := by
    rw [STower.proj_cons]; rfl
  rw [isCompactCombConicalAt_iff_over (A.cons (Bundle.unit B)) y _ hb]
  set L₀ := A.localBraceOver y _ rfl
  set p : Bundle (PartOrd.of (Set.Iic ((Bundle.unit B).proj (A.tower.proj y))))
      (Set.Iic (A.tower.proj y)) := (Bundle.unit B).restrict (A.tower.proj y)
  obtain ⟨i, hi⟩ := exists_isIso_localBraceOver_cons (Bundle.unit B) A y hb
  have hp : p.IsPointRegular := (Bundle.isPointRegular_unit B).restrict _
  have hpid : p.proj = OrderHom.id := OrderHom.ext _ _ (funext fun a => Subtype.ext rfl)
  obtain ⟨k₁, hk₁⟩ := exists_pullId L₀
  obtain ⟨k₁', hk₁'⟩ := hk₁.exists_inv
  have hV : ∃ g : Coarsening L₀ (L₀.pull p.proj), g.IsIso := by
    rw [hpid]; exact ⟨k₁', hk₁'⟩
  obtain ⟨j, hj⟩ := exists_isIso_cons_pull (Bundle.toUnit p) (Bundle.isCoarsening_toUnit p)
    (Bundle.IsPointRegular.ofUnit hp) (Bundle.IsPointRegular.isCoarsening_ofUnit hp) hV
  refine (isCornerCone_epnf_ccs_iff ((i.comp j).comp (k₁.cons _)).compIso
    ((i.comp j).comp (k₁.cons _)).toFun ((hi.comp hj).comp (Coarsening.IsIso.cons' _ hk₁)).isEP
    fun _ => rfl).1 ?_
  exact isCornerCone_epnf_cornerCons ((isCompactCombConicalAt_iff_over A y _ rfl).1 hA) .mid

variable {m : ℕ}

/-- **Corner cells** of `𝕋^c × A`: over the singular end of a half-open corner (any cell for the
open corner). -/
def IsCornerCell : (c : Corner) → (A : LSTower B m C) → (LSTower.cornerCons c A).top → Prop
  | .mid, _, _ => True
  | .lo, A, y => (halfBundle 0 B).dim ((A.tower.pull (halfProj 0 B)).proj y) = 0
  | .hi, A, y => (halfBundle 1 B).dim ((A.tower.pull (halfProj 1 B)).proj y) = 0

/-- **Compact combinatorial conicality at corner cells of one corner level** (MD
arXiv:2208.13758, Lemma 2.3.1 (1), compact case, one level): `𝕋^c × A` is compact
combinatorially conical at a corner cell if `A` is at its image. -/
theorem isCompactCombConicalAt_cornerCons (c : Corner) (A : LSTower B m P)
    (y : (LSTower.cornerCons c A).top) (hy : IsCornerCell c A y)
    (hA : A.IsCompactCombConicalAt (cornerConsProj c A y)) :
    (LSTower.cornerCons c A).IsCompactCombConicalAt y := by
  cases c with
  | mid => exact isCompactCombConicalAt_cons_unit A y hA
  | lo => exact isCompactCombConicalAt_cons_half 0 A y hy hA
  | hi => exact isCompactCombConicalAt_cons_half 1 A y hy hA

/-- **Corner cells of `𝕋^σ × U`**: corner cells at every corner level. -/
def IsCornerCellShift (U : LSTower B (m + 1) C) :
    (k : ℕ) → (σ : Fin k → Corner) → (U.cornerShift k σ).top → Prop
  | 0, _, _ => True
  | k + 1, σ, y => IsCornerCell (σ 0) (U.cornerShift k (Fin.tail σ)) y ∧
      IsCornerCellShift U k (Fin.tail σ) (cornerConsProj (σ 0) _ y)

/-- **Compact combinatorial conicality of corner products at corner cells** (MD
arXiv:2208.13758, Lemma 2.3.1 (1), compact case, in truss form): `𝕋^σ × U` is compact
combinatorially conical at every corner cell over a cell where `U` is. -/
theorem isCompactCombConicalAt_cornerShift (U : LSTower B (m + 1) P) :
    (k : ℕ) → (σ : Fin k → Corner) → (y : (U.cornerShift k σ).top) →
      IsCornerCellShift U k σ y → U.IsCompactCombConicalAt (cornerShiftProj U k σ y) →
        (U.cornerShift k σ).IsCompactCombConicalAt y
  | 0, _, _, _, h => h
  | k + 1, σ, y, ⟨h₀, h₁⟩, h => isCompactCombConicalAt_cornerCons (σ 0) _ y h₀
      (isCompactCombConicalAt_cornerShift U k (Fin.tail σ) _ h₁ h)

end LSTower

end FCT.Truss
