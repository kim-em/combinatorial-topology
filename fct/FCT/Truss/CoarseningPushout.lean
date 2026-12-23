module

public import FCT.Truss.StratifiedEndPres

/-!
# Pushouts of truss coarsenings: DD Rmk. 5.71

`docs/ReferenceResults.md` row CN8, PLAN §5.3 B5.  DD (arXiv:2112.14700, Rmk. 5.71) remark that
the square of truss coarsenings built in the proof of Prop. 5.69 from a mesh join is a pushout of
the two coarsenings, and that these pushouts can be shown to exist by purely combinatorial
arguments; they do not give those arguments.  This file proves the combinatorial statement for
DD's coarsenings, the endpoint-preserving ones (`STower.IsEPCoarsening`, which on fibrewise-open
towers are all coarsenings): two endpoint-preserving coarsenings `A → D₁`, `A → D₂` of a labelled
tower over a finite base have a pushout in the category of labelled towers and
endpoint-preserving coarsenings (`LSTower.exists_pushout`).  No meshes are used.

## The argument

1. **Descent** (`STower.IsEPCoarsening.descend`).  If `f : T → T₁` is an endpoint-preserving
   coarsening, `g : T → T₂` a coarsening, and `g` is constant on the fibres of the top map of
   `f`, then `g` factors through `f` by a coarsening.  The lower levels inherit the hypothesis
   because fibre maps are surjective; on fibres the factor is a 1-truss coarsening because a
   non-retained singular element of `f` either has a regular neighbour identified with it, or is
   a singular point fibre, which `f` keeps singular (`OneTrussStr.Hom.ret_subset_of_ker`).
   Without endpoint preservation this fails: `{s} → {r}` and the identity of `{s}`.
2. **Meets** (`LSTower.exists_meet`).  Label `A` additionally by the pair of top maps
   `e ↦ (c₁ e, c₂ e)`.  The terminal endpoint-preserving coarsening of the relabelled tower
   (`LSTower.exists_isEPTop`) is the coarsest endpoint-preserving coarsening through which both
   `c₁` and `c₂` factor: factorisations through it exist by descent, and every common refinement
   carries the pair labelling.
3. **Joins** (`LSTower.exists_join`).  Over a finite base the sizes of coarsenings are bounded
   (`STower.size`).  Among the common endpoint-preserving coarsenings of `c₁` and `c₂` (the
   terminal one is such), take one of largest size.  Its meet with any other common coarsening
   is again common and maps to it by a size-preserving coarsening, an isomorphism
   (`Coarsening.isIso_of_size_eq`), so it lies below every common coarsening.
4. **Pushouts** (`LSTower.exists_pushout`).  The join, read in the category of coarsenings:
   factorisations are unique because coarsenings are epimorphisms.

## Main declarations

* `OneTrussStr.Hom.ret_subset_of_ker`.
* **`STower.IsEPCoarsening.descend`**, `LSTower.Coarsening.exists_descend`.
* **`LSTower.exists_meet`**: coarsest common refinements of endpoint-preserving coarsenings, over
  any base.
* **`LSTower.exists_join`**, **`LSTower.exists_pushout`** (DD Rmk. 5.71, finite base),
  `LSTower.exists_pushout_of_isFibOpen` (fibrewise-open towers: all coarsenings).
* `Tests.not_descend`: descent fails without endpoint preservation.

## Scope

The pushout is taken in the wide subcategory of endpoint-preserving coarsenings, which are DD's
truss coarsenings; DD's remark speaks of the category of all truss maps, which is not treated
here.  The identification of the pushout with the entrance path truss of the mesh join of the
proof of Prop. 5.69 is not treated either.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u₁ v₁

/-! ### Descent at one level -/

namespace OneTrussStr.Hom

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U] {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-- **Retained sets under descent.**  If `F` is endpoint-preserving, `G` is regular,
and `G` is constant on the fibres of `F`, then `G` retains no more than `F`. -/
theorem ret_subset_of_ker {F : Hom X Y} {G : Hom X Z} (hFe : F.IsEndPres) (hG : G.IsRegular)
    (hker : ∀ a b, F.toFun a = F.toFun b → G.toFun a = G.toFun b) :
    G.ret ⊆ F.ret := by
  intro a ha
  refine ⟨ha.1, ?_⟩
  by_cases hpt : ∀ c, c = a
  · exact hFe a ⟨.inl fun b => by rw [hpt b]; exact X.fLE_refl a, ha.1⟩
  · push Not at hpt
    obtain ⟨c, hc⟩ := hpt
    obtain ⟨r, hr, hra⟩ := X.exists_reg_lt ha.1 hc
    by_contra hne
    have he : F.toFun r = F.toFun a :=
      Y.eq_of_le_of_dim_eq_one (F.face_mono hra.le) (Y.dim_eq_one_of_ne_zero hne)
    have := hG r hr
    rw [hker r a he, ha.2] at this
    exact absurd this (by decide)

end OneTrussStr.Hom

/-! ### Descent for towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- The kernel condition descends one level: fibre maps of coarsenings are surjective. -/
lemma ker_lower {E E₁ E₂ F F₁ F₂ : Type u} [PartialOrder E] [PartialOrder E₁] [PartialOrder E₂]
    [PartialOrder F] [PartialOrder F₁] [PartialOrder F₂] {p : Bundle E F} {p₁ : Bundle E₁ F₁}
    {p₂ : Bundle E₂ F₂} {a : E →o E₁} {b : E →o E₂} {c : Bundle.HomOver p p₁ a}
    (d : Bundle.HomOver p p₂ b) (hc : c.IsCoarsening)
    (hker : ∀ e e', c.toFun e = c.toFun e' → d.toFun e = d.toFun e') {x x' : E}
    (h : a x = a x') : b x = b x' := by
  obtain ⟨z, hz⟩ := Bundle.proj_surjective p₁ (a x)
  obtain ⟨e, he, hez⟩ := Bundle.HomOver.exists_preimage hc hz
  obtain ⟨e', he', hez'⟩ := Bundle.HomOver.exists_preimage hc (hz.trans h)
  have := congrArg p₂.proj (hker e e' (hez.trans hez'.symm))
  rwa [d.proj_toFun, d.proj_toFun, he, he'] at this

/-- **Descent.**  If `f` is an endpoint-preserving coarsening, `g` a coarsening out of the same
tower, and `g` is constant on the fibres of `f`, then `g = h ∘ f` for a coarsening `h`. -/
theorem IsEPCoarsening.descend {n : ℕ} {F F₁ F₂ : PartOrd.{u}} {T : STower B n F}
    {T₁ : STower B n F₁} {T₂ : STower B n F₂} {f : F →o F₁} {g : F →o F₂}
    (hf : T.IsEPCoarsening T₁ f) (hg : T.IsCoarsening T₂ g)
    (hker : ∀ e e', f e = f e' → g e = g e') :
    ∃ h : F₁ →o F₂, T₁.IsCoarsening T₂ h ∧ ∀ e, h (f e) = g e := by
  induction T generalizing F₁ F₂ with
  | base =>
    cases T₁; cases T₂
    obtain rfl : f = OrderHom.id := hf
    obtain rfl : g = OrderHom.id := hg
    exact ⟨OrderHom.id, rfl, fun _ => rfl⟩
  | @snoc n E F T p ih =>
    cases T₁ with | @snoc _ E₁ F₁ T₁ p₁ =>
    cases T₂ with | @snoc _ E₂ F₂ T₂ p₂ =>
    have hfc := hf.isCoarsening
    obtain ⟨a, ha, c, rfl, hc, hce⟩ := hf
    obtain ⟨b, hb, d, rfl, hd⟩ := hg
    obtain ⟨k, hk, hka⟩ := ih ha hb fun x x' h => ker_lower d hc hker h
    have hs := hc.surjective ha.isCoarsening.surjective
    let h₀ : F₁ → F₂ := fun z => d.toFun (Function.surjInv hs z)
    have hh₀ : ∀ e, h₀ (c.toFun e) = d.toFun e := fun e => hker _ _ (Function.surjInv_eq hs _)
    let h : F₁ →o F₂ := ⟨h₀, fun u v huv => by
      obtain ⟨e, rfl⟩ := hs v
      obtain ⟨e₀, he₀, rfl⟩ := hfc.exists_le_of_le_map huv
      rw [hh₀, hh₀]
      exact d.toFun.monotone he₀⟩
    have hhc : ∀ e, h (c.toFun e) = d.toFun e := hh₀
    have hproj : ∀ z, p₂.proj (h z) = k (p₁.proj z) := fun z => by
      obtain ⟨e, rfl⟩ := hs z
      rw [hhc, d.proj_toFun, c.proj_toFun, hka]
    let d' : Bundle.HomOver p₁ p₂ k :=
      { toFun := h
        proj_toFun := hproj
        frame_mono := fun y s t hst => by
          obtain ⟨x, rfl⟩ := ha.isCoarsening.surjective y
          obtain ⟨σ, hσ, hσs⟩ := Bundle.HomOver.exists_preimage hc s.2
          obtain ⟨τ, hτ, hτt⟩ := Bundle.HomOver.exists_preimage hc t.2
          by_cases hne : s = t
          · subst hne
            exact (p₂.fibre _).fLE_refl _
          have hlt := (p₁.fibre (a x)).fLT_of_fLE_of_ne hst hne
          have e1 : (c.fib x).toFun ⟨σ, hσ⟩ = s := Subtype.ext hσs
          have e2 : (c.fib x).toFun ⟨τ, hτ⟩ = t := Subtype.ext hτt
          rw [← e1, ← e2] at hlt
          have hlt' := OneTrussStr.Hom.fLT_of_map_fLT (F := c.fib x) hlt
          have := d.frame_mono x ((p.fibre x).fLE_of_fLT hlt')
          refine (p₂.fLE_congr (hka x).symm ?_ ?_ _ _ _ _).1 this
          · rw [← hσs]; exact (hhc σ).symm
          · rw [← hτt]; exact (hhc τ).symm }
    have hd' : d'.IsCoarsening := by
      refine (Bundle.HomOver.isCoarsening_iff' d').2 ⟨fun z hz => ?_, fun y w hw => ?_⟩
      · obtain ⟨e, rfl⟩ := hs z
        change p₂.dim (h (c.toFun e)) = 1
        rw [hhc]
        by_contra hne
        have hd0 : p₂.dim (d.toFun e) = 0 := by
          rcases OneTrussStr.fin2_eq_zero_or_one (p₂.dim (d.toFun e)) with h0 | h1
          · exact h0
          · exact absurd h1 hne
        have hsub := OneTrussStr.Hom.ret_subset_of_ker (hce (p.proj e))
          (hd (p.proj e)).1 (fun s t hst => Subtype.ext (hker s.1 t.1 (congrArg Subtype.val hst)))
        have hmem : (⟨e, rfl⟩ : {e' : F // p.proj e' = p.proj e}) ∈ (d.fib (p.proj e)).ret :=
          ⟨(p.dim_eq_fibre _).trans (Bundle.HomOver.dim_eq_zero_of_map hd hd0),
            (p₂.dim_eq_fibre _).trans hd0⟩
        have := (hsub hmem).2
        rw [p₁.dim_eq_fibre] at this
        change p₁.dim (c.toFun e) = 0 at this
        rw [this] at hz
        exact absurd hz (by decide)
      · obtain ⟨x, rfl⟩ := ha.isCoarsening.surjective y
        obtain ⟨e, he, rfl⟩ := Bundle.HomOver.exists_preimage hd (hw.trans (hka x))
        exact ⟨c.toFun e, by rw [c.proj_toFun, he], hhc e⟩
    exact ⟨h, ⟨k, hk, d', rfl, hd'⟩, hhc⟩

end STower

/-! ### Meets, joins and pushouts of labelled coarsenings -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C] {A D₁ D₂ : LSTower B n C}

/-- Labels descend along coarsenings: functors out of the target are determined by their
composites with the total map, since total maps of coarsenings lift face relations. -/
theorem Coarsening.functor_cancel {D : LSTower B n C} (c : Coarsening A D) {C' : Type*}
    [Category C'] {G H : D.top ⥤ C'}
    (h : c.toFun.monotone.functor ⋙ G = c.toFun.monotone.functor ⋙ H) : G = H := by
  have hl : ∀ y y' : D.top, y ≤ y' → ∃ x x', x ≤ x' ∧ c.toFun x = y ∧ c.toFun x' = y' := by
    intro y y' hy
    obtain ⟨x', rfl⟩ := c.surjective y'
    obtain ⟨x, hx, rfl⟩ := c.isCoarsening.exists_le_of_le_map hy
    exact ⟨x, x', hx, rfl, rfl⟩
  refine CategoryTheory.Functor.ext (fun y => ?_) (fun y y' u => ?_)
  · obtain ⟨x, -, -, rfl, -⟩ := hl y y le_rfl
    exact Functor.congr_obj h x
  · obtain ⟨x, x', hxx, rfl, rfl⟩ := hl y y' u.le
    rw [show u = c.toFun.monotone.functor.map (homOfLE hxx) from Subsingleton.elim _ _]
    exact Functor.congr_hom h (homOfLE hxx)

/-- **Labelled descent.**  A labelled coarsening `g` that is constant on the fibres of an
endpoint-preserving coarsening `c` factors through `c`. -/
theorem Coarsening.exists_descend (c : Coarsening A D₁) (hc : c.IsEP) (g : Coarsening A D₂)
    (hker : ∀ e e', c.toFun e = c.toFun e' → g.toFun e = g.toFun e') :
    ∃ h : Coarsening D₁ D₂, c.comp h = g := by
  obtain ⟨h, hh, he⟩ := STower.IsEPCoarsening.descend hc g.isCoarsening hker
  refine ⟨⟨h, hh, c.functor_cancel ?_⟩, Coarsening.ext he⟩
  rw [← Functor.assoc, ← Coarsening.functor_comp, c.label,
    show h.comp c.toFun = g.toFun from OrderHom.ext _ _ (funext he), g.label]

/-- **Meets.**  Two coarsenings of `A`, over any base, have a coarsest common refinement among
endpoint-preserving coarsenings: the terminal endpoint-preserving coarsening of
`A` relabelled by the pair of top maps. -/
theorem exists_meet (c₁ : Coarsening A D₁) (c₂ : Coarsening A D₂) :
    ∃ M : Out A, M.map.IsEP ∧ M ≤ ⟨D₁, c₁⟩ ∧ M ≤ ⟨D₂, c₂⟩ ∧
      ∀ R : Out A, R.map.IsEP → R ≤ ⟨D₁, c₁⟩ → R ≤ ⟨D₂, c₂⟩ → R ≤ M := by
  let G : A.top → D₁.top × D₂.top := fun e => (c₁.toFun e, c₂.toFun e)
  let A' : LSTower B n (C × Codiscrete (D₁.top × D₂.top)) :=
    ⟨A.top, A.tower, A.label.prod' (Codiscrete.functor G)⟩
  obtain ⟨Q, hQ⟩ := exists_isEPTop A'
  have hlab : ∀ e, Q.tgt.label.obj (Q.map.toFun e) = A'.label.obj e :=
    fun e => Functor.congr_obj Q.map.label e
  have hker : ∀ e e', Q.map.toFun e = Q.map.toFun e' →
      c₁.toFun e = c₁.toFun e' ∧ c₂.toFun e = c₂.toFun e' := fun e e' h => by
    have := (hlab e).symm.trans ((congrArg Q.tgt.label.obj h).trans (hlab e'))
    exact ⟨congrArg (fun z => z.2.as.1) this, congrArg (fun z => z.2.as.2) this⟩
  let N : LSTower B n C := ⟨Q.tgt.top, Q.tgt.tower, Q.tgt.label ⋙ CategoryTheory.Prod.fst C _⟩
  let q : Coarsening A N := ⟨Q.map.toFun, Q.map.isCoarsening, by
    change Q.map.toFun.monotone.functor ⋙ (Q.tgt.label ⋙ CategoryTheory.Prod.fst C _) = A.label
    rw [← Functor.assoc, Q.map.label]
    rfl⟩
  have hq : q.IsEP := hQ.1
  refine ⟨⟨N, q⟩, hq, q.exists_descend hq c₁ fun e e' h => (hker e e' h).1,
    q.exists_descend hq c₂ fun e e' h => (hker e e' h).2, ?_⟩
  rintro R hR ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
  have e₁ : ∀ e, k₁.toFun (R.map.toFun e) = c₁.toFun e :=
    fun e => congrArg (fun m : Coarsening A D₁ => m.toFun e) hk₁
  have e₂ : ∀ e, k₂.toFun (R.map.toFun e) = c₂.toFun e :=
    fun e => congrArg (fun m : Coarsening A D₂ => m.toFun e) hk₂
  let K : R.tgt.top → D₁.top × D₂.top := fun z => (k₁.toFun z, k₂.toFun z)
  have hK : R.map.toFun.monotone.functor ⋙ Codiscrete.functor K = Codiscrete.functor G :=
    CategoryTheory.Functor.ext (fun e => by
      change Codiscrete.mk (k₁.toFun (R.map.toFun e), k₂.toFun (R.map.toFun e)) =
        Codiscrete.mk (c₁.toFun e, c₂.toFun e)
      rw [e₁, e₂]) fun _ _ _ => Subsingleton.elim _ _
  let R' : Out A' := ⟨⟨R.tgt.top, R.tgt.tower, R.tgt.label.prod' (Codiscrete.functor K)⟩,
    ⟨R.map.toFun, R.map.isCoarsening, by
      change (R.map.toFun.monotone.functor ⋙ R.tgt.label).prod'
        (R.map.toFun.monotone.functor ⋙ Codiscrete.functor K) =
          A.label.prod' (Codiscrete.functor G)
      rw [R.map.label, hK]⟩⟩
  obtain ⟨h, eh⟩ := hQ.2 R' hR
  refine ⟨⟨h.toFun, h.isCoarsening, ?_⟩,
    Coarsening.ext fun e => congrArg (fun m : Coarsening A' Q.tgt => m.toFun e) eh⟩
  change h.toFun.monotone.functor ⋙ (Q.tgt.label ⋙ CategoryTheory.Prod.fst C _) = R.tgt.label
  rw [← Functor.assoc, h.label]
  rfl

/-- **Joins.**  Over a finite base, two endpoint-preserving coarsenings of `A` have a finest common
endpoint-preserving coarsening. -/
theorem exists_join [Finite B] (c₁ : Coarsening A D₁) (c₂ : Coarsening A D₂) (h₁ : c₁.IsEP)
    (h₂ : c₂.IsEP) :
    ∃ S : Out A, S.map.IsEP ∧ (⟨D₁, c₁⟩ : Out A) ≤ S ∧ (⟨D₂, c₂⟩ : Out A) ≤ S ∧
      ∀ R : Out A, R.map.IsEP → (⟨D₁, c₁⟩ : Out A) ≤ R → (⟨D₂, c₂⟩ : Out A) ≤ R → S ≤ R := by
  let U : Set (Out A) := {R | R.map.IsEP ∧ (⟨D₁, c₁⟩ : Out A) ≤ R ∧ (⟨D₂, c₂⟩ : Out A) ≤ R}
  obtain ⟨Q, hQ⟩ := exists_isEPTop A
  have hQU : Q ∈ U := ⟨hQ.1, hQ.2 _ h₁, hQ.2 _ h₂⟩
  obtain ⟨S, hSU, hS⟩ := (measure fun R : Out A => A.size - R.tgt.size).wf.has_min U ⟨Q, hQU⟩
  have hmax : ∀ R ∈ U, R.tgt.size ≤ S.tgt.size := fun R hR => by
    have h1 := hS R hR
    have h2 := R.map.size_le
    have h3 := S.map.size_le
    change ¬ (A.size - R.tgt.size < A.size - S.tgt.size) at h1
    omega
  refine ⟨S, hSU.1, hSU.2.1, hSU.2.2, fun R hR hR₁ hR₂ => ?_⟩
  obtain ⟨M, hM, hMS, hMR, hMu⟩ := exists_meet S.map R.map
  have hMU : M ∈ U := ⟨hM, hMu _ h₁ hSU.2.1 hR₁, hMu _ h₂ hSU.2.2 hR₂⟩
  obtain ⟨h, eh⟩ := hMS
  obtain ⟨d, hd, -⟩ := h.isIso_of_size_eq (le_antisymm h.size_le (hmax M hMU))
  refine le_trans ⟨d, Coarsening.ext fun e => ?_⟩ hMR
  have e1 := congrArg (fun m : Coarsening A S.tgt => m.toFun e) eh
  have e2 := congrArg (fun m : Coarsening M.tgt M.tgt => m.toFun (M.map.toFun e)) hd
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at e1 e2 ⊢
  rw [← e1, e2]

/-- **Pushouts of truss coarsenings** (DD Rmk. 5.71, for DD's endpoint-preserving coarsenings,
combinatorially).  Over a finite base, two endpoint-preserving labelled coarsenings
`c₁ : A → D₁` and `c₂ : A → D₂` have a pushout in the category of labelled towers and
endpoint-preserving coarsenings: a commuting square `c₁ ≫ j₁ = c₂ ≫ j₂` through which every
commuting square of endpoint-preserving coarsenings factors uniquely. -/
theorem exists_pushout [Finite B] (c₁ : Coarsening A D₁) (c₂ : Coarsening A D₂) (h₁ : c₁.IsEP)
    (h₂ : c₂.IsEP) :
    ∃ (S : LSTower B n C) (j₁ : Coarsening D₁ S) (j₂ : Coarsening D₂ S), j₁.IsEP ∧ j₂.IsEP ∧
      c₁.comp j₁ = c₂.comp j₂ ∧
      ∀ (W : LSTower B n C) (u₁ : Coarsening D₁ W) (u₂ : Coarsening D₂ W), u₁.IsEP → u₂.IsEP →
        c₁.comp u₁ = c₂.comp u₂ → ∃! m : Coarsening S W, j₁.comp m = u₁ ∧ j₂.comp m = u₂ := by
  obtain ⟨S, hS, ⟨j₁, e₁⟩, ⟨j₂, e₂⟩, hu⟩ := exists_join c₁ c₂ h₁ h₂
  have hj₁ : (c₁.comp j₁).IsEP := by rw [e₁]; exact hS
  have hj₂ : (c₂.comp j₂).IsEP := by rw [e₂]; exact hS
  refine ⟨S.tgt, j₁, j₂, h₁.of_comp hj₁, h₂.of_comp hj₂, e₁.trans e₂.symm,
    fun W u₁ u₂ hu₁ _ hc => ?_⟩
  obtain ⟨m, em⟩ := hu ⟨W, c₁.comp u₁⟩ (h₁.comp hu₁) ⟨u₁, rfl⟩ ⟨u₂, hc.symm⟩
  have em' : ∀ e, m.toFun (S.map.toFun e) = u₁.toFun (c₁.toFun e) :=
    fun e => congrArg (fun k : Coarsening A W => k.toFun e) em
  have e₁' : ∀ e, j₁.toFun (c₁.toFun e) = S.map.toFun e :=
    fun e => congrArg (fun k : Coarsening A S.tgt => k.toFun e) e₁
  have e₂' : ∀ e, j₂.toFun (c₂.toFun e) = S.map.toFun e :=
    fun e => congrArg (fun k : Coarsening A S.tgt => k.toFun e) e₂
  have hc' : ∀ e, u₁.toFun (c₁.toFun e) = u₂.toFun (c₂.toFun e) :=
    fun e => congrArg (fun k : Coarsening A W => k.toFun e) hc
  have k₁ : j₁.comp m = u₁ := c₁.cancel fun e => by
    simp only [Coarsening.comp_toFun]; rw [e₁', em']
  refine ⟨m, ⟨k₁, c₂.cancel fun e => ?_⟩, fun m' hm' => j₁.cancel fun y => ?_⟩
  · simp only [Coarsening.comp_toFun]; rw [e₂', em', hc']
  · have a1 := congrArg (fun k : Coarsening D₁ W => k.toFun y) hm'.1
    have a2 := congrArg (fun k : Coarsening D₁ W => k.toFun y) k₁
    simp only [Coarsening.comp_toFun] at a1 a2
    rw [a1, a2]

/-- **Pushouts on fibrewise-open towers**: there every coarsening is endpoint-preserving, so two
coarsenings of a fibrewise-open tower over a finite base have a pushout in the category of
labelled towers and all coarsenings. -/
theorem exists_pushout_of_isFibOpen [Finite B] (hA : A.tower.IsFibOpen) (c₁ : Coarsening A D₁)
    (c₂ : Coarsening A D₂) :
    ∃ (S : LSTower B n C) (j₁ : Coarsening D₁ S) (j₂ : Coarsening D₂ S),
      c₁.comp j₁ = c₂.comp j₂ ∧
      ∀ (W : LSTower B n C) (u₁ : Coarsening D₁ W) (u₂ : Coarsening D₂ W),
        c₁.comp u₁ = c₂.comp u₂ → ∃! m : Coarsening S W, j₁.comp m = u₁ ∧ j₂.comp m = u₂ := by
  obtain ⟨S, j₁, j₂, -, -, hc, hu⟩ :=
    exists_pushout c₁ c₂ (c₁.isEP_of_isFibOpen hA) (c₂.isEP_of_isFibOpen hA)
  exact ⟨S, j₁, j₂, hc, fun W u₁ u₂ h =>
    hu W u₁ u₂ (u₁.isEP_of_isFibOpen (c₁.isCoarsening.isFibOpen hA))
      (u₂.isEP_of_isFibOpen (c₂.isCoarsening.isFibOpen hA)) h⟩

end LSTower

/-! ### Checks -/

namespace Tests

open LSTower Coord OneTrussStr

/-- **Descent needs endpoint preservation.**  The coarsening `s → r` of the point (`sToR`) is
injective, so the identity of `s` is constant on its fibres, but the identity does not factor
through it: there is no coarsening `r → s` at all, since it would send the regular element to a
singular one.  `s → r` is not endpoint-preserving, and `STower.IsEPCoarsening.descend` needs that
hypothesis. -/
theorem not_descend (d : Coarsening t1 s0) : False := by
  obtain ⟨a, -, c, hc, hreg⟩ := d.isCoarsening
  have := (hreg PUnit.unit).1 ⟨(⟨0⟩ : Coord 1 1), rfl⟩ rfl
  have e : ∀ y : Coord 1 0, (str 1 0).dim y = 1 → False := by decide
  exact e _ this

end Tests

end FCT.Truss
