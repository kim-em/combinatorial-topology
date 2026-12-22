module

public import FCT.Truss.DenseTowerComparisonOrder

/-!
# Corresponding tower coarsenings reflect the order (B4, PR 6 of `wt/briefs/N-fct-tower.md`)

The converse of `Corr.le_of_le`: if `r ≤ r'` for tower coarsenings corresponding to outgoing
coarsenings `R`, `R'`, then `R ≤ R'`.

In cons form, `r ≤ r'` gives a factorisation `k` of the upper parts of splits `s`, `s'` of `R`,
`R'` and `retFam c' ⊆ retFam c`, hence a first-level factorisation `d` with `d ∘ c = c'`
(`Bundle.Hom.factor`).  The map `k` is a coarsening between the pullbacks of the upper towers
along `c` and `c'`; it **descends** to a coarsening `g` of the upper towers over `d`
(`STower.descend_isCoarsening`), level by level.  At a level, `g v` is read off `k` at any point
over `v`; it does not depend on the point, because the fibres of `c` are connected by comparable
pairs, and over comparable points `x ≤ x'` with `c x = c x'` the two fibre maps of `k` are
pointwise comparable coarsenings of 1-trusses, hence equal (`OneTrussStr.Hom.eq_of_forall_le`).

## Main declarations

* `OneTrussStr.Hom.eq_of_forall_le`: maps `F`, `G` with `F` surjective, `G` regular and
  `F a ≤ G a` for all `a` are equal.
* `functor_cancel`: functors out of a poset agree if they agree after an arrow-surjective map.
* `STower.pullMap_open`, `pullMap_surjective`, `pullMap_lift`: top maps of pullbacks along open
  surjections are open, surjective and lift arrows.
* `Bundle.Hom.reflTransGen_of_eq`: the fibres of a bundle map are connected by comparable pairs.
* **`STower.descend_isCoarsening`**: descent of coarsenings between pullbacks along `c` and
  `d ∘ c` to coarsenings over `d`.
* **`LSTower.Out.Split.le_of_up_le`**: the converse of `Out.Split.le_of_le`.
* **`Corr.le_of_le'`**, **`Corr.le_iff`**: correspondence reflects, and so preserves and
  reflects, the order at every height.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

universe u u₁ v₁

namespace OneTrussStr.Hom

variable {T S : Type u} [PartialOrder T] [PartialOrder S] {X : OneTrussStr T} {Y : OneTrussStr S}

/-- **Pointwise comparable maps are equal**: if `F a ≤ G a` for all `a`, with `F` surjective and
`G` regular, then `F = G`. -/
theorem eq_of_forall_le {F G : Hom X Y} (hF : Function.Surjective F.toFun) (hG : G.IsRegular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) (a : T) : F.toFun a = G.toFun a := by
  by_contra hne
  have hlt := lt_of_le_of_ne (h a) hne
  have hGa : a ∈ G.ret := (dim_map_eq_zero_iff hG).1 (Y.dim_of_lt hlt).2
  obtain ⟨t, ht⟩ := hF (G.toFun a)
  have e : F.toFun t = G.toFun t :=
    Y.eq_of_le_of_dim_eq_zero (h t) (by rw [ht]; exact (Y.dim_of_lt hlt).2)
  obtain rfl : a = t := eq_of_mem_ret_of_map_eq hG hGa (ht.symm.trans e)
  exact hne ht

end OneTrussStr.Hom

/-- Functors out of a poset are determined by their composites with a map that lifts arrows. -/
theorem functor_cancel {X Y : Type u} [PartialOrder X] [PartialOrder Y] {D : Type u₁}
    [Category.{v₁} D] (f : X →o Y) (hl : ∀ y y', y ≤ y' → ∃ x x', x ≤ x' ∧ f x = y ∧ f x' = y')
    {G H : Y ⥤ D} (h : f.monotone.functor ⋙ G = f.monotone.functor ⋙ H) : G = H := by
  refine CategoryTheory.Functor.ext (fun y => ?_) (fun y y' u => ?_)
  · obtain ⟨x, -, -, rfl, -⟩ := hl y y le_rfl
    exact Functor.congr_obj h x
  · obtain ⟨x, x', hxx, rfl, rfl⟩ := hl y y' u.le
    rw [show u = f.monotone.functor.map (homOfLE hxx) from Subsingleton.elim _ _]
    exact Functor.congr_hom h (homOfLE hxx)

namespace STower

/-- **Pullbacks along open maps have open top maps.** -/
theorem pullMap_open : ∀ {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E),
    (∀ x' w, w ≤ G x' → ∃ x, x ≤ x' ∧ G x = w) →
    ∀ (z' : pullTop U G) (v : F), v ≤ pullMap U G z' → ∃ z, z ≤ z' ∧ pullMap U G z = v
  | 0, _, _, _, base, _, hG, z', v, h => hG z' v h
  | _ + 1, _, _, _, snoc U q, G, hG, z', v, h => by
    obtain ⟨y, hy, hyv⟩ := pullMap_open U G hG z'.1.1 (q.proj v)
      (le_of_le_of_eq (q.proj.monotone h) z'.2.symm)
    exact ⟨⟨(y, v), hyv⟩, ⟨hy, h⟩, rfl⟩

/-- Pullbacks along surjections have surjective top maps. -/
theorem pullMap_surjective {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E)
    (hG : Function.Surjective G) : Function.Surjective (pullMap U G) := fun u => by
  obtain ⟨y, hy⟩ := hG (U.proj u)
  obtain ⟨z, -, hz⟩ := exists_pull U G y u hy
  exact ⟨z, hz⟩

/-- Pullbacks along open surjections have top maps lifting arrows. -/
theorem pullMap_lift {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E)
    (hs : Function.Surjective G) (ho : ∀ x' w, w ≤ G x' → ∃ x, x ≤ x' ∧ G x = w)
    (v v' : F) (h : v ≤ v') : ∃ z z', z ≤ z' ∧ pullMap U G z = v ∧ pullMap U G z' = v' := by
  obtain ⟨z', rfl⟩ := pullMap_surjective U G hs v'
  obtain ⟨z, hz, rfl⟩ := pullMap_open U G ho z' v h
  exact ⟨z, z', hz, rfl, rfl⟩

end STower

/-- **The fibres of a bundle map are connected** by comparable pairs with the same image. -/
theorem Bundle.Hom.reflTransGen_of_eq {B E E' : Type u} [PartialOrder B] [PartialOrder E]
    [PartialOrder E'] {p : Bundle B E} {p' : Bundle B E'} (c : Bundle.Hom p p') {x₁ x₂ : E}
    (h : c.toFun x₁ = c.toFun x₂) :
    Relation.ReflTransGen (fun x y => c.toFun x = c.toFun y ∧ (x ≤ y ∨ y ≤ x)) x₁ x₂ := by
  have hb : p.proj x₂ = p.proj x₁ :=
    (c.proj_toFun x₂).symm.trans ((congrArg p'.proj h).symm.trans (c.proj_toFun x₁))
  have hsymm : ∀ x y : E, c.toFun x = c.toFun y ∧ (x ≤ y ∨ y ≤ x) →
      c.toFun y = c.toFun x ∧ (y ≤ x ∨ x ≤ y) :=
    fun _ _ r => ⟨r.1.symm, r.2.symm⟩
  -- frame-ordered pairs in a fibre
  have key : ∀ s₁ s₂ : {e : E // p.proj e = p.proj x₁}, c.toFun s₁.1 = c.toFun s₂.1 →
      (p.fibre (p.proj x₁)).FLE s₁ s₂ →
      Relation.ReflTransGen (fun x y => c.toFun x = c.toFun y ∧ (x ≤ y ∨ y ≤ x)) s₁.1 s₂.1 := by
    intro s₁ s₂ e hs
    have e' : (c.fib _).toFun s₁ = (c.fib _).toFun s₂ := Subtype.ext e
    refine OneTrussStr.fLE_induction (p.fibre (p.proj x₁)) (b := s₂)
      (P := fun a => (p.fibre (p.proj x₁)).FLE s₁ a →
        Relation.ReflTransGen (fun x y => c.toFun x = c.toFun y ∧ (x ≤ y ∨ y ≤ x)) a.1 s₂.1)
      (fun _ => Relation.ReflTransGen.refl) ?_ s₁ hs (OneTrussStr.fLE_refl _ s₁)
    intro a a' haa hab ih hsa
    have hac : (p.fibre (p.proj x₁)).FLE a a' :=
      OneTrussStr.fLE_of_fLT _ ((p.fibre (p.proj x₁)).fLT_of_fCov haa)
    have hsa' := OneTrussStr.fLE_trans _ hsa hac
    have m₁ := OneTrussStr.Hom.map_eq_of_fLE_of_fLE e' hsa (OneTrussStr.fLE_trans _ hac hab)
    have m₂ := OneTrussStr.Hom.map_eq_of_fLE_of_fLE e' hsa' hab
    have hcmp : a.1 ≤ a'.1 ∨ a'.1 ≤ a.1 :=
      ((p.fibre (p.proj x₁)).lt_or_gt_iff_fAdj a a').2 (Or.inl haa) |>.imp
        (fun h => le_of_lt h) (fun h => le_of_lt h)
    exact Relation.ReflTransGen.head
      ⟨congrArg Subtype.val (m₁.trans m₂.symm), hcmp⟩ (ih hsa')
  rcases le_total (α := (p.fibre (p.proj x₁)).Fr) ⟨x₁, rfl⟩ ⟨x₂, hb⟩ with hle | hle
  · exact key ⟨x₁, rfl⟩ ⟨x₂, hb⟩ h hle
  · have rev : ∀ {y y' : E},
        Relation.ReflTransGen (fun x y => c.toFun x = c.toFun y ∧ (x ≤ y ∨ y ≤ x)) y y' →
        Relation.ReflTransGen (fun x y => c.toFun x = c.toFun y ∧ (x ≤ y ∨ y ≤ x)) y' y := by
      intro y y' r
      induction r with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
    exact rev (key ⟨x₂, hb⟩ ⟨x₁, rfl⟩ h.symm hle)

namespace STower

section Descend

variable {E E' E'' : PartOrd.{u}} (c : E →o E') (d : E' →o E'') (c'' : E →o E'')

/-- **Descent of coarsenings along a quotient map.**  Let `c` be an open surjection whose fibres
are connected by comparable pairs.  A coarsening `k` from the pullback of `V'` along `c` to the
pullback of `V''` along `c'' = d ∘ c` descends to a coarsening `g : V' → V''` over `d`, with
`pullMap ∘ k = g ∘ pullMap`. -/
theorem descend_isCoarsening (hcd : ∀ x, d (c x) = c'' x) (hs : Function.Surjective c)
    (ho : ∀ x' w, w ≤ c x' → ∃ x, x ≤ x' ∧ c x = w)
    (hconn : ∀ x₁ x₂, c x₁ = c x₂ →
      Relation.ReflTransGen (fun x y => c x = c y ∧ (x ≤ y ∨ y ≤ x)) x₁ x₂) :
    ∀ {m : ℕ} {F' F'' : PartOrd.{u}} (V' : STower E' m F') (V'' : STower E'' m F'')
      (k : pullTop V' c →o pullTop V'' c''), (V'.pull c).IsCoarsening (V''.pull c'') k →
      ∃ g : F' →o F'', V'.IsCoarseningOver V'' d g ∧
        ∀ z, pullMap V'' c'' (k z) = g (pullMap V' c z)
  | 0, _, _, base, base, k, hk => by
    obtain rfl : k = OrderHom.id := hk
    exact ⟨d, rfl, fun z => (hcd z).symm⟩
  | m + 1, F', F'', snoc W' q', snoc W'' q'', k, hk => by
    obtain ⟨a, ha, K, rfl, hK⟩ := hk
    obtain ⟨g₀, hg₀, hag⟩ := descend_isCoarsening hcd hs ho hconn W' W'' a ha
    -- the fibre maps of `K`, as maps of fibres of `q'` and `q''`
    have key : ∀ (y : pullTop W' c) (u) (hu : pullMap W' c y = u),
        ∃ Φ : OneTrussStr.Hom (q'.fibre u) (q''.fibre (g₀ u)), Φ.IsCoarsening ∧
          ∀ v (hv : q'.proj v = u),
            (Φ.toFun ⟨v, hv⟩).1 = (K.toFun ⟨(y, v), hu.trans hv.symm⟩).1.2 := by
      intro y u hu
      subst hu
      refine ⟨(q'.pullFibreTrussIso (pullMap W' c) y).symm.toHom.comp ((K.fib y).comp
        ((q''.pullFibreTrussIso (pullMap W'' c'') (a y)).trans
          (q''.fibreTrussIsoOfEq (hag y))).toHom), ?_, fun v hv => ?_⟩
      · exact (OneTrussStr.Hom.IsCoarsening.comp
          ⟨OneTrussStr.Iso.toHom_isRegular _, OrderIso.surjective _⟩ (hK y)).comp
          ⟨OneTrussStr.Iso.toHom_isRegular _, OrderIso.surjective _⟩
      · exact Bundle.fibreTrussIsoOfEq_apply _ _ _
    -- over comparable points with the same image, the fibre maps agree
    have adj : ∀ (y y' : pullTop W' c), y ≤ y' → ∀ (v : F') (h : pullMap W' c y = q'.proj v)
        (h' : pullMap W' c y' = q'.proj v),
        (K.toFun ⟨(y, v), h⟩).1.2 = (K.toFun ⟨(y', v), h'⟩).1.2 := by
      intro y y' hyy v h h'
      obtain ⟨Φ, hΦ, hΦv⟩ := key y _ h
      obtain ⟨Ψ, hΨ, hΨv⟩ := key y' _ h'
      have := OneTrussStr.Hom.eq_of_forall_le hΦ.2 hΨ.1 (fun w => by
        obtain ⟨w, hw⟩ := w
        change (Φ.toFun ⟨w, hw⟩).1 ≤ (Ψ.toFun ⟨w, hw⟩).1
        rw [hΦv w hw, hΨv w hw]
        exact (K.toFun.monotone (show (⟨(y, w), _⟩ : Bundle.PullTotal q' (pullMap W' c)) ≤
          ⟨(y', w), _⟩ from ⟨hyy, le_rfl⟩)).2) ⟨v, rfl⟩
      exact (hΦv v rfl).symm.trans ((congrArg Subtype.val this).trans (hΨv v rfl))
    -- well-definedness: the value does not depend on the point over `v`
    have wd : ∀ z₁ z₂ : Bundle.PullTotal q' (pullMap W' c), z₁.1.2 = z₂.1.2 →
        (K.toFun z₁).1.2 = (K.toFun z₂).1.2 := by
      rintro ⟨⟨y₁, v⟩, h₁⟩ ⟨⟨y₂, v₂⟩, h₂⟩ (rfl : v = v₂)
      have main : ∀ x, Relation.ReflTransGen (fun x y => c x = c y ∧ (x ≤ y ∨ y ≤ x))
          ((W'.pull c).proj y₁) x → ∀ (y : pullTop W' c) (hy : (W'.pull c).proj y = x)
          (h : pullMap W' c y = q'.proj v),
          (K.toFun ⟨(y, v), h⟩).1.2 = (K.toFun ⟨(y₁, v), h₁⟩).1.2 := by
        intro x hrel
        induction hrel with
        | refl =>
          intro y hy h
          obtain rfl : y = y₁ := pull_ext W' c y y₁ hy (h.trans h₁.symm)
          rfl
        | @tail w x _ hst ih =>
          intro y hy h
          obtain ⟨hcw, hcmp⟩ := hst
          obtain ⟨yw, hyw, hyw'⟩ := exists_pull W' c w (q'.proj v)
            (hcw.trans ((congrArg c hy.symm).trans
              ((proj_pullMap W' c y).symm.trans (congrArg W'.proj h))))
          refine Eq.trans ?_ (ih yw hyw hyw')
          rcases hcmp with hle | hle
          · exact (adj yw y ((pull_le_iff W' c yw y).2
              ⟨le_of_eq_of_le hyw (le_of_le_of_eq hle hy.symm), (hyw'.trans h.symm).le⟩)
              v hyw' h).symm
          · exact adj y yw ((pull_le_iff W' c y yw).2
              ⟨le_of_eq_of_le hy (le_of_le_of_eq hle hyw.symm), (h.trans hyw'.symm).le⟩)
              v h hyw'
      have hx : c ((W'.pull c).proj y₁) = c ((W'.pull c).proj y₂) :=
        (proj_pullMap W' c y₁).symm.trans ((congrArg W'.proj (h₁.trans h₂.symm)).trans
          (proj_pullMap W' c y₂))
      exact (main _ (hconn _ _ hx) y₂ rfl h₂).symm
    -- the descended map
    have lift : ∀ v : F', ∃ z : Bundle.PullTotal q' (pullMap W' c), z.1.2 = v := fun v => by
      obtain ⟨y, hy⟩ := pullMap_surjective W' c hs (q'.proj v)
      exact ⟨⟨(y, v), hy⟩, rfl⟩
    choose lf hlf using lift
    have projg : ∀ z : Bundle.PullTotal q' (pullMap W' c),
        q''.proj (K.toFun z).1.2 = g₀ (q'.proj z.1.2) := fun z =>
      (K.toFun z).2.symm.trans ((congrArg (pullMap W'' c'') (K.proj_toFun z)).trans
        ((hag _).trans (congrArg g₀ z.2)))
    have fibΦ : ∀ u, ∃ Φ : OneTrussStr.Hom (q'.fibre u) (q''.fibre (g₀ u)), Φ.IsCoarsening ∧
        ∀ w : {v // q'.proj v = u}, (K.toFun (lf w.1)).1.2 = (Φ.toFun w).1 := by
      intro u
      obtain ⟨y, hy⟩ := pullMap_surjective W' c hs u
      obtain ⟨Φ, hΦ, hΦv⟩ := key y u hy
      exact ⟨Φ, hΦ, fun w => (wd _ _ (hlf w.1)).trans (hΦv w.1 w.2).symm⟩
    let g : F' →o F'' := ⟨fun v => (K.toFun (lf v)).1.2, by
      intro v v' hvv
      obtain ⟨y, hy, hyv⟩ := pullMap_open W' c ho (lf v').1.1 (q'.proj v)
        (le_of_le_of_eq (q'.proj.monotone hvv)
          ((congrArg q'.proj (hlf v')).symm.trans (lf v').2.symm))
      have hz : (⟨(y, v), hyv⟩ : Bundle.PullTotal q' (pullMap W' c)) ≤ lf v' :=
        ⟨hy, le_of_le_of_eq hvv (hlf v').symm⟩
      exact le_of_eq_of_le (wd _ _ (hlf v)) (K.toFun.monotone hz).2⟩
    let Gh : Bundle.HomOver q' q'' g₀ :=
      { toFun := g
        proj_toFun := fun v => (projg (lf v)).trans (congrArg (fun v => g₀ (q'.proj v)) (hlf v))
        frame_mono := fun u s t hst => by
          obtain ⟨Φ, -, hΦ⟩ := fibΦ u
          rw [show (⟨g s.1, _⟩ : {e // q''.proj e = g₀ u}) = Φ.toFun s from Subtype.ext (hΦ s),
            show (⟨g t.1, _⟩ : {e // q''.proj e = g₀ u}) = Φ.toFun t from Subtype.ext (hΦ t)]
          exact Φ.frame_mono hst }
    refine ⟨g, ⟨g₀, hg₀, Gh, rfl, fun u => ?_⟩, fun z => wd _ _ (hlf _).symm⟩
    obtain ⟨Φ, hΦc, hΦ⟩ := fibΦ u
    rw [show Gh.fib u = Φ from OneTrussStr.Hom.ext fun w => Subtype.ext (hΦ w)]
    exact hΦc

end Descend

end STower

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ} {A : LSTower B (n + 2) C}

/-- **Factorisations from cons form**: a factorisation of the upper parts of splits and the
inclusion of the first-level retained families give a factorisation. -/
theorem Out.Split.le_of_up_le {R R' : Out A} (s : Out.Split R) (s' : Out.Split R')
    (hup : s.up ≤ s'.up) (hsub : ∀ x, s'.c.retFam x ⊆ s.c.retFam x) : R ≤ R' := by
  obtain ⟨k, hk⟩ := hup
  have ho : ∀ x' w, w ≤ s.c.toFun x' → ∃ x, x ≤ x' ∧ s.c.toFun x = w :=
    fun _ _ h => Bundle.Hom.exists_le_of_le_map s.hc h
  obtain ⟨g, hg, hgk⟩ := STower.descend_isCoarsening s.c.toFun
    (Bundle.Hom.factor s.hc s'.hc hsub).toFun s'.c.toFun (Bundle.Hom.factor_apply s.hc s'.hc hsub)
    s.hc.surjective ho (fun _ _ h => s.c.reflTransGen_of_eq h)
    R.tgt.tower.uncons.2.2 R'.tgt.tower.uncons.2.2 k.toFun k.isCoarsening
  refine ⟨⟨g, isCoarsening_iff_cons.2 (STower.isCoarsening_cons_iff.2
    ⟨_, Bundle.Hom.isCoarsening_factor s.hc s'.hc hsub, hg⟩), ?_⟩, Coarsening.ext fun e => ?_⟩
  · refine functor_cancel (STower.pullMap R.tgt.tower.uncons.2.2 s.c.toFun)
      (STower.pullMap_lift _ _ s.hc.surjective ho) ?_
    rw [← Functor.assoc, ← functor_comp',
      show g.comp (STower.pullMap R.tgt.tower.uncons.2.2 s.c.toFun) =
        (STower.pullMap R'.tgt.tower.uncons.2.2 s'.c.toFun).comp
          (k.toFun : STower.pullTop R.tgt.tower.uncons.2.2 s.c.toFun →o
            STower.pullTop R'.tgt.tower.uncons.2.2 s'.c.toFun) from
        OrderHom.ext _ _ (funext fun z => (hgk z).symm)]
    exact (congrArg (· ⋙ R'.tgt.label) (functor_comp' _ _)).trans k.label
  · change g (R.map.toFun e) = R'.map.toFun e
    rw [← s.comp, ← s'.comp]
    exact (hgk (s.f₁ e)).symm.trans
      (congrArg _ (congrArg (fun h : Coarsening A.upper s'.up.tgt => h.toFun e) hk))

end LSTower

/-! ### Correspondence reflects the order -/

open scoped IterDec

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]

/-- **Correspondence reflects the order** at every height. -/
theorem Corr.le_of_le' : ∀ (n : ℕ) {B : PartOrd.{u}} (A : LSTower B (n + 1) C) {G : Graph}
    (pt : Fin G.n ≃ B) (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK)
    (P : TPres n A.tower A.label pt Z hZ) {R R' : LSTower.Out A} {r r' : TC n Z hZ},
    Corr n A pt Z hZ P R r → Corr n A pt Z hZ P R' r' → r ≤ r' → R ≤ R'
  | 0, _, ⟨_, .snoc .base _, _⟩, _, _, _, _, _, _, _, _, _, h, h', hle =>
    (Corr.le_iff_zero h h').2 hle
  | n + 1, _, A, _, pt, Z, hZ, P, R, R', r, r', ⟨s, h₁, h₂⟩, ⟨s', h₁', h₂'⟩, hle => by
    obtain ⟨hle₁, hle₂⟩ := (TC.le_succ_iff _ _).1 hle
    refine s.le_of_up_le s' (Corr.le_of_le' n A.upper _ _ _ P.upper h₁ h₁' hle₁)
      fun x a ha => ?_
    obtain ⟨b, rfl⟩ := pt.surjective x
    obtain ⟨j, hj⟩ := (P.shape.sg b).surjective ⟨a, Bundle.Hom.dim_eq_zero_of_mem_retFam ha⟩
    have hj' : (P.shape.sg b j).1 = a := congrArg Subtype.val hj
    rw [← hj'] at ha ⊢
    exact (h₂ b j).1 (hle₂ b j ((h₂' b j).2 ha))

/-- **Correspondence preserves and reflects the order** at every height. -/
theorem Corr.le_iff {n : ℕ} {B : PartOrd.{u}} {A : LSTower B (n + 1) C} {G : Graph}
    {pt : Fin G.n ≃ B} {Z : ZBundle G ((catLevel C).iter n)} {hZ : Z.OK}
    {P : TPres n A.tower A.label pt Z hZ} {R R' : LSTower.Out A} {r r' : TC n Z hZ}
    (h : Corr n A pt Z hZ P R r) (h' : Corr n A pt Z hZ P R' r') : R ≤ R' ↔ r ≤ r' :=
  ⟨Corr.le_of_le n A pt Z hZ P h h', Corr.le_of_le' n A pt Z hZ P h h'⟩

end FCT.Truss
