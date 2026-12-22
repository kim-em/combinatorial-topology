module

public import FCT.Tangle.Automatic
public import FCT.Truss.IsoBordism
public import FCT.Truss.SingMap
public import FCT.Geometry.ReducedCMD

/-!
# Globularity at the penultimate level (Wei Thm 4.17, last clause; Cor 4.18)

A fibrewise open `(n + 1, n + 2)`-CMD over a point is globular at level `n + 1` (Wei's thesis
Thm 4.17; TT `PenultimateGlobularity.lean` `globularAt_penultimate`, `GlobularityRange.lean`
`globular_iff_range`, `globular_of_height_le_three`; statements only).  Together with the first
and above-dimension clauses (`FCT.Tangle.Automatic`) this gives Cor 4.18: a CMD of height at most
three is globular.

Let `x ≤ y` be fibre-regular cells of level `n + 1`, and `X`, `Y` the top fibres over them.

* **Marked cells are singular** in their top fibre: the last entry of their signature vanishes
  (`IsCMDmn.dimSig_eq_zero`).
* **Every marked cell `w` of `Y` has exactly one marked cell of `X` below it**
  (`IsCMDmn.existsUnique_marked_below`).  The transverse signature of `w` is `(1, …, 1, 0)`, so in
  the normal form of its local brace the apex lies over a cell of level `n + 1` that is regular at
  every level, and nothing lies strictly below such a cell (`STower.eq_of_le_of_dimSig`).  So the
  normal form maps the cells of `X` below `w` onto the cells over the apex's base below the apex;
  some marked cell goes to the apex, and a second one would go to a marked regular cell, which a
  CMD does not have.
* Retaining the marked cells (`Bundle.exists_retFam_eq`) coarsens the family over the arrow to one
  whose singular cells are exactly its marked cells and whose singular map is a bijection
  (`exists_coarsening_isConst_of_marked`).  A bordism of open 1-trusses with bijective singular map
  is the bordism of an isomorphism (`Bordism.exists_eq_ofIso`, from DD Obs 2.1.63), and a family
  over the arrow whose bordism is an isomorphism preserving labels is constant
  (`exists_coarsening_isConst_of_iso`).
* A coarsening of the family over the arrow onto a constant family makes it locally trivial
  (`locallyTrivial_of_coarsening`): the normal form of a constant family is constant.

## Main declarations

* `Bordism.exists_eq_ofIso`, `LSTower.exists_coarsening_isConst_of_iso`,
  `LSTower.exists_coarsening_isConst_of_marked`, `LSTower.locallyTrivial_of_coarsening`.
* `STower.eq_of_le_of_dimSig`, `LSTower.IsCMDmn.existsUnique_marked_below`.
* **`LSTower.globularAt_penultimate`**, **`LSTower.globular_iff_range`**,
  **`LSTower.globular_of_height_le_three`**.

Wei's towers are fibrewise open by construction; here openness is a hypothesis.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OneTrussStr

universe u v u₁ v₁

/-! ### Below a regular cell -/

namespace STower

/-- **Over a point, nothing lies strictly below a cell that is regular at every level**: by
induction, its projection has nothing strictly below it, and within a fibre only singular cells
have cells strictly below them. -/
theorem eq_of_le_of_dimSig {B : PartOrd.{u}} [Subsingleton B] :
    ∀ {k : ℕ} {E : PartOrd.{u}} (T : STower B k E) {z w : E}, z ≤ w → (∀ i, T.dimSig w i = 1) →
      z = w
  | 0, _, .base, z, w, _, _ => Subsingleton.elim z w
  | k + 1, _, .snoc T p, z, w, hzw, hw => by
    have h1 : p.proj z = p.proj w := eq_of_le_of_dimSig T (p.proj.monotone hzw) fun i => by
      have := hw i.castSucc
      rwa [dimSig_snoc, Fin.snoc_castSucc] at this
    by_contra hne
    have hlt : (⟨z, h1⟩ : {e // p.proj e = p.proj w}) < ⟨w, rfl⟩ :=
      lt_of_le_of_ne hzw fun e => hne (congrArg Subtype.val e)
    have h0 := ((p.fibre (p.proj w)).dim_of_lt hlt).2
    have h1' := hw (Fin.last k)
    rw [dimSig_snoc, Fin.snoc_last] at h1'
    change (p.fibre (p.proj w)).dim ⟨w, rfl⟩ = 1 at h1'
    rw [h0] at h1'
    exact absurd h1' (by decide)

end STower

/-! ### Marked cells below a marked cell -/

namespace LSTower

/-- The transverse signature of a marked cell of an `(n + 1, n + 2)`-CMD that is regular at
level `n + 1` is `(1, …, 1, 0)`. -/
theorem IsCMDmn.tdimSig_of_marked {n : ℕ} {A : LSTower pointPoset.{u} (n + 1 + 1) Bool}
    (hA : A.IsCMDmn (n + 1)) {w : A.top} (hwm : A.label.obj w = true)
    (hw : A.tower.dimSig w ⟨n, by omega⟩ = 1) :
    (∀ i : Fin (n + 1), A.tdimSig w i.castSucc = 1) ∧ A.tdimSig w (Fin.last _) = 0 := by
  have ht := hA.2.1 w
  have hb := hA.2.2 w hwm
  have hn : A.tdimSig w ⟨n, by omega⟩ = 1 :=
    le_antisymm (Fin.le_last _) (hw ▸ A.dimSig_le_tdimSig w _)
  have hn' := ht ⟨n, by omega⟩
  rw [hn] at hn'
  have htot : totalDim (A.tdimSig w) = n + 1 := by
    split_ifs at hn' with h
    · change n < _ at h; omega
    · exact absurd hn' (by decide)
  refine ⟨fun i => Fin.ext ?_, Fin.ext ?_⟩
  · rw [ht, htot]; simp; omega
  · rw [ht, htot]; simp

/-- **Every marked cell of `Y` has exactly one marked cell of `X` below it**, for fibre-regular
cells `x ≤ y` of level `n + 1` of an `(n + 1, n + 2)`-CMD over a point, with top fibres `X` and
`Y` (Wei `marked_transport_unique`).  In the normal form of the local brace of the marked cell
`w`, the image `ĉ` of `w` has signature `(1, …, 1, 0)`, so it lies over a cell of level `n + 1`
with nothing strictly below it; the cells of `X` below `w` therefore map into the cells over that
cell below `ĉ`.  Some of them maps to `ĉ` (coarsenings are open), and every marked one does,
since a marked regular cell of a CMD would have total transverse dimension `n + 2`.  Retained
cells are alone in their fibres. -/
theorem IsCMDmn.existsUnique_marked_below {n : ℕ} {F M : PartOrd.{u}}
    {T : STower pointPoset.{u} (n + 1) M} {q : Bundle M F} {L : F ⥤ Bool}
    (hA : (⟨F, .snoc T q, L⟩ : LSTower pointPoset.{u} (n + 1 + 1) Bool).IsCMDmn (n + 1))
    {x y : M} (hxy : x ≤ y) (hy : T.topBundle.dim y = 1) {w : F} (hw : q.proj w = y)
    (hwm : L.obj w = true) : ∃! v : F, q.proj v = x ∧ L.obj v = true ∧ v ≤ w := by
  set A : LSTower pointPoset.{u} (n + 1 + 1) Bool := ⟨F, .snoc T q, L⟩
  have hsig := hA.tdimSig_of_marked hwm (by
    rw [STower.dimSig_mid 1 A.tower w]
    change T.topBundle.dim (q.proj w) = 1
    rw [hw]; exact hy)
  have hcmd := hA.localBraceOver w
  obtain ⟨⟨⟨F', T', L'⟩, ⟨f, hf, hfl⟩⟩, hR⟩ := exists_isTop' (A.localBraceOver w _ rfl)
  rcases T' with _ | ⟨T'', q'⟩
  have key := A.tdimSig_eq_of_isTop w rfl hR
  have hcmdR := (Coarsening.isCMDmn_iff ⟨f, hf, hfl⟩).1 hcmd
  replace key : A.tdimSig w = (STower.snoc T'' q').dimSig (f (A.apex w)) := key
  clear hR
  obtain ⟨a, -, c, rfl, hc⟩ := hf
  have : Subsingleton (PartOrd.of (Set.Iic (A.tower.proj w))) :=
    ⟨fun b b' => Subtype.ext (Subsingleton.elim _ _)⟩
  set ch := c.toFun (A.apex w)
  change A.tdimSig w = Fin.snoc (α := fun _ => Fin 2) (T''.dimSig (q'.proj ch)) (q'.dim ch) at key
  have hyh : ∀ i, T''.dimSig (q'.proj ch) i = 1 := fun i => by
    have := hsig.1 i
    rwa [key, Fin.snoc_castSucc] at this
  have hch : q'.dim ch = 0 := by
    have := hsig.2
    rwa [key, Fin.snoc_last] at this
  -- The base cell `x`, in the local brace.
  set xt : Set.Iic (q.proj w) := ⟨x, hw ▸ hxy⟩
  have hchp : q'.proj ch = a ((q.restrict w).proj (A.apex w)) := c.proj_toFun _
  have hax : a xt = q'.proj ch :=
    (STower.eq_of_le_of_dimSig T'' (a.monotone (show x ≤ q.proj w from hw ▸ hxy))
      (hchp ▸ hyh)).trans hchp.symm
  -- Labels in the normal form.
  have hlab : ∀ e : Set.Iic w, L'.obj (c.toFun e) = L.obj e.1 := fun e =>
    Functor.congr_obj hfl e
  -- Every marked cell of `X` below `w` maps to `ch`.
  have hmap : ∀ v (h1 : q.proj v = x) (h2 : L.obj v = true) (h3 : v ≤ w),
      c.toFun ⟨v, h3⟩ = ch := by
    intro v h1 h2 h3
    have hp : q'.proj (c.toFun ⟨v, h3⟩) = q'.proj ch :=
      (c.proj_toFun _).trans ((congrArg a (Subtype.ext h1)).trans hax)
    by_contra hne
    have hlt : (⟨c.toFun ⟨v, h3⟩, hp⟩ : {e // q'.proj e = q'.proj ch}) < ⟨ch, rfl⟩ :=
      lt_of_le_of_ne (c.toFun.monotone (show v ≤ w from h3)) fun e => hne (congrArg Subtype.val e)
    have h1' := ((q'.fibre (q'.proj ch)).dim_of_lt hlt).1
    have hall : ∀ i, (STower.snoc T'' q').dimSig (c.toFun ⟨v, h3⟩) i = 1 := by
      intro i
      rw [STower.dimSig_snoc]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Bundle.dim_val q' ⟨_, hp⟩]; exact h1'
      · rw [Fin.snoc_castSucc, hp]; exact hyh j
    have htd := tdimSig_eq_of_dimSig ⟨F', .snoc T'' q', L'⟩ _ hall
    have hb := hcmdR.2.2 (c.toFun ⟨v, h3⟩) ((hlab _).trans h2)
    rw [htd, show (STower.snoc T'' q').dimSig (c.toFun ⟨v, h3⟩) = fun _ => 1 from funext hall,
      totalDim_one] at hb
    omega
  -- Some cell of `X` below `w` maps to `ch`.
  obtain ⟨s, hs, hsx, hsc⟩ := Bundle.HomOver.exists_le_of_le_map hc
    (b := A.apex w) (e := xt) (show x ≤ q.proj w from hw ▸ hxy) hax.symm le_rfl
  have hsm : L.obj s.1 = true :=
    (hlab s).symm.trans ((congrArg L'.obj hsc).trans ((hlab (A.apex w)).trans hwm))
  have hsing : ∀ v, L.obj v = true → q.dim v = 0 := fun v hv => by
    have := hA.dimSig_eq_zero hv (Fin.last _) le_rfl
    rwa [STower.dimSig_snoc, Fin.snoc_last] at this
  refine ⟨s.1, ⟨congrArg Subtype.val hsx, hsm, s.2⟩, fun v ⟨h1, h2, h3⟩ => ?_⟩
  -- Retained cells are alone in their fibres.
  have hv := hmap v h1 h2 h3
  let pv : {e : Set.Iic w // (q.restrict w).proj e = xt} := ⟨⟨v, h3⟩, Subtype.ext h1⟩
  let ps : {e : Set.Iic w // (q.restrict w).proj e = xt} := ⟨s, hsx⟩
  have hret : pv ∈ (c.fib xt).ret := by
    refine ⟨?_, ?_⟩
    · rw [← Bundle.dim_val]; exact hsing v h2
    · rw [← Bundle.dim_val]; change q'.dim (c.toFun ⟨v, h3⟩) = 0; rw [hv]; exact hch
  have := OneTrussStr.Hom.eq_of_mem_ret_of_map_eq (hc xt).1 hret
    (Subtype.ext ((hv.trans hsc.symm) : c.toFun pv.1 = c.toFun ps.1))
  exact congrArg (fun e => e.1.1) this

end LSTower

/-! ### Bordisms with bijective singular maps -/

namespace Bordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

/-- **A bordism of open 1-trusses whose singular map is bijective is the bordism of an
isomorphism.**  The inverse of the singular map is a singular map, hence the singular map of a
bordism `C`, and `B`, `C` are mutually inverse by singular determination (DD Obs 2.1.63). -/
theorem exists_eq_ofIso (B : Bordism X Y) (hY : Y.IsOpen)
    (hB : Function.Bijective B.sing) : ∃ e : X.Iso Y, B = ofIso e := by
  let σ := Equiv.ofBijective _ hB
  let f : SingMap Y X :=
    { toFun := σ.symm
      mono := fun s t h => by
        rcases X.fLT_or_fLE (σ.symm t).1 (σ.symm s).1 with hlt | hle
        · have h' := B.sing_mono _ _ (X.fLE_of_fLT hlt)
          change Y.FLE (σ (σ.symm t)).1 (σ (σ.symm s)).1 at h'
          rw [σ.apply_symm_apply, σ.apply_symm_apply] at h'
          obtain rfl : s = t := Subtype.ext (Y.fLE_antisymm' h h')
          exact X.fLE_of_fLT hlt
        · exact hle
      lower := fun s hs => by
        obtain ⟨⟨b, hb⟩, -⟩ := hY s.1 s.2
        exact absurd hb (Y.not_fLT_of_fLE (hs b))
      upper := fun s hs => by
        obtain ⟨-, ⟨b, hb⟩⟩ := hY s.1 s.2
        exact absurd hb (Y.not_fLT_of_fLE (hs b)) }
  have hBC : B.comp f.toBordism = Bordism.id X :=
    ext_sing (funext fun a => σ.symm_apply_apply a)
  have hCB : f.toBordism.comp B = Bordism.id Y :=
    ext_sing (funext fun b => σ.apply_symm_apply b)
  exact ⟨isoOfComp hBC hCB, eq_ofIso_isoOfComp hBC hCB⟩

end Bordism

/-! ### Families over the arrow whose bordism is an isomorphism -/

/-- Every point of the walking arrow is one of its two ends. -/
lemma arrowPoset_cases (i : arrowPoset.{u}) : i = ⟨0⟩ ∨ i = ⟨1⟩ := by
  obtain ⟨⟨_ | _ | k, hk⟩⟩ := i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

lemma arrowPoset_one_ne_zero : (⟨1⟩ : arrowPoset.{u}) ≠ ⟨0⟩ :=
  fun h => absurd (congrArg ULift.down h) (by decide)

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C]

/-- **A family over the arrow whose bordism is a label-preserving isomorphism coarsens onto a
constant family.**  The coarsening is the identity over the target end and the isomorphism over
the source end, onto the pullback along the constant map at the target end. -/
theorem exists_coarsening_isConst_of_iso [Quiver.IsThin C] {F : PartOrd.{u}}
    (p : Bundle arrowPoset.{u} F) (L : F ⥤ C) (e : (p.fibre ⟨0⟩).Iso (p.fibre ⟨1⟩))
    (he : ∀ a b, a.1 ≤ b.1 ↔ e.toOrderIso a ≤ b)
    (hL : ∀ a, L.obj (e.toOrderIso a).1 = L.obj a.1) :
    ∃ (D : LSTower arrowPoset.{u} 1 C) (_ : Coarsening ⟨F, .snoc .base p, L⟩ D), D.IsConst := by
  set V : LSTower arrowPoset.{u} 1 C := ⟨F, .snoc .base p, L⟩
  set G : arrowPoset.{u} →o arrowPoset.{u} :=
    (pointAt (⟨1⟩ : arrowPoset.{u})).comp (toPoint arrowPoset.{u})
  let h1 : F → F := fun f => if hf : p.proj f = ⟨0⟩ then (e.toOrderIso ⟨f, hf⟩).1 else f
  have h1_zero : ∀ a : {f : F // p.proj f = ⟨0⟩}, h1 a.1 = (e.toOrderIso a).1 := fun a => by
    simp only [h1]
    split_ifs with h
    · rfl
    · exact absurd a.2 h
  have h1_one : ∀ f : F, p.proj f = ⟨1⟩ → h1 f = f := fun f hf => by
    simp only [h1]
    split_ifs with h
    · exact absurd (hf.symm.trans h) arrowPoset_one_ne_zero
    · rfl
  have h1p : ∀ f, p.proj (h1 f) = ⟨1⟩ := fun f => by
    rcases arrowPoset_cases (p.proj f) with hf | hf
    · rw [h1_zero ⟨f, hf⟩]; exact (e.toOrderIso ⟨f, hf⟩).2
    · rw [h1_one f hf]; exact hf
  have h1_zero' : ∀ a : {f : F // p.proj f = ⟨0⟩},
      (⟨h1 a.1, h1p a.1⟩ : {f : F // p.proj f = ⟨1⟩}) = e.toOrderIso a := fun a =>
    Subtype.ext (h1_zero a)
  have h1_mono : Monotone h1 := fun f f' hff' => by
    have hp := p.proj.monotone hff'
    rcases arrowPoset_cases (p.proj f) with hf | hf <;>
      rcases arrowPoset_cases (p.proj f') with hf' | hf'
    · rw [h1_zero ⟨f, hf⟩, h1_zero ⟨f', hf'⟩]
      exact e.toOrderIso.monotone (show (⟨f, hf⟩ : {f : F // p.proj f = ⟨0⟩}) ≤ ⟨f', hf'⟩ from hff')
    · rw [h1_zero ⟨f, hf⟩, h1_one f' hf']
      exact ((he ⟨f, hf⟩ ⟨f', hf'⟩).1 hff' : _)
    · rw [hf, hf'] at hp
      exact absurd (show (1 : Fin 2) ≤ 0 from hp) (by decide)
    · rw [h1_one f hf, h1_one f' hf']; exact hff'
  let g : F →o Bundle.PullTotal p G :=
    ⟨fun f => ⟨(p.proj f, h1 f), (h1p f).symm⟩, fun _ _ h => ⟨p.proj.monotone h, h1_mono h⟩⟩
  let c : Bundle.Hom p (p.pullback G) :=
    { toFun := g
      proj_toFun := fun _ => rfl
      frame_mono := fun x a b hab => by
        change (p.fibre ⟨1⟩).FLE ⟨h1 a.1, h1p a.1⟩ ⟨h1 b.1, h1p b.1⟩
        rcases arrowPoset_cases x with rfl | rfl
        · rw [h1_zero' a, h1_zero' b]
          exact (e.frame_iff a b).2 hab
        · obtain ⟨a, ha⟩ := a
          obtain ⟨b, hb⟩ := b
          have ea : (⟨h1 a, h1p a⟩ : {f : F // p.proj f = ⟨1⟩}) = ⟨a, ha⟩ :=
            Subtype.ext (h1_one a ha)
          have eb : (⟨h1 b, h1p b⟩ : {f : F // p.proj f = ⟨1⟩}) = ⟨b, hb⟩ :=
            Subtype.ext (h1_one b hb)
          rw [ea, eb]
          exact hab }
  have hc : c.IsCoarsening := by
    refine (Bundle.Hom.isCoarsening_iff c).2 ⟨fun w => ?_, fun f hf => ?_⟩
    · obtain ⟨⟨i, f⟩, hw⟩ := w
      have hf1 : p.proj f = ⟨1⟩ := hw.symm
      rcases arrowPoset_cases i with rfl | rfl
      · refine ⟨(e.toOrderIso.symm ⟨f, hf1⟩).1, Subtype.ext (Prod.ext ?_ ?_)⟩
        · exact (e.toOrderIso.symm ⟨f, hf1⟩).2
        · change h1 (e.toOrderIso.symm ⟨f, hf1⟩).1 = f
          rw [h1_zero (e.toOrderIso.symm ⟨f, hf1⟩), OrderIso.apply_symm_apply]
      · exact ⟨f, Subtype.ext (Prod.ext hf1 (h1_one f hf1))⟩
    · change (p.fibre ⟨1⟩).dim ⟨h1 f, h1p f⟩ = 1
      rcases arrowPoset_cases (p.proj f) with hf0 | hf0
      · rw [h1_zero' ⟨f, hf0⟩, e.dim_eq, ← Bundle.dim_val p ⟨f, hf0⟩]
        exact hf
      · have ea : (⟨h1 f, h1p f⟩ : {f : F // p.proj f = ⟨1⟩}) = ⟨f, hf0⟩ :=
          Subtype.ext (h1_one f hf0)
        rw [ea, ← Bundle.dim_val p ⟨f, hf0⟩]
        exact hf
  let d : Coarsening V (V.pull G) :=
    { toFun := g
      isCoarsening := ⟨OrderHom.id, rfl, c.toHomOver, rfl, hc⟩
      label := CategoryTheory.Functor.ext (fun f => by
          change L.obj (h1 f) = L.obj f
          rcases arrowPoset_cases (p.proj f) with hf0 | hf0
          · rw [h1_zero ⟨f, hf0⟩]; exact hL _
          · rw [h1_one f hf0])
        fun _ _ _ => Subsingleton.elim _ _ }
  obtain ⟨k, hk⟩ := exists_pullComp V (pointAt (⟨1⟩ : arrowPoset.{u})) (toPoint arrowPoset.{u})
  exact ⟨_, d, (isConst_const _ _).of_isIso hk⟩

/-! ### Families over the arrow with a bijection of marked points -/

/-- Boolean labels are monotone. -/
lemma label_true_of_le {X : Type*} [Preorder X] (L : X ⥤ Bool) {a b : X} (h : a ≤ b)
    (ha : L.obj a = true) : L.obj b = true := by
  have := leOfHom (L.map (homOfLE h))
  rw [ha] at this
  cases hb : L.obj b
  · rw [hb] at this; exact absurd this (by decide)
  · rfl

/-- **A Boolean family over the arrow whose marked cells are singular, and in which every marked
cell over the target end has exactly one marked cell below it, coarsens onto a constant family.**
Retaining exactly the marked cells gives a coarsening whose singular cells are its marked cells
and whose singular map is a bijection; its bordism is then an isomorphism
(`Bordism.exists_eq_ofIso`). -/
theorem exists_coarsening_isConst_of_marked {F : PartOrd.{u}} (p : Bundle arrowPoset.{u} F)
    (L : F ⥤ Bool) (hO : ∀ i, (p.fibre i).IsOpen) (hs : ∀ f, L.obj f = true → p.dim f = 0)
    (hu : ∀ b : {f : F // p.proj f = ⟨1⟩}, L.obj b.1 = true →
      ∃! a : {f : F // p.proj f = ⟨0⟩}, L.obj a.1 = true ∧ a.1 ≤ b.1) :
    ∃ (D : LSTower arrowPoset.{u} 1 Bool) (_ : Coarsening ⟨F, .snoc .base p, L⟩ D),
      D.IsConst := by
  let R : ∀ i, Set {f : F // p.proj f = i} := fun i => {a | L.obj a.1 = true}
  have hR : p.IsForwardStable R :=
    Bundle.isForwardStable_iff.2 fun _ _ _ _ _ hsR hst => label_true_of_le L hst hsR
  have hsing : ∀ i, ∀ a ∈ R i, (p.fibre i).dim a = 0 := fun _ a ha =>
    (Bundle.dim_val p a).symm.trans (hs a.1 ha)
  obtain ⟨E', _, p', c, hc, hret⟩ := p.exists_retFam_eq R hR hsing
  have hN : ∀ x, p.nonTriv L x ⊆ c.retFam x := by
    rintro x s ⟨-, hnt⟩
    rw [hret]
    by_contra hsR
    have hsf : L.obj s.1 = false := by simpa [R] using hsR
    refine hnt fun r hr => ⟨?_, Subsingleton.elim _ _⟩
    change L.obj r.1 = L.obj s.1
    rw [hsf]
    cases hr' : L.obj r.1
    · rfl
    · exact absurd (label_true_of_le L (show r.1 ≤ s.1 from hr.le) hr') (by rw [hsf]; decide)
  obtain ⟨L', hL', -⟩ := Bundle.Hom.existsUnique_isLabelled hc hN
  have hlab : ∀ f, L'.obj (c.toFun f) = L.obj f := fun f => Functor.congr_obj hL' f
  -- The singular cells of `p'` are the images of the marked cells.
  have hret' : ∀ {i} (a : {f : F // p.proj f = i}), a ∈ (c.fib i).ret ↔ L.obj a.1 = true :=
    fun {i} a => by
      change a ∈ c.retFam i ↔ _
      rw [hret]
      exact Iff.rfl
  have hdim : ∀ f, p'.dim (c.toFun f) = 0 ↔ L.obj f = true := fun f => by
    rw [show p'.dim (c.toFun f) = _ from Bundle.dim_val p' ((c.fib (p.proj f)).toFun ⟨f, rfl⟩),
      OneTrussStr.Hom.dim_map_eq_zero_iff (hc _).1, hret']
  have hdim' : ∀ y, L'.obj y = true ↔ p'.dim y = 0 := fun y => by
    obtain ⟨f, rfl⟩ := hc.surjective y
    rw [hlab, hdim]
  have hO' : ∀ i, (p'.fibre i).IsOpen := fun i => (hc i).isOpen (hO i)
  have h01 : (⟨0⟩ : arrowPoset.{u}) ≤ ⟨1⟩ := show (0 : Fin 2) ≤ 1 by decide
  -- The singular map of `p'`, on images of marked cells.
  have hσ : ∀ (s : {f : F // p.proj f = ⟨0⟩}) (hs0 : (p'.fibre ⟨0⟩).dim ((c.fib ⟨0⟩).toFun s) = 0)
      (t : {f : F // p.proj f = ⟨1⟩}), s.1 ≤ t.1 →
      (p'.sing h01 ⟨(c.fib ⟨0⟩).toFun s, hs0⟩).1 = (c.fib ⟨1⟩).toFun t := fun s hs0 t hst =>
    p'.sing_eq_of_le h01 hs0 (c.toFun.monotone hst)
  have hmark : ∀ {i} (a : {f : F // p.proj f = i}), L.obj a.1 = true →
      (p.fibre i).dim a = 0 := fun a ha => hsing _ a ha
  have hbij : Function.Bijective (p'.arrowBordism h01).sing := by
    change Function.Bijective (p'.sing h01)
    refine ⟨fun α₁ α₂ he => ?_, fun β => ?_⟩
    · obtain ⟨s₁, hs₁⟩ := (hc ⟨0⟩).2 α₁.1
      obtain ⟨s₂, hs₂⟩ := (hc ⟨0⟩).2 α₂.1
      have hm₁ : L.obj s₁.1 = true := (hret' s₁).1
        ((OneTrussStr.Hom.dim_map_eq_zero_iff (hc _).1).1 (hs₁ ▸ α₁.2))
      have hm₂ : L.obj s₂.1 = true := (hret' s₂).1
        ((OneTrussStr.Hom.dim_map_eq_zero_iff (hc _).1).1 (hs₂ ▸ α₂.2))
      have hle₁ := p.le_sing h01 ⟨s₁, hmark s₁ hm₁⟩
      have hle₂ := p.le_sing h01 ⟨s₂, hmark s₂ hm₂⟩
      set b₁ := (p.sing h01 ⟨s₁, hmark s₁ hm₁⟩).1
      set b₂ := (p.sing h01 ⟨s₂, hmark s₂ hm₂⟩).1
      have hb₁ : L.obj b₁.1 = true := label_true_of_le L hle₁ hm₁
      have hb₂ : L.obj b₂.1 = true := label_true_of_le L hle₂ hm₂
      have e₁ : α₁ = ⟨(c.fib ⟨0⟩).toFun s₁, hs₁ ▸ α₁.2⟩ := Subtype.ext hs₁.symm
      have e₂ : α₂ = ⟨(c.fib ⟨0⟩).toFun s₂, hs₂ ▸ α₂.2⟩ := Subtype.ext hs₂.symm
      have hb : b₁ = b₂ := by
        refine OneTrussStr.Hom.eq_of_mem_ret_of_map_eq (hc _).1 ((hret' b₁).2 hb₁) ?_
        rw [← hσ s₁ (hs₁ ▸ α₁.2) b₁ hle₁, ← hσ s₂ (hs₂ ▸ α₂.2) b₂ hle₂,
          ← e₁, ← e₂, he]
      obtain ⟨a, -, ha⟩ := hu b₁ hb₁
      have : s₁ = s₂ :=
        (ha s₁ ⟨hm₁, hle₁⟩).trans (ha s₂ ⟨hm₂, hb ▸ hle₂⟩).symm
      rw [e₁, e₂]
      subst this
      rfl
    · obtain ⟨t, ht⟩ := (hc ⟨1⟩).2 β.1
      have hmt : L.obj t.1 = true := (hret' t).1
        ((OneTrussStr.Hom.dim_map_eq_zero_iff (hc _).1).1 (ht ▸ β.2))
      obtain ⟨s, ⟨hms, hst⟩, -⟩ := hu t hmt
      have hs0 : (p'.fibre ⟨0⟩).dim ((c.fib ⟨0⟩).toFun s) = 0 :=
        (OneTrussStr.Hom.dim_map_eq_zero_iff (hc _).1).2 ((hret' s).2 hms)
      exact ⟨⟨_, hs0⟩, Subtype.ext ((hσ s hs0 t hst).trans ht)⟩
  obtain ⟨e, he⟩ := (p'.arrowBordism h01).exists_eq_ofIso (hO' _) hbij
  have hrel : ∀ a b, a.1 ≤ b.1 ↔ e.toOrderIso a ≤ b := fun a b =>
    Iff.of_eq (congrFun (congrFun (congrArg Bordism.rel he) a) b)
  have hL'e : ∀ a, L'.obj (e.toOrderIso a).1 = L'.obj a.1 := fun a => by
    refine Bool.eq_iff_iff.2 ?_
    rw [hdim', hdim', Bundle.dim_val p' (e.toOrderIso a), e.dim_eq, ← Bundle.dim_val p' a]
  obtain ⟨D, d, hD⟩ := exists_coarsening_isConst_of_iso (F := PartOrd.of E') p' L' e hrel hL'e
  exact ⟨D, (⟨c.toFun, ⟨OrderHom.id, rfl, c.toHomOver, rfl, hc⟩, hL'⟩ :
    Coarsening ⟨F, .snoc .base p, L⟩ ⟨PartOrd.of E', .snoc .base p', L'⟩).comp d, hD⟩

/-! ### Coarsenings onto constant families -/

/-- **A coarsening of the family over an arrow onto a constant family makes it locally
trivial**: the normal form of a constant family is the pullback of a normal form along the open
map to the point, hence normal, and constant. -/
theorem locallyTrivial_of_coarsening {k : ℕ} {E : PartOrd.{u}} {U : LSTower E k C} {x y : E}
    {h : x ≤ y} {D : LSTower arrowPoset.{u} k C} (c : Coarsening (U.pull (arrowMap h)) D)
    (hD : D.IsConst) : U.LocallyTrivial h := by
  obtain ⟨G, c', -⟩ := hD
  obtain ⟨d, -⟩ := G.nf.map.exists_pull (toPoint arrowPoset.{u})
  have hN : (G.nf.tgt.const arrowPoset.{u}).IsNormal :=
    (isNormal_tgt_of_isTop G.isTop_nf).pull_of_isLowerOpen (isLowerOpen_toPoint _)
  exact ⟨⟨_, (c.comp c').comp d⟩, (isTop_iff_isNormal_tgt _).2 hN, isConst_const _ _⟩

/-! ### The penultimate level (Thm 4.17) and Cor 4.18 -/

variable {N : ℕ}

/-- **Globularity at the penultimate level** (Wei Thm 4.17, `globularAt_penultimate`): a fibrewise
open `(m, n + 2)`-CMD over a point is globular at level `n + 1`.  For `m ≤ n` this is
`globularAt_above`; for `m = n + 1`, over an arrow between fibre-regular cells the marked cells
are singular and correspond bijectively (`IsCMDmn.existsUnique_marked_below`), so the family
coarsens onto a constant family (`exists_coarsening_isConst_of_marked`). -/
theorem globularAt_penultimate {n m : ℕ} {A : LSTower pointPoset.{u} (n + 1 + 1) Bool}
    (hA : A.IsCMDmn m) (hO : A.tower.IsFibOpen) : GlobularAt n 1 A := by
  by_cases hm : m ≤ n
  · exact globularAt_above hA hm
  obtain rfl : m = n + 1 := by have := hA.1; omega
  rcases A with ⟨F, _ | ⟨T, q⟩, L⟩
  intro hx hy hxy
  rename_i x y
  have h01 : (⟨0⟩ : arrowPoset.{u}) ≤ ⟨1⟩ := show (0 : Fin 2) ≤ 1 by decide
  obtain ⟨D, c, hD⟩ := exists_coarsening_isConst_of_marked
    (F := PartOrd.of (Bundle.PullTotal q (arrowMap hxy))) (q.pullback (arrowMap hxy))
    ((q.pullSnd (arrowMap hxy)).monotone.functor ⋙ L)
    (fun i => (hO.2 _).of_iso (q.pullFibreTrussIso (arrowMap hxy) i))
    (fun z hz => by
      have h0 := hA.dimSig_eq_zero hz (Fin.last _) le_rfl
      rw [STower.dimSig_snoc, Fin.snoc_last] at h0
      exact (Bundle.dim_val q ⟨z.1.2, z.2.symm⟩).symm.trans h0)
    (fun b hb => by
      obtain ⟨⟨⟨i, w⟩, hwz⟩, hi⟩ := b
      change i = ⟨1⟩ at hi
      subst hi
      obtain ⟨v, ⟨hv1, hv2, hv3⟩, hvu⟩ :=
        hA.existsUnique_marked_below hxy hy (show q.proj w = y from hwz.symm) hb
      refine ⟨⟨⟨(⟨0⟩, v), hv1.symm⟩, rfl⟩, ⟨hv2, ⟨h01, hv3⟩⟩, ?_⟩
      rintro ⟨⟨⟨i', v'⟩, hv'⟩, hi'⟩ ⟨hl, -, hle⟩
      change i' = ⟨0⟩ at hi'
      subst hi'
      obtain rfl := hvu v' ⟨hv'.symm, hl, hle⟩
      rfl)
  exact locallyTrivial_of_coarsening (U := upperPart 1 ⟨F, .snoc T q, L⟩) (h := hxy) c hD

/-- **Only the levels from `2` to `min m (N - 2)` need checking** (Wei Cor 4.18,
`globular_iff_range`), for a fibrewise open `(m, N)`-CMD over a point. -/
theorem globular_iff_range {m : ℕ} {A : LSTower pointPoset.{u} N Bool} (hA : A.IsCMDmn m)
    (hO : A.tower.IsFibOpen) :
    A.Globular ↔ ∀ n k (h : N = n + 1 + k), 2 ≤ n + 1 → n + 1 ≤ min m (N - 2) →
      GlobularAt n k (A.castHeight h) :=
  globular_iff_remaining hA fun n h => by
    subst h
    exact globularAt_penultimate hA hO

/-- **A fibrewise open CMD of height at most three is globular** (Wei Cor 4.18,
`globular_of_height_le_three`). -/
theorem globular_of_height_le_three {m : ℕ} {A : LSTower pointPoset.{u} N Bool}
    (hA : A.IsCMDmn m) (hO : A.tower.IsFibOpen) (hN : N ≤ 3) : A.Globular :=
  (globular_iff_range hA hO).2 fun _ _ _ h2 h3 => by omega

/-- **Cor 4.18** (Wei `globular_of_height_or_dimension_small`): a fibrewise open `(m, N)`-CMD over
a point with `N ≤ 3` or `m ≤ 1` is globular. -/
theorem globular_of_height_or_dimension_small {m : ℕ} {A : LSTower pointPoset.{u} N Bool}
    (hA : A.IsCMDmn m) (hO : A.tower.IsFibOpen) (h : N ≤ 3 ∨ m ≤ 1) : A.Globular :=
  h.elim (globular_of_height_le_three hA hO) (globular_of_dim_le_one hA)

end LSTower

end FCT.Truss
