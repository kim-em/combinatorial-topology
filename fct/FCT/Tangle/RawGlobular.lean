module

public import FCT.Tangle.Globular

/-!
# Raw globularity (Wei Lemma 4.15)

A normal boundary globular tower is boundary raw globular (Wei's thesis Lemma 4.15; TT
`ArrowGlobularityPullback.lean` `boundaryRawGlobular_of_normal_boundaryGlobular`, statements
only).  The proof goes through the stability of normality under pullback.

## Main declarations

* `IsLowerOpen G`: a monotone map that is open for the topology of lower sets.  Pullbacks along
  open maps have open top maps (`STower.isLowerOpen_pullMap`); end sections are open
  (`Bundle.isLowerOpen_endSec`, Wei `sectionAt_open`), by `IsBordism.eq_fmin_of_rel`,
  `eq_fmax_of_rel`: only the frame ends of `X` are related to the frame ends of `Y`.
* `STower.exists_pullMap_eq`, `STower.exists_pull_lift`: cells and comparisons lift to
  pullbacks over prescribed base points.
* `Bundle.skClassifier_ofSk`: the strict classifier of the reconstruction `R(N)` is `N`.
* **Normality in blocks**, `LSTower.isNormal_iff_blocks` (Wei `succ_isNormal_iff`):
  `A.IsNormal ↔ A.TopNormal ∧ A.lowerSk.IsNormal`.  The lower part of a normal form with
  top-normal target is a normal form of the lower tower (`LSTower.exists_lowerOut`).
* `LSTower.lowerSk_pull`: the lower tower of a pullback of top-normal towers is the pullback of
  the lower tower.
* `Bundle.FibreWitness q L π x`: every singular cell over `x` lies above a nontrivially labelled
  cell over the same `π`-fibre.  Such witnesses give normality (`isNormal_of_fibreWitness`), pull
  back (`FibreWitness.pullback`, `LSTower.fibreWitness_pull`) and reflect along labelled
  coarsenings (`Bundle.Hom.mem_nonTriv_of_map`).
* `LSTower.fibreWitness_of_locallyTrivial`: a top-normal family that is locally trivial on the
  arrows in the image of an open map has its witnesses inside fibres over that image (the top step
  of Wei `topNormal_pull_of_locallyTrivial`).  `LocallyTrivial.lowerSk`: local triviality passes
  to the lower tower.
* **`LSTower.isNormal_pull_of_locallyTrivial`** (Wei `normal_pull_of_locallyTrivial`): if `A` is
  normal and locally trivial on every arrow in the image of an open map `σ`, then `A.pull (σ ∘ G)`
  is normal for every monotone `G`.  `locallyRawTrivial_of_isNormal` is the case `σ = id`.
* **Lemma 4.15**: `LSTower.boundaryRawAt_of_boundaryAt` at each level, and
  `LSTower.boundaryRawGlobular_of_boundaryGlobular`.

## Comparison with Wei

Wei first pulls the upper part back along the end section, which is open, and then applies
`normal_pull_of_locallyTrivial` with `σ = id`.  Here the open map `σ` is part of the statement,
so that the composite of two pullbacks never has to be compared with one pullback: the pullback
of a pullback is not the pullback along the composite on the nose, only up to isomorphism.  The
top step uses witnesses inside fibres where Wei restricts a normaliser to the fibre over the end
of the arrow; the recursion relabels by the strict skeleton `LTBord.Sk C`, which raises the label
universe, so the induction runs for labels in `Type (max (u + 1) w)` and the general statement
moves the labels to `AsSmall C` and back (`LSTower.toSmall`, `ofSmall`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁ w

/-! ### Open maps -/

/-- A monotone map is **open** for the topology of lower sets: everything below an image is the
image of something below. -/
def IsLowerOpen {E E' : Type*} [Preorder E] [Preorder E'] (G : E' →o E) : Prop :=
  ∀ (x' : E') (x : E), x ≤ G x' → ∃ y', y' ≤ x' ∧ G y' = x

lemma IsLowerOpen.comp {E E' E'' : Type*} [Preorder E] [Preorder E'] [Preorder E'']
    {G : E' →o E} {H : E'' →o E'} (hG : IsLowerOpen G) (hH : IsLowerOpen H) :
    IsLowerOpen (G.comp H) := fun z x h => by
  obtain ⟨y', hy', rfl⟩ := hG (H z) x h
  obtain ⟨z', hz', rfl⟩ := hH z y' hy'
  exact ⟨z', hz', rfl⟩

lemma isLowerOpen_toPoint (E : PartOrd.{u}) : IsLowerOpen (toPoint E) :=
  fun x' _ _ => ⟨x', le_rfl, Subsingleton.elim _ _⟩

namespace STower

variable {B : PartOrd.{u}}

/-- Coarsenings of towers lie over the identity of the base. -/
lemma IsCoarsening.proj_apply {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) (x : F) :
    T'.proj (f x) = T.proj x := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, -⟩ := hf
    change T'.proj (p'.proj (c.toFun x)) = T.proj (p.proj x)
    rw [c.proj_toFun, ih ha]

variable {k : ℕ} {E F E' : PartOrd.{u}}

/-- **Pullbacks along open maps have open top maps.** -/
theorem isLowerOpen_pullMap : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F) {E' : PartOrd.{u}}
    {G : E' →o E}, IsLowerOpen G → IsLowerOpen (pullMap U G)
  | 0, _, _, base, _, _, hG => hG
  | _ + 1, _, _, snoc U q, _, G, hG => fun z f hf => by
    have h1 : q.proj f ≤ pullMap U G z.1.1 := by
      rw [z.2]; exact q.proj.monotone hf
    obtain ⟨y', hy', hy'e⟩ := isLowerOpen_pullMap U hG z.1.1 (q.proj f) h1
    exact ⟨⟨(y', f), hy'e⟩, ⟨hy', hf⟩, rfl⟩

/-- Pullbacks along surjective maps have surjective top maps. -/
lemma surjective_pullMap (U : STower E k F) {G : E' →o E} (hG : Function.Surjective G) :
    Function.Surjective (pullMap U G) := fun f => by
  have : f ∈ Set.range (pullMap U G) := by rw [range_pullMap]; exact hG _
  exact this

/-- A cell over an image point lifts to the pullback, over the given point. -/
theorem exists_pullMap_eq : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F) {E' : PartOrd.{u}}
    (G : E' →o E) {x : F} {p : E'}, U.proj x = G p →
      ∃ x', pullMap U G x' = x ∧ (U.pull G).proj x' = p
  | 0, _, _, base, _, _, _, p, h => ⟨p, h.symm, rfl⟩
  | _ + 1, _, _, snoc U q, _, G, x, _, h => by
    obtain ⟨x₁, hx₁, hp⟩ := exists_pullMap_eq U G (x := q.proj x) h
    exact ⟨⟨(x₁, x), hx₁⟩, rfl, hp⟩

/-- **Lifting comparisons to a pullback**: below a cell `z` of the pullback, a cell `x` below the
image of `z` lifts over any prescribed point below the base point of `z`. -/
theorem exists_pull_lift : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F) {E' : PartOrd.{u}}
    (G : E' →o E) (z : pullTop U G) {x : F} {p : E'}, x ≤ pullMap U G z →
      p ≤ (U.pull G).proj z → G p = U.proj x →
      ∃ x', x' ≤ z ∧ pullMap U G x' = x ∧ (U.pull G).proj x' = p
  | 0, _, _, base, _, _, _, _, p, _, hp, h => ⟨p, hp, h, rfl⟩
  | _ + 1, _, _, snoc U q, _, G, z, x, _, hx, hp, h => by
    have h1 : q.proj x ≤ pullMap U G z.1.1 := by rw [z.2]; exact q.proj.monotone hx
    obtain ⟨x₁, hx₁, hx₁e, hx₁p⟩ := exists_pull_lift U G z.1.1 h1 hp h
    exact ⟨⟨(x₁, x), hx₁e⟩, ⟨hx₁, hx⟩, rfl, hx₁p⟩

end STower

/-! ### End sections are open (Wei `sectionAt_open`) -/

namespace IsBordism

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S} {R : T → S → Prop}

open OneTrussStr

/-- Only the frame-first element of `X` is related to the frame-first element of `Y`. -/
theorem eq_fmin_of_rel (hR : IsBordism X Y R) (hX : X.IsOpen) (hY : Y.IsOpen) {a : T}
    (h : R a Y.fmin) : a = X.fmin := by
  have hYb : Y.dim Y.fmin = 1 := Y.dim_frameEnd hY .lower
  have ha : X.dim a = 1 := by
    rcases X.dim_eq_zero_or_one a with h0 | h1
    · exact absurd (hR.dim_eq_zero_of_rel h0 h) (by rw [hYb]; decide)
    · exact h1
  have hXa : X.dim X.fmin = 1 := X.dim_frameEnd hX .lower
  by_contra hne
  have hlt : X.FLT X.fmin a := X.fLT_of_fLE_of_ne (X.fmin_fLE a) (Ne.symm hne)
  obtain ⟨c, hc, hca⟩ := X.exists_fCov_of_fLT hlt
  have hc0 : X.dim c = 0 := by
    rcases X.dim_eq_zero_or_one c with h0 | h1
    · exact h0
    · exact absurd (h1.trans hXa.symm) (X.dim_ne_of_fAdj (Or.inl hc)).symm
  have hca' : X.FLT c a := X.fLT_of_fLE_of_ne hca (X.ne_of_dim_eq_zero_of_dim_eq_one hc0 ha)
  obtain ⟨d, hd, hRd⟩ := hR.sing_exists c hc0
  have hYlt : Y.FLT Y.fmin d :=
    Y.fLT_of_fLE_of_ne (Y.fmin_fLE d) (Y.ne_of_dim_eq_zero_of_dim_eq_one hd hYb).symm
  exact hR.bimono hca' hYlt hRd h

/-- Only the frame-last element of `X` is related to the frame-last element of `Y`. -/
theorem eq_fmax_of_rel (hR : IsBordism X Y R) (hX : X.IsOpen) (hY : Y.IsOpen) {a : T}
    (h : R a Y.fmax) : a = X.fmax := by
  have hYb : Y.dim Y.fmax = 1 := Y.dim_frameEnd hY .upper
  have ha : X.dim a = 1 := by
    rcases X.dim_eq_zero_or_one a with h0 | h1
    · exact absurd (hR.dim_eq_zero_of_rel h0 h) (by rw [hYb]; decide)
    · exact h1
  have hXa : X.dim X.fmax = 1 := X.dim_frameEnd hX .upper
  by_contra hne
  have hlt : X.FLT a X.fmax := X.fLT_of_fLE_of_ne (X.fLE_fmax a) hne
  obtain ⟨c, hc, hac⟩ := X.exists_fCov_of_fLT' hlt
  have hc0 : X.dim c = 0 := by
    rcases X.dim_eq_zero_or_one c with h0 | h1
    · exact h0
    · exact absurd (h1.trans hXa.symm) (X.dim_ne_of_fAdj (Or.inl hc))
  have hac' : X.FLT a c := X.fLT_of_fLE_of_ne hac (X.ne_of_dim_eq_zero_of_dim_eq_one hc0 ha).symm
  obtain ⟨d, hd, hRd⟩ := hR.sing_exists c hc0
  have hYlt : Y.FLT d Y.fmax :=
    Y.fLT_of_fLE_of_ne (Y.fLE_fmax d) (Y.ne_of_dim_eq_zero_of_dim_eq_one hd hYb)
  exact hR.bimono hac' hYlt h hRd

/-- Only the `e`-end of `X` is related to the `e`-end of `Y`. -/
theorem eq_frameEnd_of_rel (hR : IsBordism X Y R) (hX : X.IsOpen) (hY : Y.IsOpen) (e : FrameEnd)
    {a : T} (h : R a (Y.frameEnd e)) : a = X.frameEnd e := by
  cases e
  · exact hR.eq_fmin_of_rel hX hY h
  · exact hR.eq_fmax_of_rel hX hY h

end IsBordism

namespace Bundle

variable {B : Type*} [PartialOrder B] {E : Type*} [PartialOrder E] {p : Bundle B E}

/-- **End sections are open** (Wei `sectionAt_open`): a cell below the end of a fibre is the end
of its own fibre. -/
theorem isLowerOpen_endSec (ho : ∀ x, (p.fibre x).IsOpen) (e : FrameEnd) :
    IsLowerOpen (p.endSec ho e) := fun x f hf => by
  have hyx : p.proj f ≤ x := by
    have := p.proj.monotone hf
    rwa [proj_endSec] at this
  refine ⟨p.proj f, hyx, ?_⟩
  have := (p.arrow hyx).eq_frameEnd_of_rel (ho _) (ho _) e (a := ⟨f, rfl⟩) hf
  exact (congrArg Subtype.val this).symm

end Bundle

lemma STower.isLowerOpen_sideSec {B F : PartOrd.{u}} (e : FrameEnd) (n k : ℕ)
    (T : STower B (n + 1 + k) F) (hT : T.IsFibOpen) : IsLowerOpen (sideSec e n k T hT) :=
  Bundle.isLowerOpen_endSec _ e

/-! ### The classifier of a reconstruction -/

namespace LTBord

variable {C : Type u₁} [Category.{v₁} C]

/-- Functors related by a strict natural isomorphism have equal skeleta. -/
theorem comp_toSk_eq_of_isStrict {V : Type*} [Category V] {F G : V ⥤ LTBord.{u} C} (η : F ≅ G)
    (hη : ∀ x, IsStrict (η.app x)) : F ⋙ toSk = G ⋙ toSk := by
  fapply CategoryTheory.Functor.ext
  · exact fun x => Sk.mk_eq_mk (hη x)
  · intro x y f
    exact toSk_map_eq (hη x) (hη y) (η.hom.naturality f)

/-- The skeleton functor retracts the inclusion of the skeleton. -/
theorem fromSk_comp_toSk : fromSk ⋙ toSk = 𝟭 (Sk.{u} C) := by
  have hrep : ∀ s : Sk.{u} C, Sk.rep (Sk.out s) =
      eqToIso (congrArg Sk.out (Quotient.out_eq s)) :=
    fun s => (Sk.isStrict_rep _).eq (isStrict_eqToIso _)
  fapply CategoryTheory.Functor.ext
  · exact fun s => Quotient.out_eq s
  · intro s t f
    change Sk.homMk ((Sk.rep s.out).hom ≫ f ≫ (Sk.rep t.out).inv) = _
    rw [hrep, hrep]
    simp only [eqToIso.hom, eqToIso.inv, Sk.eqToHom_def]
    rfl

end LTBord

namespace Bundle

variable {C : Type u₁} [Category.{v₁} C] {V : Type u} [PartialOrder V]

/-- **The strict classifier of a reconstruction** `R(N)` is `N`. -/
theorem skClassifier_ofSk (N : V ⥤ LTBord.Sk.{u} C) :
    (ofSk N).skClassifier (ofSkLabel N) = N := by
  unfold skClassifier
  rw [LTBord.comp_toSk_eq_of_isStrict (toLFunctorOfLFunctorIso (N ⋙ LTBord.fromSk))
    (fun x => LTBord.isStrict_isoOfIso _ _), Functor.assoc, LTBord.fromSk_comp_toSk]
  rfl

end Bundle

/-! ### Normality in blocks -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- On a top-normal tower, the lower labelling is the classifier of the top bundle itself. -/
lemma lowerSk_label_of_topNormal (A : LSTower B (n + 1) C) (hA : A.TopNormal) :
    A.lowerSk.label = A.tower.topBundle.skClassifier A.label :=
  Bundle.skClassifier_eq_of_isNormal (A.tower.topBundle.normalMap_isNormalising A.label).1 hA
    (Bundle.isNormal_NF _ _)

/-- **The lower part of a normal form.**  A terminal coarsening `R` of `V` with top-normal target
restricts to a terminal coarsening of `V.lowerSk` with target `R.tgt.lowerSk`. -/
theorem exists_lowerOut {V : LSTower B (n + 1) C} (R : Out V) (hR : R.tgt.TopNormal)
    (htop : IsTop R) : ∃ R' : Out V.lowerSk, IsTop R' ∧ R'.tgt = R.tgt.lowerSk := by
  obtain ⟨F, V₀, L⟩ := V
  obtain ⟨⟨F', W₀, M⟩, ⟨f, hf, hfL⟩⟩ := R
  cases V₀ with | snoc T p =>
  cases W₀ with | snoc T' q =>
  obtain ⟨a, c₁, ha, hc₁, -, -, rfl⟩ := hf.factor
  have hc₁L : c₁.IsLabelled L (q.pullLabel a M) := Bundle.isLabelled_pullLabel_iff.2 hfL
  have hNpb : (q.pullback a).IsNormal (q.pullLabel a M) :=
    Bundle.IsNormal.pullback (fun _ _ h => ha.exists_le_of_le_map h) hR
  have hRq : (q.NF M).skClassifier (q.normalLabel M) = q.skClassifier M :=
    Bundle.skClassifier_eq_of_isNormal (q.normalMap_isNormalising M).1 hR (Bundle.isNormal_NF _ _)
  obtain ⟨k, ⟨hk, -⟩, -⟩ := (p.normalMap_isNormalising L).2 _ _ _ c₁ ⟨hc₁, hc₁L⟩
  have hlab : a.monotone.functor ⋙ (q.NF M).skClassifier (q.normalLabel M) =
      (p.NF L).skClassifier (p.normalLabel L) := by
    rw [hRq, Bundle.comp_skClassifier_pullback,
      Bundle.skClassifier_eq_of_isNormal hk hNpb (Bundle.isNormal_NF _ _)]
  refine ⟨⟨⟨_, T', (q.NF M).skClassifier (q.normalLabel M)⟩, ⟨a, ha, hlab⟩⟩, fun Q => ?_, rfl⟩
  obtain ⟨kk, hkk⟩ := htop (lam _ (psi Q))
  obtain ⟨b, c₂, hb, hc₂, -, -, hkf⟩ := kk.isCoarsening.factor
  have hc₂L : c₂.IsLabelled (Bundle.ofSkLabel Q.tgt.label) (q.pullLabel b M) := by
    refine Bundle.isLabelled_pullLabel_iff.2 ?_
    rw [← hkf]
    exact kk.label
  have hNb : (q.pullback b).IsNormal (q.pullLabel b M) :=
    Bundle.IsNormal.pullback (fun _ _ h => hb.exists_le_of_le_map h) hR
  have hlabb : b.monotone.functor ⋙ (q.NF M).skClassifier (q.normalLabel M) = Q.tgt.label := by
    rw [hRq, Bundle.comp_skClassifier_pullback,
      Bundle.skClassifier_eq_of_isNormal ⟨hc₂, hc₂L⟩ (psiTgt_topNormal Q) hNb]
    exact Bundle.skClassifier_ofSk _
  refine ⟨⟨b, hb, hlabb⟩, Coarsening.ext fun x => ?_⟩
  obtain ⟨e, rfl⟩ := p.proj_surjective x
  have h1 : q.proj (kk.toFun ((psiMap Q).toFun ((topNormalise ⟨F, .snoc T p, L⟩).toFun e))) =
      q.proj ((Bundle.pullbackFst q a).toFun (c₁.toFun e)) :=
    congrArg (fun c : Coarsening _ _ => q.proj (c.toFun e)) hkk
  have h2 : q.proj (kk.toFun ((psiMap Q).toFun ((topNormalise ⟨F, .snoc T p, L⟩).toFun e))) =
      b (Q.map.toFun (p.proj e)) := by
    rw [hkf]
    refine ((Bundle.pullbackFst q b).proj_toFun _).trans (congrArg b ((c₂.proj_toFun _).trans ?_))
    exact (psiMap_proj Q _).trans (congrArg Q.map.toFun ((p.normalMap L).proj_toFun e))
  have h3 : q.proj ((Bundle.pullbackFst q a).toFun (c₁.toFun e)) = a (p.proj e) :=
    ((Bundle.pullbackFst q a).proj_toFun _).trans (congrArg a (c₁.proj_toFun e))
  change b (Q.map.toFun (p.proj e)) = a (p.proj e)
  rw [← h2, ← h3]
  exact h1

/-- The lift of the identity of `A.lowerSk` lies below `Φ` of the identity. -/
theorem psi_refl_le_phi_refl (A : LSTower B (n + 1) C) :
    psi (Out.refl A.lowerSk) ≤ A.phi (Out.refl A) := by
  have hs := Bundle.isLabelledCoarsening_skHom (A.tower.topBundle.NF A.label)
    (A.tower.topBundle.normalLabel A.label)
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (Bundle.isNormal_NF A.tower.topBundle A.label).2 _ _ _ _ hs
  refine ⟨⟨h.toFun, ?_, hh.2⟩, (Coarsening.eq_id _).trans (Coarsening.eq_id _).symm⟩
  exact STower.IsCoarsening.append (F' := A.topNF.top) (p' := A.tower.topBundle.NF A.label)
    (STower.IsCoarsening.id A.tower.lower) ((Bundle.Hom.isCoarsening_toHomOver_iff _).2 hh.1)

/-- **Normality in blocks** (Wei `succ_isNormal_iff`): a tower of positive height is normal iff it
is top-normal and its lower tower, labelled by the strict classifier of the top bundle, is
normal. -/
theorem isNormal_iff_blocks (A : LSTower B (n + 1) C) :
    A.IsNormal ↔ A.TopNormal ∧ A.lowerSk.IsNormal := by
  constructor
  · intro hA
    have hT : A.TopNormal := ((isTop_iff A).1 hA).2
    obtain ⟨R', hR', he⟩ := exists_lowerOut (Out.refl A) hT hA
    refine ⟨hT, ?_⟩
    have := isNormal_tgt_of_isTop hR'
    rwa [he] at this
  · rintro ⟨hT, hL⟩
    refine (isTop_iff A).2 ⟨fun J => ?_, hT⟩
    obtain ⟨Q, hQ⟩ := exists_le_psi J
    exact hQ.trans ((psi_mono (hL Q)).trans (psi_refl_le_phi_refl A))

end LSTower

/-! ### Witnesses inside a fibre -/

lemma isIdLabelled_of_comp {C : Type u₁} [Category.{v₁} C] {T S : Type*} [PartialOrder T]
    [PartialOrder S]
    {f : T → S} (hf : Monotone f) {L : T ⥤ C} {L' : S ⥤ C} (hL : hf.functor ⋙ L' = L) {a b : T}
    (hab : a ≤ b) (h : IsIdLabelled L hab) : IsIdLabelled L' (hf hab) := by
  subst hL
  exact h

namespace Bundle

variable {X F F' : Type u} [PartialOrder X] [PartialOrder F] [PartialOrder F'] {E : Type*}
  {C : Type u₁} [Category.{v₁} C]

/-- **Nontriviality reflects along labelled coarsenings**: if the image of a cell is
nontrivially labelled, so is the cell. -/
theorem Hom.mem_nonTriv_of_map {p : Bundle X F} {p' : Bundle X F'} {c : Hom p p'} {L : F ⥤ C}
    {L' : F' ⥤ C} (hc : c.IsLabelledCoarsening L L') {x : X} {s : {e : F // p.proj e = x}}
    (h : c.fibreMap x s ∈ p'.nonTriv L' x) : s ∈ p.nonTriv L x := by
  obtain ⟨hd, hn⟩ := h
  have hret : s ∈ c.retFam x := (OneTrussStr.Hom.dim_map_eq_zero_iff (hc.1 x).1).1 hd
  refine ⟨dim_eq_zero_of_mem_retFam hret, fun H => hn fun r' hr' => ?_⟩
  obtain ⟨r, hrs, hr⟩ := Hom.exists_le_of_le_map hc.1 (b := s.1) (e := r'.1) hr'.le
  have hrx : p.proj r = x := by rw [← c.proj_toFun r, hr]; exact r'.2
  obtain rfl : r' = c.fibreMap x ⟨r, hrx⟩ := Subtype.ext hr.symm
  have hne : (⟨r, hrx⟩ : {e : F // p.proj e = x}) ≠ s := by
    rintro rfl
    exact lt_irrefl _ hr'
  exact isIdLabelled_of_comp (c.fib x).face_mono (hc.2.fib x) _ (H _ (lt_of_le_of_ne hrs hne))

/-- A singular cell `s` over `x` is **witnessed inside the fibre of `π`** if it lies above a
nontrivially labelled singular cell over some `y` with `π y = π x`. -/
def FibreWitness (q : Bundle X F) (L : F ⥤ C) (π : X → E) (x : X) : Prop :=
  ∀ s : {f : F // q.proj f = x}, (q.fibre x).dim s = 0 →
    ∃ (y : X) (s₀ : {f : F // q.proj f = y}), π y = π x ∧ s₀ ∈ q.nonTriv L y ∧ s₀.1 ≤ s.1

variable {q : Bundle X F} {L : F ⥤ C} {π : X → E}

/-- Witnesses inside fibres are witnesses: such a bundle is normal. -/
theorem isNormal_of_fibreWitness (h : ∀ x, q.FibreWitness L π x) : q.IsNormal L := by
  refine (isNormal_iff q L).2 fun x => Set.ext fun s =>
    ⟨fun hs => dim_eq_zero_of_mem_closure hs, fun hs => ?_⟩
  obtain ⟨y, s₀, -, h0, hle⟩ := h x s hs
  exact ⟨y, s₀, dim_eq_zero_of_mem_nonTriv h0, h0, hle⟩

/-- Over a subsingleton, a normal bundle has its witnesses inside fibres. -/
theorem fibreWitness_of_isNormal [Subsingleton E] (hq : q.IsNormal L) (π : X → E) (x : X) :
    q.FibreWitness L π x := by
  intro s hs
  have : s ∈ q.closure (q.nonTriv L) x := by rw [(isNormal_iff q L).1 hq x]; exact hs
  obtain ⟨y, s₀, -, h0, hle⟩ := this
  exact ⟨y, s₀, Subsingleton.elim _ _, h0, hle⟩

/-- **Witnesses inside fibres pull back** along a base map `H` that lifts comparisons inside the
fibres of `π` to comparisons inside the fibres of `π'`. -/
theorem FibreWitness.pullback {X' : Type u} [PartialOrder X'] {E' : Type*} {H : X' →o X}
    {π' : X' → E'} {z : X'}
    (hlift : ∀ y, y ≤ H z → π y = π (H z) → ∃ y', y' ≤ z ∧ H y' = y ∧ π' y' = π' z)
    (hz : q.FibreWitness L π (H z)) : (q.pullback H).FibreWitness (q.pullLabel H L) π' z := by
  rintro ⟨⟨⟨z₁, f⟩, hzf⟩, rfl⟩ hs
  obtain ⟨y, s₀, hπ, h0, hle⟩ := hz (pullFibreIso H q _ ⟨⟨⟨z₁, f⟩, hzf⟩, rfl⟩) hs
  have hy : y ≤ H z₁ :=
    calc y = q.proj s₀.1 := s₀.2.symm
      _ ≤ q.proj f := q.proj.monotone hle
      _ = H z₁ := hzf.symm
  obtain ⟨y', hy', rfl, hπ'⟩ := hlift y hy hπ
  exact ⟨y', ⟨⟨(y', s₀.1), s₀.2.symm⟩, rfl⟩, hπ', (mem_nonTriv_pullback H _).2 h0, ⟨hy', hle⟩⟩

end Bundle

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C] {k : ℕ} {E E' : PartOrd.{u}}

/-! ### Pullbacks of top-normal towers -/

/-- **The lower tower of a pullback** is the pullback of the lower tower, when both towers are
top-normal. -/
theorem lowerSk_pull (A : LSTower E (k + 1) C) (G : E' →o E) (hA : A.TopNormal)
    (hAG : (A.pull G).TopNormal) : (A.pull G).lowerSk = A.lowerSk.pull G := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with | snoc U q =>
  have h : ((⟨F, .snoc U q, L⟩ : LSTower E (k + 1) C).pull G).lowerSk.label =
      ((⟨F, .snoc U q, L⟩ : LSTower E (k + 1) C).lowerSk.pull G).label := by
    rw [lowerSk_label_of_topNormal _ hAG]
    change _ = (STower.pullMap U G).monotone.functor ⋙
      (⟨F, .snoc U q, L⟩ : LSTower E (k + 1) C).lowerSk.label
    rw [lowerSk_label_of_topNormal _ hA]
    exact (Bundle.comp_skClassifier_pullback q L _).symm
  exact congrArg (fun M => (⟨_, U.pull G, M⟩ : LSTower E' k (LTBord.Sk.{u} C))) h

/-- Pullbacks along open maps of top-normal towers are top-normal. -/
theorem TopNormal.pull_of_isLowerOpen {A : LSTower E (k + 1) C} (hA : A.TopNormal)
    {G : E' →o E} (hG : IsLowerOpen G) : (A.pull G).TopNormal := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with | snoc U q =>
  exact Bundle.IsNormal.pullback (STower.isLowerOpen_pullMap U hG) hA

/-- A constant family over a nonempty base is top-normal only if its fibre is. -/
theorem TopNormal.of_const {Fp : LSTower pointPoset.{u} (k + 1) C} [Nonempty E]
    (h : (Fp.const E).TopNormal) : Fp.TopNormal := by
  obtain ⟨Fpt, A₀, L⟩ := Fp
  cases A₀ with | snoc U q =>
  refine Bundle.IsNormal.of_pullback (STower.isLowerOpen_pullMap U (isLowerOpen_toPoint E))
    (STower.surjective_pullMap U fun _ => ⟨Classical.arbitrary E, Subsingleton.elim _ _⟩) h

/-- **Witnesses inside fibres pull back** to witnesses inside the fibres of the pullback. -/
theorem fibreWitness_pull (A : LSTower E (k + 1) C) (G : E' →o E)
    (h : ∀ x, A.tower.lower.proj x ∈ Set.range G →
      A.tower.topBundle.FibreWitness A.label A.tower.lower.proj x)
    (z : (A.pull G).tower.lowerTop) :
    (A.pull G).tower.topBundle.FibreWitness (A.pull G).label (A.pull G).tower.lower.proj z := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with | snoc U q =>
  refine Bundle.FibreWitness.pullback (H := STower.pullMap U G) (π := U.proj)
    (fun y hy hyπ => ?_) (h _ ⟨_, (STower.proj_pullMap U G z).symm⟩)
  exact STower.exists_pull_lift U G z hy le_rfl ((STower.proj_pullMap U G z).symm.trans hyπ.symm)

/-! ### Locally trivial normal families -/

/-- **Local triviality puts the witnesses inside fibres** (the top step of Wei
`topNormal_pull_of_locallyTrivial`).  Let `A` be top-normal and locally trivial on every arrow in
the image of an open map `σ`.  Then every singular cell of the top bundle over a cell `x` above
the image of `σ` lies above a nontrivially labelled cell over the same base point as `x`.

The witness given by top-normality may lie over a smaller base point `σ d'`.  Over the arrow
`σ d' ≤ σ e'` the normal form is a constant family, whose top bundle has its witnesses inside
fibres; these witnesses lift back along the normal form. -/
theorem fibreWitness_of_locallyTrivial (A : LSTower E (k + 1) C) (hA : A.TopNormal)
    {σ : E' →o E} (hσ : IsLowerOpen σ)
    (ht : ∀ {a b : E'} (h : a ≤ b), A.LocallyTrivial (σ.monotone h))
    (x : A.tower.lowerTop) (hx : A.tower.lower.proj x ∈ Set.range σ) :
    A.tower.topBundle.FibreWitness A.label A.tower.lower.proj x := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with | snoc U q =>
  change U.proj x ∈ Set.range σ at hx
  obtain ⟨e', he'⟩ := hx
  intro s hs
  have hsc : s ∈ q.closure (q.nonTriv L) x := by rw [(Bundle.isNormal_iff q L).1 hA x]; exact hs
  obtain ⟨y, s₀, -, h0, hle⟩ := hsc
  have hyx : y ≤ x := (s₀.2.symm.trans_le (q.proj.monotone hle)).trans_eq s.2
  obtain ⟨d', hd', hd'e⟩ := hσ e' (U.proj y) (le_of_le_of_eq (U.proj.monotone hyx) he'.symm)
  obtain ⟨R, hR, Fp, i, -⟩ := ht hd'
  obtain ⟨Fpt, Fp₀, Lp⟩ := Fp
  cases Fp₀ with | snoc Up qp =>
  obtain ⟨xl, hxl, -⟩ := STower.exists_pullMap_eq U (arrowMap (σ.monotone hd')) (x := x)
    (p := ⟨1⟩) he'.symm
  obtain ⟨yl, hyl, rfl, -⟩ := STower.exists_pull_lift U (arrowMap (σ.monotone hd')) xl (x := y)
    (p := ⟨0⟩) (le_of_le_of_eq hyx hxl.symm) (show (0 : Fin 2) ≤ _ from Fin.zero_le _) hd'e
  have hR' : IsTop (⟨_, R.map.comp i⟩ : Out _) := fun Q => (hR Q).trans ⟨i, rfl⟩
  have hDT : (LSTower.const ⟨Fpt, .snoc Up qp, Lp⟩ arrowPoset.{u}).TopNormal :=
    ((isNormal_iff_blocks _).1 (isNormal_tgt_of_isTop hR')).1
  have hFpT : TopNormal ⟨Fpt, .snoc Up qp, Lp⟩ := TopNormal.of_const hDT
  have hDW := fibreWitness_pull ⟨Fpt, .snoc Up qp, Lp⟩ (toPoint arrowPoset.{u})
    (fun x _ => Bundle.fibreWitness_of_isNormal hFpT _ x)
  have hc : (STower.snoc (U.pull (arrowMap (σ.monotone hd')))
      (q.pullback (STower.pullMap U (arrowMap (σ.monotone hd'))))).IsCoarsening
      (STower.snoc (Up.pull (toPoint arrowPoset.{u}))
        (qp.pullback (STower.pullMap Up (toPoint arrowPoset.{u})))) (R.map.comp i).toFun :=
    (R.map.comp i).isCoarsening
  obtain ⟨a, c₁, ha, hc₁, -, -, hf⟩ := hc.factor
  have hc₁L : c₁.IsLabelled (q.pullLabel (STower.pullMap U (arrowMap (σ.monotone hd'))) L)
      ((qp.pullback (STower.pullMap Up (toPoint arrowPoset.{u}))).pullLabel a
        (qp.pullLabel (STower.pullMap Up (toPoint arrowPoset.{u})) Lp)) := by
    refine Bundle.isLabelled_pullLabel_iff.2 ?_
    rw [← hf]
    exact (R.map.comp i).label
  have hNa := Bundle.IsNormal.pullback (fun _ _ h => ha.exists_le_of_le_map h) hDT
  have hret := (Bundle.Hom.isNormalising_iff_retFam_eq_closure ⟨hc₁, hc₁L⟩).1
    (Bundle.Hom.isNormalising_of_isNormal ⟨hc₁, hc₁L⟩ hNa)
  let sx : {f : Bundle.PullTotal q (STower.pullMap U (arrowMap (σ.monotone hd'))) //
      (q.pullback (STower.pullMap U (arrowMap (σ.monotone hd')))).proj f = xl} :=
    ⟨⟨(xl, s.1), hxl.trans s.2.symm⟩, rfl⟩
  have hsx : sx ∈ c₁.retFam xl := by
    rw [hret]
    exact ⟨yl, ⟨⟨(yl, s₀.1), s₀.2.symm⟩, rfl⟩, h0.1, (Bundle.mem_nonTriv_pullback _ _).2 h0,
      ⟨hyl, hle⟩⟩
  have hd := (OneTrussStr.Hom.dim_map_eq_zero_iff (hc₁ xl).1).2 hsx
  obtain ⟨wD, d₀, hwDp, hd₀N, hd₀le⟩ := hDW (a xl) _ hd
  have hwD : wD ≤ a xl := (d₀.2.symm.trans_le ((qp.pullback _).proj.monotone hd₀le)).trans_eq
    (Bundle.pullFibreIso a _ xl ((c₁.fib xl).toFun sx)).2
  obtain ⟨w, hw, rfl⟩ := ha.exists_le_of_le_map hwD
  have hwp : (U.pull (arrowMap (σ.monotone hd'))).proj w =
      (U.pull (arrowMap (σ.monotone hd'))).proj xl := by
    rw [← ha.proj_apply w, ← ha.proj_apply xl]
    exact hwDp
  have he₀ : (⟨(w, d₀.1), d₀.2.symm⟩ : Bundle.PullTotal _ a) ≤ c₁.toFun sx.1 :=
    ⟨le_of_le_of_eq hw (c₁.proj_toFun sx.1).symm, hd₀le⟩
  obtain ⟨s₁, hs₁, hs₁e⟩ := Bundle.Hom.exists_le_of_le_map hc₁ he₀
  have hs₁w : (q.pullback (STower.pullMap U (arrowMap (σ.monotone hd')))).proj s₁ = w :=
    (c₁.proj_toFun s₁).symm.trans (congrArg (fun z : Bundle.PullTotal _ a => z.1.1) hs₁e)
  have hs₁N : (⟨s₁, hs₁w⟩ : {f // _ = w}) ∈ (q.pullback _).nonTriv (q.pullLabel _ L) w := by
    refine Bundle.Hom.mem_nonTriv_of_map ⟨hc₁, hc₁L⟩ ((Bundle.mem_nonTriv_pullback a _).2 ?_)
    have : Bundle.pullFibreIso a _ w (c₁.fibreMap w ⟨s₁, hs₁w⟩) = d₀ :=
      Subtype.ext (congrArg (fun z => z.1.2) hs₁e)
    rw [this]
    exact hd₀N
  refine ⟨STower.pullMap U _ w, Bundle.pullFibreIso _ q w ⟨s₁, hs₁w⟩, ?_,
    (Bundle.mem_nonTriv_pullback _ _).1 hs₁N, hs₁.2⟩
  change U.proj (STower.pullMap U _ w) = U.proj x
  rw [STower.proj_pullMap, hwp, ← STower.proj_pullMap, hxl]

/-- **Local triviality descends to the lower tower**: if `A` and its pullback along an arrow are
top-normal and `A` is locally trivial on the arrow, so is `A.lowerSk` (Wei, the classified step of
`normal_pull_of_locallyTrivial`). -/
theorem LocallyTrivial.lowerSk {A : LSTower E (k + 1) C} (hA : A.TopNormal) {x y : E}
    {h : x ≤ y} (hV : (A.pull (arrowMap h)).TopNormal) (ht : A.LocallyTrivial h) :
    A.lowerSk.LocallyTrivial h := by
  obtain ⟨R, hR, Fp, i, -⟩ := ht
  have hR' : IsTop (⟨_, R.map.comp i⟩ : Out _) := fun Q => (hR Q).trans ⟨i, rfl⟩
  have hDT : (Fp.const arrowPoset.{u}).TopNormal :=
    ((isNormal_iff_blocks _).1 (isNormal_tgt_of_isTop hR')).1
  obtain ⟨R'', hR'', he⟩ := exists_lowerOut _ hDT hR'
  unfold LocallyTrivial
  rw [← lowerSk_pull A _ hA hV]
  refine ⟨R'', hR'', ?_⟩
  rw [he]
  change (Fp.pull (toPoint arrowPoset.{u})).lowerSk.IsConst
  rw [lowerSk_pull Fp _ (TopNormal.of_const hDT) hDT]
  exact isConst_const _ _

/-- The universe-restricted form of `isNormal_pull_of_locallyTrivial`, by induction on the
height: the labels of the lower tower live in the strict skeleton. -/
theorem isNormal_pull_aux : ∀ {k : ℕ} {C : Type (max (u + 1) w)} [Category.{max (u + 1) w} C]
    {E E' : PartOrd.{u}} (A : LSTower E k C) {σ : E' →o E}, IsLowerOpen σ → A.IsNormal →
    (∀ {a b : E'} (h : a ≤ b), A.LocallyTrivial (σ.monotone h)) →
    ∀ {E'' : PartOrd.{u}} (G : E'' →o E'), (A.pull (σ.comp G)).IsNormal
  | 0, _, _, _, _, _, _, _, _, _, _, _ => isTop_refl_zero _
  | k + 1, C, _, E, E', A, σ, hσ, hA, ht, E'', G => by
    have hb := (isNormal_iff_blocks A).1 hA
    have hW := fibreWitness_of_locallyTrivial A hb.1 hσ ht
    have hTG : ∀ {E'' : PartOrd.{u}} (G : E'' →o E'), (A.pull (σ.comp G)).TopNormal :=
      fun G => Bundle.isNormal_of_fibreWitness (fibreWitness_pull A (σ.comp G)
        (fun x ⟨z, hz⟩ => hW x ⟨G z, hz⟩))
    have htL : ∀ {a b : E'} (h : a ≤ b), A.lowerSk.LocallyTrivial (σ.monotone h) := fun h =>
      LocallyTrivial.lowerSk (h := σ.monotone h) hb.1 (by rw [arrowMap_comp σ h]; exact hTG _)
        (ht h)
    have := isNormal_pull_aux A.lowerSk hσ hb.2 htL G
    rw [← lowerSk_pull A _ hb.1 (hTG G)] at this
    exact (isNormal_iff_blocks _).2 ⟨hTG G, this⟩

/-! ### Moving the labels to a large universe -/

section Small

variable {B : PartOrd.{u}} {n : ℕ}

/-- The labels moved into `AsSmall C`. -/
def toSmall (A : LSTower B n C) : LSTower B n (AsSmall.{u + 1} C) :=
  ⟨A.top, A.tower, A.label ⋙ AsSmall.up⟩

/-- The labels moved out of `AsSmall C`. -/
def ofSmall (A : LSTower B n (AsSmall.{u + 1} C)) : LSTower B n C :=
  ⟨A.top, A.tower, A.label ⋙ AsSmall.down⟩

/-- A coarsening with the labels moved into `AsSmall C`. -/
def Coarsening.toSmall {A D : LSTower B n C} (c : Coarsening A D) :
    Coarsening A.toSmall D.toSmall :=
  ⟨c.toFun, c.isCoarsening, by
    change c.toFun.monotone.functor ⋙ D.label ⋙ AsSmall.up = A.label ⋙ AsSmall.up
    rw [← Functor.assoc, c.label]⟩

/-- A coarsening with the labels moved out of `AsSmall C`. -/
def Coarsening.ofSmall {A D : LSTower B n (AsSmall.{u + 1} C)} (c : Coarsening A D) :
    Coarsening A.ofSmall D.ofSmall :=
  ⟨c.toFun, c.isCoarsening, by
    change c.toFun.monotone.functor ⋙ D.label ⋙ AsSmall.down = A.label ⋙ AsSmall.down
    rw [← Functor.assoc, c.label]⟩

lemma IsTop.toSmall {A : LSTower B n C} {R : Out A} (h : IsTop R) :
    IsTop (⟨R.tgt.toSmall, R.map.toSmall⟩ : Out A.toSmall) := fun Q => by
  obtain ⟨g, hg⟩ := h ⟨Q.tgt.ofSmall, Q.map.ofSmall⟩
  exact ⟨g.toSmall, Coarsening.ext fun e => congrArg (fun c : Coarsening A R.tgt => c.toFun e) hg⟩

lemma IsTop.ofSmall {A : LSTower B n (AsSmall.{u + 1} C)} {R : Out A} (h : IsTop R) :
    IsTop (⟨R.tgt.ofSmall, R.map.ofSmall⟩ : Out A.ofSmall) := fun Q => by
  obtain ⟨g, hg⟩ := h ⟨Q.tgt.toSmall, Q.map.toSmall⟩
  exact ⟨g.ofSmall, Coarsening.ext fun e => congrArg (fun c : Coarsening A R.tgt => c.toFun e) hg⟩

lemma isNormal_toSmall_iff {A : LSTower B n C} : A.toSmall.IsNormal ↔ A.IsNormal :=
  ⟨fun h => IsTop.ofSmall h, fun h => IsTop.toSmall h⟩

lemma IsConst.toSmall {A : LSTower B n C} (h : A.IsConst) : A.toSmall.IsConst := by
  obtain ⟨F, c, d, hcd, hdc⟩ := h
  refine ⟨F.toSmall, c.toSmall, d.toSmall, Coarsening.ext fun e => ?_, Coarsening.ext fun e => ?_⟩
  · exact congrArg (fun c : Coarsening A A => c.toFun e) hcd
  · exact congrArg (fun c : Coarsening (F.const B) (F.const B) => c.toFun e) hdc

lemma LocallyTrivial.toSmall {A : LSTower B n C} {x y : B} {h : x ≤ y} (ht : A.LocallyTrivial h) :
    A.toSmall.LocallyTrivial h := by
  obtain ⟨R, hR, hc⟩ := ht
  exact ⟨_, IsTop.toSmall hR, hc.toSmall⟩

end Small

/-! ### Normal pullbacks of locally trivial families -/

/-- **Pullbacks of locally trivial normal families are normal** (Wei
`normal_pull_of_locallyTrivial`, there for `σ = id`).  If `A` is normal and locally trivial on
every arrow in the image of an open map `σ`, then its pullback along `σ ∘ G` is normal for every
monotone `G`. -/
theorem isNormal_pull_of_locallyTrivial {E'' : PartOrd.{u}} {A : LSTower E k C} {σ : E' →o E}
    (hσ : IsLowerOpen σ) (hA : A.IsNormal)
    (ht : ∀ {a b : E'} (h : a ≤ b), A.LocallyTrivial (σ.monotone h)) (G : E'' →o E') :
    (A.pull (σ.comp G)).IsNormal :=
  isNormal_toSmall_iff.1 (isNormal_pull_aux.{u, max u₁ v₁} A.toSmall hσ
    (isNormal_toSmall_iff.2 hA) (fun h => LocallyTrivial.toSmall (ht h)) G)

/-- **On a normal family that is locally trivial everywhere, local triviality is local raw
triviality** (Wei `locallyRawTrivial_of_normal_of_locallyTrivial`). -/
theorem locallyRawTrivial_of_isNormal {A : LSTower E k C} (hA : A.IsNormal)
    (ht : ∀ {a b : E} (h : a ≤ b), A.LocallyTrivial h) {a b : E} (h : a ≤ b) :
    A.LocallyRawTrivial h :=
  (locallyTrivial_iff_locallyRawTrivial_of_isNormal
    (isNormal_pull_of_locallyTrivial (σ := OrderHom.id) (fun _ x hx => ⟨x, hx, rfl⟩) hA ht
      (arrowMap h))).1 (ht h)

/-! ### Lemma 4.15 -/

section Globular

variable {B : PartOrd.{u}} {n : ℕ}

/-- **Lemma 4.15 at a level** (Wei `boundaryRawAt_of_normal_boundaryAt`): at level `n + 1` of a
normal tower, boundary globularity implies boundary raw globularity.  The upper part is normal,
the end section is open, and the upper part is locally trivial on its arrows; so its pullbacks
along these arrows are normal, and there local triviality is local raw triviality. -/
theorem boundaryRawAt_of_boundaryAt {A : LSTower B (n + 1 + k) C} (hA : A.tower.IsFibOpen)
    (hn : A.IsNormal) (hb : BoundaryAt n k A hA) : BoundaryRawAt n k A hA := by
  intro e a b h
  have := isNormal_pull_of_locallyTrivial (STower.isLowerOpen_sideSec e n k A.tower hA)
    (hn.upperPart (k := k)) (fun h => hb e h) (arrowMap h)
  rw [← arrowMap_comp] at this
  exact (locallyTrivial_iff_locallyRawTrivial_of_isNormal this).1 (hb e h)

/-- **Lemma 4.15** (Wei `boundaryRawGlobular_of_normal_boundaryGlobular`): a normal boundary
globular tower is boundary raw globular. -/
theorem boundaryRawGlobular_of_boundaryGlobular {N : ℕ} {A : LSTower B N C}
    (hA : A.tower.IsFibOpen) (hn : A.IsNormal) (hb : A.BoundaryGlobular hA) :
    A.BoundaryRawGlobular hA := fun n k h =>
  boundaryRawAt_of_boundaryAt _ (by subst h; exact hn) (hb n k h)

end Globular

end LSTower

end FCT.Truss
