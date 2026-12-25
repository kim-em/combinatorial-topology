module

public import FCT.ManifoldDiagram.CompletionBrace

/-!
# Lifting brace coarsenings to completed braces

This is the local step of MD Obs. 2.2.24 (2) (arXiv:2208.13758): the cubical compactification
of an open combinatorial manifold diagram is compact.  Let `A` be a fibrewise-open labelled tower
and `z` a cell of its completion `Ā`, with `x = retr z`.  A coarsening of the local brace
`A^{≤ x}` onto another fibrewise-open tower `T'` lifts to an end-preserving coarsening ladder
from the completed brace `Ā^{≤ z}` onto a completed brace `T̄'^{≤ z'}`, compatible with the
retractions.

* `Bundle.IsHalfOpen.mapOver`: half-open bundles of the same type map onto each other over any
  base map, and these maps are end-preserving coarsenings.  This handles a new end level
  (`Bundle.liftLft`, `Bundle.liftRgt`).
* `Bundle.liftOld`: at an old level the brace coarsening is pulled back along the retraction.
* `STower.exists_isEPCOver_completion_localBraceOver`: the lift, by induction on the height.
* `LSTower.exists_isCompactCombConicalAt_completion_of_lift`: if the local brace `A^{≤ x}`
  coarsens onto a tower `A'` labelled by the components of `A^{≤ x}`, then compact conicality of
  `Ā'` at the lifted cell implies compact conicality of `Ā` at `z`.

This avoids the mismatch between the snoc-built completion and the cons-built corner cones
`U.cornerShift k σ`.  The target `A'` is a tower over the same base, so its completion can be
handled by the cons-side results of `CompletionCons`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

open OneTrussStr OneTrussStr.Cpl

universe u u₁ v₁

namespace Bundle

variable {E F C : Type u} [PartialOrder E] [PartialOrder F] [PartialOrder C] {p : Bundle E F}
  {r : C →o E} {E' F' C' : Type u} [PartialOrder E'] [PartialOrder F'] [PartialOrder C']
  {p' : Bundle E' F'} {r' : C' →o E'}

/-! ### Maps of half-open bundles -/

namespace IsHalfOpen

variable {B B' H H' : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder H]
  [PartialOrder H'] {d : Fin 2} {q : Bundle B H} {q' : Bundle B' H'}

/-- The element of a half-open bundle over `x` of dimension `δ` (over any base). -/
def pt' (hq : q.IsHalfOpen d) (x : B) (δ : Fin 2) : H := (hq.exists_dim x δ).choose

lemma proj_pt' (hq : q.IsHalfOpen d) (x : B) (δ : Fin 2) : q.proj (hq.pt' x δ) = x :=
  (hq.exists_dim x δ).choose_spec.1

lemma dim_pt' (hq : q.IsHalfOpen d) (x : B) (δ : Fin 2) : q.dim (hq.pt' x δ) = δ :=
  (hq.exists_dim x δ).choose_spec.2

/-- **Half-open bundles of the same type map to each other over any base map**, keeping
dimensions. -/
def mapOver (hq : q.IsHalfOpen d) (hq' : q'.IsHalfOpen d) (Φ : B →o B') : HomOver q q' Φ where
  toFun := ⟨fun e => hq'.pt' (Φ (q.proj e)) (q.dim e), fun e e' h => by
    obtain ⟨h1, h2⟩ := hq.le_iff.1 h
    refine hq'.le_iff.2 ⟨?_, ?_⟩
    · rw [proj_pt', proj_pt']; exact Φ.monotone h1
    · rw [dim_pt', dim_pt']; exact h2⟩
  proj_toFun e := hq'.proj_pt' _ _
  frame_mono x a b h := by
    rw [hq'.fLE_iff]
    change q'.dim (hq'.pt' _ _) = q'.dim (hq'.pt' _ _) ∨ q'.dim (hq'.pt' _ _) = d
    rw [dim_pt', dim_pt']
    exact (hq.fLE_iff a b).1 h

lemma mapOver_apply (hq : q.IsHalfOpen d) (hq' : q'.IsHalfOpen d) (Φ : B →o B') (e : H) :
    (mapOver hq hq' Φ).toFun e = hq'.pt' (Φ (q.proj e)) (q.dim e) := rfl

lemma dim_mapOver (hq : q.IsHalfOpen d) (hq' : q'.IsHalfOpen d) (Φ : B →o B') (e : H) :
    q'.dim ((mapOver hq hq' Φ).toFun e) = q.dim e := hq'.dim_pt' _ _

theorem isCoarsening_mapOver (hq : q.IsHalfOpen d) (hq' : q'.IsHalfOpen d) (Φ : B →o B') :
    (mapOver hq hq' Φ).IsCoarsening := by
  refine (HomOver.isCoarsening_iff' _).2 ⟨fun e he => (dim_mapOver hq hq' Φ e).trans he,
    fun x y hy => ?_⟩
  obtain ⟨e, hex, hed⟩ := hq.exists_dim x (q'.dim y)
  refine ⟨e, hex, hq'.eq_of_dim ?_ ?_⟩
  · rw [(mapOver hq hq' Φ).proj_toFun, hex, hy]
  · rw [dim_mapOver, hed]

theorem isEndPres_mapOver (hq : q.IsHalfOpen d) (hq' : q'.IsHalfOpen d) (Φ : B →o B') :
    (mapOver hq hq' Φ).IsEndPres := fun x a ha => by
  rw [← dim_val]
  change q'.dim ((mapOver hq hq' Φ).toFun a.1) = 0
  rw [dim_mapOver, dim_val]
  exact ha.2

end IsHalfOpen

/-! ### Old levels -/

section Old

variable (g : PullTotal p r) {m : Set.Iic (p.proj g.1.2) →o E'}
  (c : HomOver (p.restrict g.1.2) p' m) {z₀' : C'} (Φ : Set.Iic g.1.1 →o Set.Iic z₀')
  (hΦ : ∀ w, r' (Φ w).1 = m (r.restrictIic g.1.1 (p.proj g.1.2) g.2.le w))
  (hz : r' z₀' = m ⟨p.proj g.1.2, le_rfl⟩)

/-- The old cell of the target stage over `z₀'` given by the image of the apex. -/
def liftOldPt : PullTotal p' r' :=
  ⟨(z₀', c.toFun ⟨g.1.2, le_rfl⟩), hz.trans (c.proj_toFun ⟨g.1.2, le_rfl⟩).symm⟩

/-- The retraction of the completed brace at an old cell. -/
abbrev braceRetrOld : Set.Iic ((p.pullback r).cplIncl g) →o Set.Iic g.1.2 :=
  (p.stageRetr r).restrictIic ((p.pullback r).cplIncl g) g.1.2 le_rfl

include hΦ in
lemma liftOld_valid (w : Set.Iic ((p.pullback r).cplIncl g)) :
    r' (Φ ⟨w.1.1.1, w.2.1⟩).1 = p'.proj (c.toFun (braceRetrOld g w)) := by
  rw [hΦ, c.proj_toFun]
  congr 1
  exact Subtype.ext (p.proj_stageRetr w.1).symm

/-- The lifted map on an old level. -/
def liftOldFun :
    Set.Iic ((p.pullback r).cplIncl g) →o Set.Iic ((p'.pullback r').cplIncl (liftOldPt g c hz)) where
  toFun w := ⟨(p'.pullback r').cplIncl ⟨((Φ ⟨w.1.1.1, w.2.1⟩).1, c.toFun (braceRetrOld g w)),
      liftOld_valid g c Φ hΦ w⟩,
    (p'.pullback r').cplIncl.monotone ⟨(Φ _).2, c.toFun.monotone (braceRetrOld g w).2⟩⟩
  monotone' w₁ w₂ h := (p'.pullback r').cplIncl.monotone
    ⟨Φ.monotone (show (⟨w₁.1.1.1, w₁.2.1⟩ : Set.Iic g.1.1) ≤ ⟨w₂.1.1.1, w₂.2.1⟩ from h.1),
      c.toFun.monotone ((braceRetrOld g).monotone h)⟩

/-- **The lifted map on an old level**, over `Φ`: an old cell `(y, e)` below `g` goes to
`(Φ y, c e)`. -/
def liftOld : HomOver ((p.stage r).restrict ((p.pullback r).cplIncl g))
    ((p'.stage r').restrict ((p'.pullback r').cplIncl (liftOldPt g c hz))) Φ where
  toFun := liftOldFun g c Φ hΦ hz
  proj_toFun _ := Subtype.ext rfl
  frame_mono y s t h := by
    have h₁ := (stageRetrBrace p r ((p.pullback r).cplIncl g) (x := g.1.2) rfl).frame_mono y h
    have h₂ := c.frame_mono _ h₁
    obtain ⟨s, rfl⟩ := s
    obtain ⟨t, ht⟩ := t
    refine (cpl_fLE_cplIncl (p'.pullback r')
      (a := ⟨((Φ ⟨s.1.1.1, s.2.1⟩).1, c.toFun (braceRetrOld g s)), liftOld_valid g c Φ hΦ s⟩)
      (b := ⟨((Φ ⟨t.1.1.1, t.2.1⟩).1, c.toFun (braceRetrOld g t)), liftOld_valid g c Φ hΦ t⟩)
      rfl (congrArg (fun w => (Φ w).1) ht)).2 ?_
    exact (fibre_fLE_congr p' (hΦ _).symm _ _).1 h₂

@[simp] lemma liftOld_toFun_val (w : Set.Iic ((p.pullback r).cplIncl g)) :
    ((liftOld g c Φ hΦ hz).toFun w).1 = (p'.pullback r').cplIncl
      ⟨((Φ ⟨w.1.1.1, w.2.1⟩).1, c.toFun (braceRetrOld g w)), liftOld_valid g c Φ hΦ w⟩ := rfl

/-- **The lifted map commutes with the retractions** on an old level. -/
lemma stageRetr_liftOld (w : Set.Iic ((p.pullback r).cplIncl g)) :
    p'.stageRetr r' ((liftOld g c Φ hΦ hz).toFun w).1 = c.toFun (braceRetrOld g w) := rfl

/-- The fibres of the completed brace at an old cell have no singular ends: they are the columns
of the local brace below, which are open. -/
lemma singEnds_brace_old (hO : ∀ x, (p.fibre x).IsOpen)
    (y : Set.Iic ((p.stage r).proj ((p.pullback r).cplIncl g)))
    (a : {a : Set.Iic ((p.pullback r).cplIncl g) //
      ((p.stage r).restrict ((p.pullback r).cplIncl g)).proj a = y}) :
    a ∉ (((p.stage r).restrict ((p.pullback r).cplIncl g)).fibre y).SingEnds := by
  rintro ⟨hend, hdim⟩
  set R := stageRetrBrace p r ((p.pullback r).cplIncl g) (x := g.1.2) rfl
  have hR := isCoarsening_stageRetrBrace hO ((p.pullback r).cplIncl g) (x := g.1.2) rfl
  have hLO := p.restrict_fibre_isOpen g.1.2
    (r.restrictIic g.1.1 (p.proj g.1.2) g.2.le y) (hO _)
  obtain ⟨g₁, hg₁⟩ := exists_cplIncl_of_le hO a.1.2
  have hd : ((p.restrict g.1.2).fibre _).dim ((R.fib y).toFun a) = 0 := by
    refine (dim_eq_fibre _ _).trans ?_
    have hdim' : (p.stage r).dim a.1.1 = 0 := (dim_eq_fibre _ a).symm.trans hdim
    change p.dim (p.stageRetr r a.1.1) = 0
    rw [← hg₁, stage_dim_cplIncl] at hdim'
    rw [← hg₁]
    exact hdim'
  have hsurj := ((hR y).2)
  rcases hend with h | h
  · have hmin : ∀ t, ((p.restrict g.1.2).fibre _).FLE ((R.fib y).toFun a) t := fun t => by
      obtain ⟨s, rfl⟩ := hsurj t
      exact R.frame_mono y (h s)
    have h1 := (lOpen_iff_dim_fmin _).1 ((isOpen_iff _).1 hLO).1
    have h2 : ((p.restrict g.1.2).fibre _).dim ((R.fib y).toFun a) = 1 := by
      rw [eq_fmin hmin]; exact h1
    rw [hd] at h2
    exact absurd h2 (by decide)
  · have hmax : ∀ t, ((p.restrict g.1.2).fibre _).FLE t ((R.fib y).toFun a) := fun t => by
      obtain ⟨s, rfl⟩ := hsurj t
      exact R.frame_mono y (h s)
    have h1 := (rOpen_iff_dim_fmax _).1 ((isOpen_iff _).1 hLO).2
    have h2 : ((p.restrict g.1.2).fibre _).dim ((R.fib y).toFun a) = 1 := by
      rw [eq_fmax hmax]; exact h1
    rw [hd] at h2
    exact absurd h2 (by decide)

/-- **The lifted map on an old level is endpoint-preserving.** -/
theorem isEndPres_liftOld (hO : ∀ x, (p.fibre x).IsOpen) : (liftOld g c Φ hΦ hz).IsEndPres :=
  fun y a ha => absurd ha (singEnds_brace_old g hO y a)

/-- **The lifted map on an old level is a coarsening.** -/
theorem isCoarsening_liftOld (hO : ∀ x, (p.fibre x).IsOpen) (hO' : ∀ x, (p'.fibre x).IsOpen)
    (hc : c.IsCoarsening) : (liftOld g c Φ hΦ hz).IsCoarsening := by
  have hc' := (HomOver.isCoarsening_iff' c).1 hc
  refine (HomOver.isCoarsening_iff' _).2 ⟨fun w hw => ?_, fun y y' hy' => ?_⟩
  · have h₁ : (p.restrict g.1.2).dim (braceRetrOld g w) = 1 := by
      rw [restrict_dim]
      exact dim_stageRetr hw
    exact (stage_dim_cplIncl (p := p') r'
      ⟨((Φ ⟨w.1.1.1, w.2.1⟩).1, c.toFun (braceRetrOld g w)), liftOld_valid g c Φ hΦ w⟩).trans
        (hc'.1 _ h₁)
  · obtain ⟨g₂, hg₂⟩ := exists_cplIncl_of_le hO' y'.2
    have hpy : (p'.pullback r').proj g₂ = (Φ y).1 :=
      (congrArg (fun w : (p'.pullback r').CplTot => w.1.1) hg₂).trans (congrArg Subtype.val hy')
    have hm : p'.proj g₂.1.2 = m (r.restrictIic g.1.1 (p.proj g.1.2) g.2.le y) :=
      g₂.2.symm.trans ((congrArg r' hpy).trans (hΦ y))
    obtain ⟨a, ha, hca⟩ := hc'.2 _ g₂.1.2 hm
    have hav : r y.1 = p.proj a.1 := by
      have := congrArg Subtype.val ha
      exact this.symm
    let g₃ : PullTotal p r := ⟨(y.1, a.1), hav⟩
    have hle : (p.pullback r).cplIncl g₃ ≤ (p.pullback r).cplIncl g :=
      cplIncl_le_of_le_stageRetr hO y.2 a.2
    refine ⟨⟨_, hle⟩, rfl, Subtype.ext ?_⟩
    rw [liftOld_toFun_val, ← hg₂]
    congr 1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact hpy.symm
    · exact hca

end Old

/-- Pullbacks of bundles with open fibres need both new ends everywhere. -/
lemma cplValid_lft_of_isOpen {q : Bundle E' F'} (hq : ∀ x, (q.fibre x).IsOpen) (r' : C' →o E')
    (z : C') : (q.pullback r').CplValid z .lft :=
  ((isOpen_iff _).1 ((isOpen_ofOrderIso _).2 (hq (r' z)))).1

lemma cplValid_rgt_of_isOpen {q : Bundle E' F'} (hq : ∀ x, (q.fibre x).IsOpen) (r' : C' →o E')
    (z : C') : (q.pullback r').CplValid z .rgt :=
  ((isOpen_iff _).1 ((isOpen_ofOrderIso _).2 (hq (r' z)))).2

/-! ### New left ends -/

section Lft

variable (hO : ∀ x, (p.fibre x).IsOpen) {z₀ : C} (hv : (p.pullback r).CplValid z₀ .lft)

include hO in
/-- Below a new left end every cell retracts to a frame-first element. -/
lemma isFirst_stageRetr_of_le_lft {w : (p.pullback r).CplTot}
    (hw : w ≤ (p.pullback r).mkCpl z₀ .lft hv) : p.IsFirst (p.stageRetr r w) := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  obtain ⟨-, h | ⟨f, hf, hf'⟩⟩ := (le_lft_iff hO' hv w).1 hw
  · exact stageRetr_isFirst r h
  · rw [stageRetr_old r hf]
    exact (pullback_isFirst_iff f).1 hf'

include hO in
/-- **At a new left end the columns of the local brace below are single points**: over the
image of every base cell, the only cell below the retraction is the frame-first one. -/
lemma brace_col_subsingleton_lft (y : Set.Iic z₀)
    (a a' : Set.Iic (p.stageRetr r ((p.pullback r).mkCpl z₀ .lft hv)))
    (ha : (p.restrict _).proj a = r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .lft hv) rfl) y)
    (ha' : (p.restrict _).proj a' = r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .lft hv) rfl) y) :
    a = a' := by
  set R := stageRetrBrace p r ((p.pullback r).mkCpl z₀ .lft hv) rfl
  have hR := isCoarsening_stageRetrBrace hO ((p.pullback r).mkCpl z₀ .lft hv) rfl
  obtain ⟨w, hw⟩ := (hR y).2 ⟨a, ha⟩
  obtain ⟨w', hw'⟩ := (hR y).2 ⟨a', ha'⟩
  have e : (R.toFun w.1).1 = a.1 := congrArg (fun t => t.1.1) hw
  have e' : (R.toFun w'.1).1 = a'.1 := congrArg (fun t => t.1.1) hw'
  have h₁ := isFirst_stageRetr_of_le_lft hO hv w.1.2
  have h₂ := isFirst_stageRetr_of_le_lft hO hv w'.1.2
  refine Subtype.ext ?_
  rw [← e, ← e']
  refine isFirst_unique hO ?_ h₁ h₂
  change p.proj (p.stageRetr r w.1.1) = p.proj (p.stageRetr r w'.1.1)
  rw [proj_stageRetr, proj_stageRetr]
  exact congrArg (fun t => r t.1) (w.2.trans w'.2.symm)

variable {m : Set.Iic (p.proj (p.stageRetr r ((p.pullback r).mkCpl z₀ .lft hv))) →o E'}
  (c : HomOver (p.restrict _) p' m) (hO' : ∀ x, (p'.fibre x).IsOpen) {z₀' : C'}
  (Φ : Set.Iic z₀ →o Set.Iic z₀')


/-- **The lifted map at a new left end**: both local braces are half-open, so map them to each
other over `Φ` keeping dimensions. -/
def liftLft : HomOver ((p.stage r).restrict ((p.pullback r).mkCpl z₀ .lft hv))
    ((p'.stage r').restrict ((p'.pullback r').mkCpl z₀' .lft (cplValid_lft_of_isOpen hO' r' z₀'))) Φ :=
  IsHalfOpen.mapOver (isHalfOpen_stage_restrict_lft hO hv)
    (isHalfOpen_stage_restrict_lft hO' (cplValid_lft_of_isOpen hO' r' z₀')) Φ

theorem isCoarsening_liftLft : (liftLft (r' := r') hO hv hO' Φ).IsCoarsening :=
  IsHalfOpen.isCoarsening_mapOver _ _ _

theorem isEndPres_liftLft : (liftLft (r' := r') hO hv hO' Φ).IsEndPres :=
  IsHalfOpen.isEndPres_mapOver _ _ _

variable {c} in
include hO in
/-- The columns of the target over the image of a base cell are single points. -/
lemma eq_of_proj_eq_lft (hc : c.IsCoarsening) (y : Set.Iic z₀) {e₁ e₂ : F'}
    (h₁ : p'.proj e₁ = m (r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .lft hv) rfl) y))
    (h₂ : p'.proj e₂ = m (r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .lft hv) rfl) y)) :
    e₁ = e₂ := by
  have hc' := ((HomOver.isCoarsening_iff' c).1 hc).2
  obtain ⟨a, ha, rfl⟩ := hc' _ e₁ h₁
  obtain ⟨a', ha', rfl⟩ := hc' _ e₂ h₂
  rw [brace_col_subsingleton_lft hO hv y a a' ha ha']

variable {c} in
/-- **The lifted map at a new left end commutes with the retractions.** -/
lemma stageRetr_liftLft (hc : c.IsCoarsening)
    (hΦ : ∀ w, r' (Φ w).1 = m (r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .lft hv) rfl) w))
    (w : Set.Iic ((p.pullback r).mkCpl z₀ .lft hv)) :
    p'.stageRetr r' ((liftLft (r' := r') hO hv hO' Φ).toFun w).1 =
      c.toFun ((p.stageRetr r).restrictIic _ _ le_rfl w) := by
  refine eq_of_proj_eq_lft hO hv hc ⟨w.1.1.1, w.2.1⟩ ?_ ?_
  · rw [proj_stageRetr, ← hΦ]
    exact congrArg (fun t => r' t.1) ((liftLft (r' := r') hO hv hO' Φ).proj_toFun w)
  · rw [c.proj_toFun]
    exact congrArg m (Subtype.ext (p.proj_stageRetr w.1))

variable {c} in
include hO in
/-- **The new left end of the target retracts to the image of the apex.** -/
lemma stageRetr_lft' (hc : c.IsCoarsening)
    (hz : r' z₀' = m ⟨p.proj (p.stageRetr r ((p.pullback r).mkCpl z₀ .lft hv)), le_rfl⟩) :
    p'.stageRetr r' ((p'.pullback r').mkCpl z₀' .lft (cplValid_lft_of_isOpen hO' r' z₀')) =
      c.toFun ⟨_, le_rfl⟩ := by
  refine eq_of_proj_eq_lft hO hv hc ⟨z₀, le_rfl⟩ ?_ ?_
  · rw [proj_stageRetr]
    exact hz.trans (congrArg m (Subtype.ext (p.proj_stageRetr _)))
  · rw [c.proj_toFun]
    exact congrArg m (Subtype.ext (p.proj_stageRetr _))

end Lft

/-! ### New right ends -/

section Rgt

variable (hO : ∀ x, (p.fibre x).IsOpen) {z₀ : C} (hv : (p.pullback r).CplValid z₀ .rgt)

include hO in
/-- Below a new right end every cell retracts to a frame-last element. -/
lemma isLast_stageRetr_of_le_rgt {w : (p.pullback r).CplTot}
    (hw : w ≤ (p.pullback r).mkCpl z₀ .rgt hv) : p.IsLast (p.stageRetr r w) := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  obtain ⟨-, h | ⟨f, hf, hf'⟩⟩ := (le_rgt_iff hO' hv w).1 hw
  · exact stageRetr_isLast r h
  · rw [stageRetr_old r hf]
    exact (pullback_isLast_iff f).1 hf'

include hO in
/-- **At a new right end the columns of the local brace below are single points**: over the
image of every base cell, the only cell below the retraction is the frame-last one. -/
lemma brace_col_subsingleton_rgt (y : Set.Iic z₀)
    (a a' : Set.Iic (p.stageRetr r ((p.pullback r).mkCpl z₀ .rgt hv)))
    (ha : (p.restrict _).proj a = r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .rgt hv) rfl) y)
    (ha' : (p.restrict _).proj a' = r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .rgt hv) rfl) y) :
    a = a' := by
  set R := stageRetrBrace p r ((p.pullback r).mkCpl z₀ .rgt hv) rfl
  have hR := isCoarsening_stageRetrBrace hO ((p.pullback r).mkCpl z₀ .rgt hv) rfl
  obtain ⟨w, hw⟩ := (hR y).2 ⟨a, ha⟩
  obtain ⟨w', hw'⟩ := (hR y).2 ⟨a', ha'⟩
  have e : (R.toFun w.1).1 = a.1 := congrArg (fun t => t.1.1) hw
  have e' : (R.toFun w'.1).1 = a'.1 := congrArg (fun t => t.1.1) hw'
  have h₁ := isLast_stageRetr_of_le_rgt hO hv w.1.2
  have h₂ := isLast_stageRetr_of_le_rgt hO hv w'.1.2
  refine Subtype.ext ?_
  rw [← e, ← e']
  refine isLast_unique hO ?_ h₁ h₂
  change p.proj (p.stageRetr r w.1.1) = p.proj (p.stageRetr r w'.1.1)
  rw [proj_stageRetr, proj_stageRetr]
  exact congrArg (fun t => r t.1) (w.2.trans w'.2.symm)

variable {m : Set.Iic (p.proj (p.stageRetr r ((p.pullback r).mkCpl z₀ .rgt hv))) →o E'}
  (c : HomOver (p.restrict _) p' m) (hO' : ∀ x, (p'.fibre x).IsOpen) {z₀' : C'}
  (Φ : Set.Iic z₀ →o Set.Iic z₀')


/-- **The lifted map at a new right end**: both local braces are half-open, so map them to each
other over `Φ` keeping dimensions. -/
def liftRgt : HomOver ((p.stage r).restrict ((p.pullback r).mkCpl z₀ .rgt hv))
    ((p'.stage r').restrict ((p'.pullback r').mkCpl z₀' .rgt (cplValid_rgt_of_isOpen hO' r' z₀'))) Φ :=
  IsHalfOpen.mapOver (isHalfOpen_stage_restrict_rgt hO hv)
    (isHalfOpen_stage_restrict_rgt hO' (cplValid_rgt_of_isOpen hO' r' z₀')) Φ

theorem isCoarsening_liftRgt : (liftRgt (r' := r') hO hv hO' Φ).IsCoarsening :=
  IsHalfOpen.isCoarsening_mapOver _ _ _

theorem isEndPres_liftRgt : (liftRgt (r' := r') hO hv hO' Φ).IsEndPres :=
  IsHalfOpen.isEndPres_mapOver _ _ _

variable {c} in
include hO in
/-- The columns of the target over the image of a base cell are single points. -/
lemma eq_of_proj_eq_rgt (hc : c.IsCoarsening) (y : Set.Iic z₀) {e₁ e₂ : F'}
    (h₁ : p'.proj e₁ = m (r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .rgt hv) rfl) y))
    (h₂ : p'.proj e₂ = m (r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .rgt hv) rfl) y)) :
    e₁ = e₂ := by
  have hc' := ((HomOver.isCoarsening_iff' c).1 hc).2
  obtain ⟨a, ha, rfl⟩ := hc' _ e₁ h₁
  obtain ⟨a', ha', rfl⟩ := hc' _ e₂ h₂
  rw [brace_col_subsingleton_rgt hO hv y a a' ha ha']

variable {c} in
/-- **The lifted map at a new right end commutes with the retractions.** -/
lemma stageRetr_liftRgt (hc : c.IsCoarsening)
    (hΦ : ∀ w, r' (Φ w).1 = m (r.restrictIic z₀ _
      (stage_proj_le_of_stageRetr p r (z := (p.pullback r).mkCpl z₀ .rgt hv) rfl) w))
    (w : Set.Iic ((p.pullback r).mkCpl z₀ .rgt hv)) :
    p'.stageRetr r' ((liftRgt (r' := r') hO hv hO' Φ).toFun w).1 =
      c.toFun ((p.stageRetr r).restrictIic _ _ le_rfl w) := by
  refine eq_of_proj_eq_rgt hO hv hc ⟨w.1.1.1, w.2.1⟩ ?_ ?_
  · rw [proj_stageRetr, ← hΦ]
    exact congrArg (fun t => r' t.1) ((liftRgt (r' := r') hO hv hO' Φ).proj_toFun w)
  · rw [c.proj_toFun]
    exact congrArg m (Subtype.ext (p.proj_stageRetr w.1))

variable {c} in
include hO in
/-- **The new right end of the target retracts to the image of the apex.** -/
lemma stageRetr_rgt' (hc : c.IsCoarsening)
    (hz : r' z₀' = m ⟨p.proj (p.stageRetr r ((p.pullback r).mkCpl z₀ .rgt hv)), le_rfl⟩) :
    p'.stageRetr r' ((p'.pullback r').mkCpl z₀' .rgt (cplValid_rgt_of_isOpen hO' r' z₀')) =
      c.toFun ⟨_, le_rfl⟩ := by
  refine eq_of_proj_eq_rgt hO hv hc ⟨z₀, le_rfl⟩ ?_ ?_
  · rw [proj_stageRetr]
    exact hz.trans (congrArg m (Subtype.ext (p.proj_stageRetr _)))
  · rw [c.proj_toFun]
    exact congrArg m (Subtype.ext (p.proj_stageRetr _))

end Rgt

end Bundle

/-! ### Towers -/

/-- A monotone map on `Iic b`, corestricted to `Iic` of the image of `b`. -/
def _root_.OrderHom.toIicTop {X Y : Type*} [Preorder X] [Preorder Y] {b : X}
    (a : Set.Iic b →o Y) : Set.Iic b →o Set.Iic (a ⟨b, le_rfl⟩) :=
  ⟨fun y => ⟨a y, a.monotone (show y ≤ ⟨b, le_rfl⟩ from y.2)⟩, fun _ _ h => a.monotone h⟩

@[simp] lemma _root_.OrderHom.toIicTop_val {X Y : Type*} [Preorder X] [Preorder Y] {b : X}
    (a : Set.Iic b →o Y) (y : Set.Iic b) : (a.toIicTop y).1 = a y := rfl

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Lifting brace coarsenings to completed braces.**  Let `T`, `T'` be fibrewise-open towers,
`z` a cell of the completion of `T` and `x = retr z`.  A coarsening `f` of the local brace of `x`
onto `T'` (over a base map `a`) lifts to an endpoint-preserving coarsening of the local brace of
`z` in `T̄` onto the local brace of a cell `z'` of `T̄'` with `retr z' = f x`, commuting with the
retractions.  Level by level: at an old level the old cells `(y, e)` go to `(Φ y, f e)`; at a level
where `z` is a new end both braces are half-open (the columns of the brace of `x` there are single
points, and so are their images) and are mapped to each other keeping dimensions. -/
theorem exists_isEPCOver_completion_localBraceOver : ∀ {n : ℕ} {F F' : PartOrd.{u}}
    (T : STower B n F) (T' : STower B' n F'), T.IsFibOpen → T'.IsFibOpen →
    ∀ (z : T.completion.top) (x : F) (hx : T.completion.retr z = x) (b : B)
      (hb : T.completion.tower.proj z = b) (hbx : T.proj x = b)
      (a : PartOrd.of (Set.Iic b) →o B') (f : PartOrd.of (Set.Iic x) →o F'),
      (T.localBraceOver x b hbx).IsCoarseningOver T' a f →
      ∃ (z' : T'.completion.top) (hb' : T'.completion.tower.proj z' = a ⟨b, le_rfl⟩),
        T'.completion.retr z' = f ⟨x, le_rfl⟩ ∧
        ∃ G : PartOrd.of (Set.Iic z) →o PartOrd.of (Set.Iic z'),
          (T.completion.tower.localBraceOver z b hb).IsEPCOver
            (T'.completion.tower.localBraceOver z' _ hb') a.toIicTop G ∧
          ∀ w, T'.completion.retr (G w).1 = f (T.completion.retr.restrictIic z x hx.le w)
  | 0, _, _, base, base, _, _, z, x, hx, b, hb, hbx, a, f, h => by
    change z = x at hx
    change z = b at hb
    subst hx hb
    change f = a at h
    subst h
    exact ⟨f ⟨z, le_rfl⟩, rfl, rfl, f.toIicTop, rfl, fun _ => rfl⟩
  | _ + 1, _, _, snoc T p, snoc T' p', hT, hT', z, x, hx, b, hb, hbx, a, f, h => by
    obtain ⟨hT, hO⟩ := hT
    obtain ⟨hT', hO'⟩ := hT'
    obtain ⟨m, hm, c, hcf, hc⟩ := h
    subst hcf hx
    set r := T.completion.retr
    set r' := T'.completion.retr
    have hx₀ : r ((p.stage r).proj z) = p.proj (p.stageRetr r z) := (p.proj_stageRetr z).symm
    obtain ⟨z₀', hb₀', hr₀, Φ, hΦ, hΦr⟩ := exists_isEPCOver_completion_localBraceOver T T' hT hT'
      _ _ hx₀ b hb hbx a m hm
    obtain ⟨⟨z₀, pt⟩, hv⟩ := z
    cases pt with
    | lft =>
      refine ⟨(p'.pullback r').mkCpl z₀' .lft (Bundle.cplValid_lft_of_isOpen hO' r' z₀'), hb₀',
        Bundle.stageRetr_lft' hO hv hO' hc hr₀, _, ⟨Φ, hΦ, Bundle.liftLft (r' := r') hO hv hO' Φ,
          rfl, Bundle.isCoarsening_liftLft hO hv hO' Φ, Bundle.isEndPres_liftLft hO hv hO' Φ⟩,
        fun w => Bundle.stageRetr_liftLft hO hv hO' Φ hc hΦr w⟩
    | old g =>
      change g.1.1 = z₀ at hv
      subst hv
      refine ⟨(p'.pullback r').cplIncl (Bundle.liftOldPt g c hr₀), hb₀', rfl, _,
        ⟨Φ, hΦ, Bundle.liftOld g c Φ hΦr hr₀, rfl, Bundle.isCoarsening_liftOld g c Φ hΦr hr₀ hO hO' hc,
          Bundle.isEndPres_liftOld g c Φ hΦr hr₀ hO⟩, fun w => rfl⟩
    | rgt =>
      refine ⟨(p'.pullback r').mkCpl z₀' .rgt (Bundle.cplValid_rgt_of_isOpen hO' r' z₀'), hb₀',
        Bundle.stageRetr_rgt' hO hv hO' hc hr₀, _, ⟨Φ, hΦ, Bundle.liftRgt (r' := r') hO hv hO' Φ,
          rfl, Bundle.isCoarsening_liftRgt hO hv hO' Φ, Bundle.isEndPres_liftRgt hO hv hO' Φ⟩,
        fun w => Bundle.stageRetr_liftRgt hO hv hO' Φ hc hΦr w⟩

end STower


namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {P : Type u₁} [PartialOrder P]

/-- **Transfer of compact combinatorial conicality along a lifted brace coarsening.**  Let `A`,
`A'` be fibrewise-open towers over `B`, `z` a cell of the completion of `A`, `x = retr z`, `L` the
local brace of `x`.  If the inclusion of `Iic (proj x)` into `B` carries a coarsening `f` of `L`
onto `A'` which labels `A'` by the components of `L` (as the normal form of `L.ccs` does), then
some cell `z'` of the completion of `A'` retracts to `f x`, and `Ā` is compact combinatorially
conical at `z` if `Ā'` is at `z'`: the local brace of `z` coarsens endpoint-preservingly onto that
of `z'` (`STower.exists_isEPCOver_completion_localBraceOver`), matching the component splittings. -/
theorem exists_isCompactCombConicalAt_completion_of_lift (A : LSTower B n P) (hO : A.tower.IsFibOpen)
    (z : A.completion.top)
    (A' : LSTower B n (Comp (A.localBraceOver (A.tower.completion.retr z) _ rfl).labelHom))
    (hO' : A'.tower.IsFibOpen)
    (f : PartOrd.of (Set.Iic (A.tower.completion.retr z)) →o A'.top)
    (hf : (A.tower.localBraceOver (A.tower.completion.retr z) _ rfl).IsCoarseningOver A'.tower
      (OrderHom.iicVal _) f)
    (hl : ∀ w, A'.labelHom (f w) = Comp.mk _ w) :
    ∃ z' : A'.completion.top, A'.tower.completion.retr z' = f ⟨_, le_rfl⟩ ∧
      (A'.completion.IsCompactCombConicalAt z' → A.completion.IsCompactCombConicalAt z) := by
  have hb : A.tower.completion.tower.proj z = A.tower.proj (A.tower.completion.retr z) :=
    (A.tower.proj_completion_retr z).symm
  obtain ⟨z', hb', hr, G, hG, hGr⟩ := STower.exists_isEPCOver_completion_localBraceOver A.tower
    A'.tower hO hO' z _ rfl _ hb rfl (OrderHom.iicVal _) f hf
  let x := A.tower.completion.retr z
  let b := A.tower.proj x
  refine ⟨z', hr, fun h' => ?_⟩
  have hid : ((OrderHom.iicVal b).toIicTop : PartOrd.of (Set.Iic b) →o PartOrd.of (Set.Iic b)) =
      OrderHom.id := OrderHom.ext _ _ (funext fun _ => Subtype.ext rfl)
  have hG' : (A.tower.completion.tower.localBraceOver z b hb).IsEPCOver
      (A'.tower.completion.tower.localBraceOver z' b hb') OrderHom.id G := hid ▸ hG
  have hGE := hG'.isEPCoarsening
  let K := A.completion.localBraceOver z b hb
  let K' := A'.completion.localBraceOver z' b hb'
  let L := A.localBraceOver x b rfl
  let ρ : PartOrd.of (Set.Iic z) →o PartOrd.of (Set.Iic x) :=
    A.tower.completion.retr.restrictIic z x le_rfl
  let K₁ : LSTower (PartOrd.of (Set.Iic b)) n (Comp L.labelHom) :=
    ⟨K.top, K.tower, G.monotone.functor ⋙ K'.label⟩
  let c₁ : Coarsening K₁ K' := ⟨G, hGE.isCoarsening, rfl⟩
  have hK₁ : ∀ w, K₁.labelHom w = Comp.mk L.labelHom (ρ w) := fun w => by
    exact (congrArg A'.labelHom (hGr w)).trans (hl _)
  have hK : ∀ w, K.labelHom w = Comp.lbl L.labelHom (K₁.labelHom w) := fun w => by
    rw [hK₁]; rfl
  let e₀ : Comp K.labelHom ≃o Comp K₁.labelHom :=
    Comp.isoOf K.labelHom K₁.labelHom OrderHom.id id (fun _ => rfl)
      (fun a a' haa hl' => SameComp.of_le (.inl haa) (by
        change K₁.labelHom a = K₁.labelHom a'
        rw [hK₁, hK₁]
        refine Comp.mk_eq_mk_of_le (ρ.monotone haa) ?_
        change K.labelHom a = K.labelHom a'
        exact hl'))
      (fun a a' haa hl' => SameComp.of_le (.inl haa) (by
        change K.labelHom a = K.labelHom a'
        rw [hK, hK]
        exact congrArg _ hl'))
      (fun a => SameComp.refl a) (fun _ _ h => (Comp.mk _).monotone h)
  have he : ∀ s, (e₀.trans c₁.compIso) (Comp.mk K.labelHom s) = Comp.mk K'.labelHom (G s) :=
    fun _ => rfl
  exact (isCompactCombConicalAt_iff_over A.completion z b hb).2
    ((isCornerCone_epnf_ccs_iff (e₀.trans c₁.compIso) G hGE he).1
      ((isCompactCombConicalAt_iff_over A'.completion z' b hb').1 h'))

end LSTower

end FCT.Truss
