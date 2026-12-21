module

public import FCT.Geometry.CompletionCoarsening
public import FCT.Geometry.ClosedCells

/-!
# Lower intervals of boundary cells of a completion

In the cubical completion of a fibrewise open tower, the closed lower interval of a cell `y` is a
product of the closed lower interval of `retr y` in the original tower with a Boolean cube, one
coordinate for each level at which `y` is a new end (`STower.exists_iicCube`): the cube coordinate
records whether a cell below `y` is a new end at that level, and the first coordinate is the
retraction.  This is the statement of Wei's `boundary_lower_interval_counted` (statement only),
with the dimension count.

The input is a fact about bordisms of open 1-trusses: in the completed bordism, the cells related
to a new end are the new end on the same side and the frame-extreme old element on that side
(`IsBordism.cplRel_lft_iff`, `IsBordism.cplRel_rgt_iff`), and the old elements related to a
frame-extreme element are the frame-extreme ones (`IsBordism.rel_first_iff`,
`IsBordism.rel_last_iff`).
-/

@[expose] public section

namespace FCT.Truss

universe u v

open Set OneTrussStr OneTrussStr.Cpl

/-! ### Bordisms of open 1-trusses near their ends -/

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

/-- **Cells related to a new left end.** -/
theorem cplRel_lft_iff (h : IsBordism X Y R) (hX : X.LOpen) (hY : Y.LOpen) (z : X.Cpl) :
    h.cplRel z (.lft hY) ↔ z = .lft hX ∨ ∃ a, z = .old a ∧ ∀ t, X.FLE a t := by
  have hbot : (bot Y : Y.Cpl) = .lft hY := bot_eq_lft hY
  change h.singMap.cpl.rel z _ ↔ _
  rcases z with hz | a | hz
  · simp only [true_or, iff_true]
    exact (h.singMap.cpl_rel_sing (z := .lft hz) rfl _).2 hbot.symm
  · rcases dim_eq_zero_or_one (X := X) a with ha | ha
    · constructor
      · intro hr
        have := (h.singMap.cpl_rel_sing (z := .old a) ha _).1 hr
        change lft hY = Cpl.old _ at this
        cases this
      · rintro (h' | ⟨a', h', ha'⟩)
        · cases h'
        · cases h'
          exact (SingMap.not_lOpen_of_fmin ha ha' hX).elim
    · constructor
      · intro hr
        refine Or.inr ⟨a, rfl, SingMap.eq_fmin_of_reg ha fun s hs hsa => ?_⟩
        have := (h.singMap.cpl.rel_reg (a := .old a) ha hr ⟨.old s, hs⟩).1 (fLT_old_old.2 hsa)
        exact not_fLE_old_lft this
      · rintro (h' | ⟨a', h', ha'⟩)
        · cases h'
        · cases h'
          refine Or.inr ⟨ha, fun s => ⟨fun hs => ?_, fun _ => fLE_lft⟩⟩
          rcases s with ⟨_ | s | _, hs0⟩
          · change Y.cpl.FLE (bot Y) _
            rw [hbot]
            exact fLE_lft
          · exact (X.not_fLT_of_fLE (ha' s) (fLT_old_old.1 hs)).elim
          · exact (X.cpl.not_fLT_of_fLE fLE_rgt hs).elim
  · constructor
    · intro hr
      have := (h.singMap.cpl_rel_sing (z := .rgt hz) rfl _).1 hr
      change lft hY = top Y at this
      unfold top at this
      split_ifs at this
    · rintro (h' | ⟨a', h', -⟩) <;> cases h'

/-- **Cells related to a new right end.** -/
theorem cplRel_rgt_iff (h : IsBordism X Y R) (hX : X.ROpen) (hY : Y.ROpen) (z : X.Cpl) :
    h.cplRel z (.rgt hY) ↔ z = .rgt hX ∨ ∃ a, z = .old a ∧ ∀ t, X.FLE t a := by
  have htop : (top Y : Y.Cpl) = .rgt hY := top_eq_rgt hY
  change h.singMap.cpl.rel z _ ↔ _
  rcases z with hz | a | hz
  · constructor
    · intro hr
      have := (h.singMap.cpl_rel_sing (z := .lft hz) rfl _).1 hr
      change rgt hY = bot Y at this
      unfold bot at this
      split_ifs at this
    · rintro (h' | ⟨a', h', -⟩) <;> cases h'
  · rcases dim_eq_zero_or_one (X := X) a with ha | ha
    · constructor
      · intro hr
        have := (h.singMap.cpl_rel_sing (z := .old a) ha _).1 hr
        change rgt hY = Cpl.old _ at this
        cases this
      · rintro (h' | ⟨a', h', ha'⟩)
        · cases h'
        · cases h'
          exact (SingMap.not_rOpen_of_fmax ha ha' hX).elim
    · constructor
      · intro hr
        refine Or.inr ⟨a, rfl, SingMap.eq_fmax_of_reg ha fun s hs hsa => ?_⟩
        have := (h.singMap.cpl.rel_reg (a := .old a) ha hr ⟨.old s, hs⟩).2 (fLT_old_old.2 hsa)
        exact not_fLE_rgt_old this
      · rintro (h' | ⟨a', h', ha'⟩)
        · cases h'
        · cases h'
          refine Or.inr ⟨ha, fun s => ⟨fun _ => fLE_rgt, fun hs => ?_⟩⟩
          rcases s with ⟨_ | s | _, hs0⟩
          · exact (X.cpl.not_fLT_of_fLE fLE_lft hs).elim
          · exact (X.not_fLT_of_fLE (ha' s) (fLT_old_old.1 hs)).elim
          · change Y.cpl.FLE _ (top Y)
            rw [htop]
            exact fLE_rgt
  · simp only [true_or, iff_true]
    exact (h.singMap.cpl_rel_sing (z := .rgt hz) rfl _).2 htop.symm

/-- **Old elements related to a frame-first element** are the frame-first ones. -/
theorem rel_first_iff (h : IsBordism X Y R) (hX : X.LOpen) (hY : Y.LOpen) {a : T} {b : S}
    (hb : ∀ t, Y.FLE b t) : R a b ↔ ∀ t, X.FLE a t := by
  rw [h.eq_singMap_rel]
  have hb1 : Y.dim b = 1 := Cpl.dim_of_fmin hY hb
  constructor
  · rintro (⟨ha, rfl⟩ | ⟨ha, hr⟩)
    · exact (SingMap.dim_zero_ne_one (h.singMap.toFun ⟨a, ha⟩).2 hb1).elim
    · refine SingMap.eq_fmin_of_reg ha fun s hs hsa => ?_
      have h1 := (hr ⟨s, hs⟩).1 hsa
      have h2 : (h.singMap.toFun ⟨s, hs⟩).1 = b := Y.fLE_antisymm' h1 (hb _)
      exact SingMap.dim_zero_ne_one (h2 ▸ (h.singMap.toFun ⟨s, hs⟩).2) hb1
  · intro ha
    exact Or.inr ⟨Cpl.dim_of_fmin hX ha,
      fun s => ⟨fun hs => (X.not_fLT_of_fLE (ha _) hs).elim, fun _ => hb _⟩⟩

/-- **Old elements related to a frame-last element** are the frame-last ones. -/
theorem rel_last_iff (h : IsBordism X Y R) (hX : X.ROpen) (hY : Y.ROpen) {a : T} {b : S}
    (hb : ∀ t, Y.FLE t b) : R a b ↔ ∀ t, X.FLE t a := by
  rw [h.eq_singMap_rel]
  have hb1 : Y.dim b = 1 := Cpl.dim_of_fmax hY hb
  constructor
  · rintro (⟨ha, rfl⟩ | ⟨ha, hr⟩)
    · exact (SingMap.dim_zero_ne_one (h.singMap.toFun ⟨a, ha⟩).2 hb1).elim
    · refine SingMap.eq_fmax_of_reg ha fun s hs hsa => ?_
      have h1 := (hr ⟨s, hs⟩).2 hsa
      have h2 : (h.singMap.toFun ⟨s, hs⟩).1 = b := Y.fLE_antisymm' (hb _) h1
      exact SingMap.dim_zero_ne_one (h2 ▸ (h.singMap.toFun ⟨s, hs⟩).2) hb1
  · intro ha
    exact Or.inr ⟨Cpl.dim_of_fmax hX ha,
      fun s => ⟨fun _ => hb _, fun hs => (X.not_fLT_of_fLE (ha _) hs).elim⟩⟩

end IsBordism

/-! ### Frame-extreme elements of the fibres of a bundle -/

namespace Bundle

variable {E : Type u} [PartialOrder E] {F : Type u} [PartialOrder F] (p : Bundle E F)

/-- `f` is frame-first in its fibre. -/
def IsFirst (f : F) : Prop := ∀ t, (p.fibre (p.proj f)).FLE ⟨f, rfl⟩ t

/-- `f` is frame-last in its fibre. -/
def IsLast (f : F) : Prop := ∀ t, (p.fibre (p.proj f)).FLE t ⟨f, rfl⟩

variable {p}

lemma isFirst_iff_of_eq {f : F} {x : E} (hf : p.proj f = x) :
    p.IsFirst f ↔ ∀ t, (p.fibre x).FLE ⟨f, hf⟩ t := by
  subst hf; rfl

lemma isLast_iff_of_eq {f : F} {x : E} (hf : p.proj f = x) :
    p.IsLast f ↔ ∀ t, (p.fibre x).FLE t ⟨f, hf⟩ := by
  subst hf; rfl

/-- Below a frame-first element lie exactly the frame-first elements over smaller base points. -/
lemma le_isFirst_iff (hO : ∀ x, (p.fibre x).IsOpen) {f g : F} (hg : p.IsFirst g) :
    f ≤ g ↔ p.proj f ≤ p.proj g ∧ p.IsFirst f := by
  have hL : ∀ x, (p.fibre x).LOpen := fun x => ((isOpen_iff _).1 (hO x)).1
  constructor
  · intro h
    exact ⟨p.proj.monotone h, ((p.arrow (p.proj.monotone h)).rel_first_iff (a := ⟨f, rfl⟩)
      (b := ⟨g, rfl⟩) (hL _) (hL _) hg).1 h⟩
  · rintro ⟨h, hf⟩
    exact ((p.arrow h).rel_first_iff (a := ⟨f, rfl⟩) (b := ⟨g, rfl⟩) (hL _) (hL _) hg).2 hf

/-- Below a frame-last element lie exactly the frame-last elements over smaller base points. -/
lemma le_isLast_iff (hO : ∀ x, (p.fibre x).IsOpen) {f g : F} (hg : p.IsLast g) :
    f ≤ g ↔ p.proj f ≤ p.proj g ∧ p.IsLast f := by
  have hR : ∀ x, (p.fibre x).ROpen := fun x => ((isOpen_iff _).1 (hO x)).2
  constructor
  · intro h
    exact ⟨p.proj.monotone h, ((p.arrow (p.proj.monotone h)).rel_last_iff (a := ⟨f, rfl⟩)
      (b := ⟨g, rfl⟩) (hR _) (hR _) hg).1 h⟩
  · rintro ⟨h, hf⟩
    exact ((p.arrow h).rel_last_iff (a := ⟨f, rfl⟩) (b := ⟨g, rfl⟩) (hR _) (hR _) hg).2 hf

variable (p) in
lemma exists_isFirst (x : E) : ∃ f, p.proj f = x ∧ p.IsFirst f := by
  obtain ⟨⟨f, hf⟩, h⟩ : ∃ m, ∀ t, (p.fibre x).FLE m t := ⟨_, (p.fibre x).fmin_fLE⟩
  exact ⟨f, hf, (isFirst_iff_of_eq hf).2 h⟩

variable (p) in
lemma exists_isLast (x : E) : ∃ f, p.proj f = x ∧ p.IsLast f := by
  obtain ⟨⟨f, hf⟩, h⟩ : ∃ m, ∀ t, (p.fibre x).FLE t m := ⟨_, (p.fibre x).fLE_fmax⟩
  exact ⟨f, hf, (isLast_iff_of_eq hf).2 h⟩

lemma isFirst_unique (hO : ∀ x, (p.fibre x).IsOpen) {f g : F} (h : p.proj f = p.proj g)
    (hf : p.IsFirst f) (hg : p.IsFirst g) : f = g :=
  le_antisymm ((le_isFirst_iff hO hg).2 ⟨h.le, hf⟩) ((le_isFirst_iff hO hf).2 ⟨h.ge, hg⟩)

lemma isLast_unique (hO : ∀ x, (p.fibre x).IsOpen) {f g : F} (h : p.proj f = p.proj g)
    (hf : p.IsLast f) (hg : p.IsLast g) : f = g :=
  le_antisymm ((le_isLast_iff hO hg).2 ⟨h.le, hf⟩) ((le_isLast_iff hO hf).2 ⟨h.ge, hg⟩)

/-- **Below a new left end** of the fibrewise completion lie the new left ends and the frame-first
old elements over smaller base points. -/
lemma le_lft_iff (hO : ∀ x, (p.fibre x).IsOpen) {b : E} (hb : (p.fibre b).LOpen)
    (z : p.CplTot) : z ≤ (⟨(b, .lft), hb⟩ : p.CplTot) ↔
      z.1.1 ≤ b ∧ (z.1.2 = .lft ∨ ∃ f, z.1.2 = .old f ∧ p.IsFirst f) := by
  obtain ⟨⟨c, pt⟩, hv⟩ := z
  change (∃ h : c ≤ b, p.cplArr h (toCpl ⟨(c, pt), hv⟩ c rfl) (.lft hb)) ↔ _
  rcases pt with _ | f | _
  · simp only [true_or, and_true]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ((p.arrow h).cplRel_lft_iff hv hb _).2 (Or.inl rfl)⟩⟩
  · change p.proj f = c at hv
    subst hv
    have hc : (p.fibre (p.proj f)).LOpen := ((isOpen_iff _).1 (hO _)).1
    constructor
    · rintro ⟨h, hr⟩
      obtain (h' | ⟨a, h', ha⟩) := ((p.arrow h).cplRel_lft_iff hc hb _).1 hr
      · cases h'
      · cases h'
        exact ⟨h, Or.inr ⟨f, rfl, ha⟩⟩
    · rintro ⟨h, h' | ⟨f', h', hf'⟩⟩
      · cases h'
      · cases h'
        exact ⟨h, ((p.arrow h).cplRel_lft_iff hc hb _).2 (Or.inr ⟨_, rfl, hf'⟩)⟩
  · have hc : (p.fibre c).LOpen := ((isOpen_iff _).1 (hO _)).1
    constructor
    · rintro ⟨h, hr⟩
      obtain (h' | ⟨a, h', -⟩) := ((p.arrow h).cplRel_lft_iff hc hb _).1 hr <;> cases h'
    · rintro ⟨-, h' | ⟨f', h', -⟩⟩ <;> cases h'

/-- **Below a new right end** of the fibrewise completion lie the new right ends and the
frame-last old elements over smaller base points. -/
lemma le_rgt_iff (hO : ∀ x, (p.fibre x).IsOpen) {b : E} (hb : (p.fibre b).ROpen)
    (z : p.CplTot) : z ≤ (⟨(b, .rgt), hb⟩ : p.CplTot) ↔
      z.1.1 ≤ b ∧ (z.1.2 = .rgt ∨ ∃ f, z.1.2 = .old f ∧ p.IsLast f) := by
  obtain ⟨⟨c, pt⟩, hv⟩ := z
  change (∃ h : c ≤ b, p.cplArr h (toCpl ⟨(c, pt), hv⟩ c rfl) (.rgt hb)) ↔ _
  rcases pt with _ | f | _
  · have hc : (p.fibre c).ROpen := ((isOpen_iff _).1 (hO _)).2
    constructor
    · rintro ⟨h, hr⟩
      obtain (h' | ⟨a, h', -⟩) := ((p.arrow h).cplRel_rgt_iff hc hb _).1 hr <;> cases h'
    · rintro ⟨-, h' | ⟨f', h', -⟩⟩ <;> cases h'
  · change p.proj f = c at hv
    subst hv
    have hc : (p.fibre (p.proj f)).ROpen := ((isOpen_iff _).1 (hO _)).2
    constructor
    · rintro ⟨h, hr⟩
      obtain (h' | ⟨a, h', ha⟩) := ((p.arrow h).cplRel_rgt_iff hc hb _).1 hr
      · cases h'
      · cases h'
        exact ⟨h, Or.inr ⟨f, rfl, ha⟩⟩
    · rintro ⟨h, h' | ⟨f', h', hf'⟩⟩
      · cases h'
      · cases h'
        exact ⟨h, ((p.arrow h).cplRel_rgt_iff hc hb _).2 (Or.inr ⟨_, rfl, hf'⟩)⟩
  · simp only [true_or, and_true]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ((p.arrow h).cplRel_rgt_iff hv hb _).2 (Or.inl rfl)⟩⟩

/-- Frame-first elements of a pullback are those of the original bundle. -/
lemma pullback_isFirst_iff {C : Type u} [PartialOrder C] {r : C →o E} (g : PullTotal p r) :
    (p.pullback r).IsFirst g ↔ p.IsFirst g.1.2 := by
  rw [isFirst_iff_of_eq (p := p) (x := r g.1.1) g.2.symm]
  constructor
  · intro h t
    have := h ((pullFibreIso r p g.1.1).symm t)
    change (p.fibre (r g.1.1)).FLE _ (pullFibreIso r p g.1.1 ((pullFibreIso r p g.1.1).symm t))
      at this
    rwa [OrderIso.apply_symm_apply] at this
  · intro h t
    exact h (pullFibreIso r p g.1.1 t)

/-- Frame-last elements of a pullback are those of the original bundle. -/
lemma pullback_isLast_iff {C : Type u} [PartialOrder C] {r : C →o E} (g : PullTotal p r) :
    (p.pullback r).IsLast g ↔ p.IsLast g.1.2 := by
  rw [isLast_iff_of_eq (p := p) (x := r g.1.1) g.2.symm]
  constructor
  · intro h t
    have := h ((pullFibreIso r p g.1.1).symm t)
    change (p.fibre (r g.1.1)).FLE (pullFibreIso r p g.1.1 ((pullFibreIso r p g.1.1).symm t)) _
      at this
    rwa [OrderIso.apply_symm_apply] at this
  · intro h t
    exact h (pullFibreIso r p g.1.1 t)

end Bundle

/-! ### One completed stage -/

/-- Whether a point of a fibrewise completion is a new end. -/
def CplPt.isNew {F : Type u} : CplPt F → Bool
  | .old _ => false
  | _ => true

namespace Bundle

variable {E : Type u} [PartialOrder E] {F : Type u} [PartialOrder F] {p : Bundle E F}
  {C : Type u} [PartialOrder C]

variable (p) in
/-- The point of the fibrewise completion over `b` given by `x`. -/
def mkCpl (b : E) (x : CplPt F) (h : p.CplValid b x) : p.CplTot := ⟨(b, x), h⟩

/-- **The lower interval of a new end of a completed stage**, from that of its base point: one
more cube coordinate, recording whether a cell is a new end.  Stated for one side, through the
cells below the new end (`hle`) and the frame-extreme elements on that side (`Ext`). -/
theorem exists_iicCube_new (r : C →o E) (hO : ∀ x, (p.fibre x).IsOpen)
    {pt : CplPt (PullTotal p r)} (hpt : ∀ c, (p.pullback r).CplValid c pt)
    (hnew : pt.isNew = true) {Ext : F → Prop}
    (hle : ∀ (b : C) (z : (p.pullback r).CplTot), z ≤ (p.pullback r).mkCpl b pt (hpt b) ↔
      z.1.1 ≤ b ∧ (z.1.2 = pt ∨ ∃ g, z.1.2 = .old g ∧ Ext g.1.2))
    (hExt : ∀ f g, Ext g → (f ≤ g ↔ p.proj f ≤ p.proj g ∧ Ext f))
    (hretr : ∀ b, Ext (p.stageRetr r ((p.pullback r).mkCpl b pt (hpt b))))
    {b : C} {k : ℕ} (e : Iic b ≃o Iic (r b) × (Fin k → Bool)) (he : ∀ z, ((e z).1 : E) = r z) :
    ∃ e' : Iic ((p.pullback r).mkCpl b pt (hpt b)) ≃o
        Iic (p.stageRetr r ((p.pullback r).mkCpl b pt (hpt b))) × (Fin (k + 1) → Bool),
      (∀ z, ((e' z).1 : F) = p.stageRetr r z) ∧
        e' ⊤ =
          (⊤, Fin.cons true (e ⊤).2) := by
  classical
  set q := p.pullback r
  set y : q.CplTot := q.mkCpl b pt (hpt b) with hy
  have hO' : ∀ c, (q.fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  have hlow := q.isLowerSet_range_cplIncl hO'
  have huniq : ∀ f g, p.proj f = p.proj g → Ext f → Ext g → f = g := fun f g h hf hg =>
    le_antisymm ((hExt f g hg).2 ⟨h.le, hf⟩) ((hExt g f hf).2 ⟨h.ge, hg⟩)
  -- the cells below `y`
  have hcases : ∀ z : q.CplTot, z ≤ y →
      (∃ c, z = q.mkCpl c pt (hpt c)) ∨ ∃ g, z = q.cplIncl g ∧ Ext g.1.2 := by
    intro z hz
    obtain ⟨⟨c, x⟩, hx⟩ := z
    obtain ⟨-, h | ⟨g, hg, hE⟩⟩ := (hle b _).1 hz
    · left
      change x = pt at h
      subst h
      exact ⟨c, rfl⟩
    · right
      change x = .old g at hg
      subst hg
      change q.proj g = c at hx
      subst hx
      exact ⟨g, rfl, hE⟩
  have hEr : ∀ z : q.CplTot, z ≤ y → Ext (p.stageRetr r z) := by
    intro z hz
    rcases hcases z hz with ⟨c, rfl⟩ | ⟨g, rfl, hE⟩
    · exact hretr c
    · exact hE
  have hnew_old : ∀ c g, q.mkCpl c pt (hpt c) ≤ q.cplIncl g → False := by
    intro c g h
    obtain ⟨g', hg'⟩ := hlow h ⟨g, rfl⟩
    have h2 : CplPt.old g' = pt := congrArg (fun z : q.CplTot => z.1.2) hg'
    subst h2
    cases hnew
  have hord : ∀ z1 z2 : q.CplTot, z1 ≤ y → z2 ≤ y →
      (z1 ≤ z2 ↔ z1.1.1 ≤ z2.1.1 ∧ (z1.1.2.isNew = true → z2.1.2.isNew = true)) := by
    intro z1 z2 h1 h2
    rcases hcases z2 h2 with ⟨c2, rfl⟩ | ⟨g2, rfl, hE2⟩
    · rw [hle c2 z1]
      exact ⟨fun h => ⟨h.1, fun _ => hnew⟩, fun h => ⟨h.1, ((hle b z1).1 h1).2⟩⟩
    · rcases hcases z1 h1 with ⟨c1, rfl⟩ | ⟨g1, rfl, hE1⟩
      · exact ⟨fun h => (hnew_old _ _ h).elim, fun h => absurd (h.2 hnew) (by simp [q,
          cplIncl, CplPt.isNew])⟩
      · rw [q.cplIncl_le_iff]
        change g1.1.1 ≤ g2.1.1 ∧ g1.1.2 ≤ g2.1.2 ↔
          g1.1.1 ≤ g2.1.1 ∧ ((CplPt.old g1).isNew = true → (CplPt.old g2).isNew = true)
        rw [hExt _ _ hE2, ← g1.2, ← g2.2]
        exact ⟨fun h => ⟨h.1, fun h' => h'⟩, fun h => ⟨h.1, r.monotone h.1, hE1⟩⟩
  -- the map
  let Φ : Iic y → Iic (p.stageRetr r y) × (Fin (k + 1) → Bool) := fun z =>
    (⟨p.stageRetr r z, (p.stageRetr r).monotone z.2⟩,
      Fin.cons z.1.1.2.isNew (e ⟨z.1.1.1, (p.stage r).proj.monotone z.2⟩).2)
  have hbase : ∀ z1 z2 : Iic y, z1.1.1.1 ≤ z2.1.1.1 ↔
      r z1.1.1.1 ≤ r z2.1.1.1 ∧ (e ⟨z1.1.1.1, (p.stage r).proj.monotone z1.2⟩).2 ≤
        (e ⟨z2.1.1.1, (p.stage r).proj.monotone z2.2⟩).2 := by
    intro z1 z2
    have h := (e.le_iff_le (x := ⟨z1.1.1.1, (p.stage r).proj.monotone z1.2⟩)
      (y := ⟨z2.1.1.1, (p.stage r).proj.monotone z2.2⟩))
    rw [Prod.le_def, ← Subtype.coe_le_coe, he, he] at h
    exact h.symm
  have hΦ : ∀ z1 z2, Φ z1 ≤ Φ z2 ↔ z1 ≤ z2 := by
    intro z1 z2
    change (p.stageRetr r z1 ≤ p.stageRetr r z2 ∧ _) ↔ z1.1 ≤ z2.1
    rw [hord _ _ z1.2 z2.2, hbase, Fin.cons_le_cons, hExt _ _ (hEr _ z2.2), proj_stageRetr,
      proj_stageRetr, Bool.le_iff_imp]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.2⟩, h.2.1⟩, fun h => ⟨⟨h.1.1, hEr _ z1.2⟩, h.2, h.1.2⟩⟩
  have hΦs : Function.Surjective Φ := by
    rintro ⟨⟨f', hf'⟩, v⟩
    have hEf' : Ext f' := ((hExt _ _ (hretr b)).1 hf').2
    have hpf : p.proj f' ≤ r b := by
      have := ((hExt _ _ (hretr b)).1 hf').1
      rwa [proj_stageRetr] at this
    set w := e.symm (⟨p.proj f', hpf⟩, Fin.tail v) with hw
    have hew : e w = (⟨p.proj f', hpf⟩, Fin.tail v) := by rw [hw, OrderIso.apply_symm_apply]
    have hrw : r w.1 = p.proj f' := by
      have := he w
      rw [hew] at this
      exact this.symm
    cases hv0 : v 0
    · let g : PullTotal p r := ⟨(w.1, f'), hrw⟩
      refine ⟨⟨q.cplIncl g, (hle b _).2 ⟨w.2, Or.inr ⟨g, rfl, hEf'⟩⟩⟩, ?_⟩
      refine Prod.ext rfl ?_
      change (Fin.cons false (e w).2 : Fin (k + 1) → Bool) = v
      rw [hew, ← hv0]
      exact Fin.cons_self_tail v
    · refine ⟨⟨q.mkCpl w.1 pt (hpt _), (hle b _).2 ⟨w.2, Or.inl rfl⟩⟩, ?_⟩
      refine Prod.ext (Subtype.ext ?_) ?_
      · refine huniq _ _ ?_ (hretr _) hEf'
        rw [proj_stageRetr]
        exact hrw
      · change (Fin.cons pt.isNew (e w).2 : Fin (k + 1) → Bool) = v
        rw [hew, hnew, ← hv0]
        exact Fin.cons_self_tail v
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff Φ hΦ) hΦs, fun z => rfl, ?_⟩
  change Φ ⊤ = _
  refine Prod.ext rfl ?_
  change (Fin.cons pt.isNew _ : Fin (k + 1) → Bool) = _
  rw [hnew]
  rfl

/-- **The lower interval of an old cell of a completed stage**, from that of its base point. -/
theorem exists_iicCube_old (r : C →o E) (hO : ∀ x, (p.fibre x).IsOpen) (g : PullTotal p r)
    {k : ℕ} (e : Iic g.1.1 ≃o Iic (r g.1.1) × (Fin k → Bool)) (he : ∀ z, ((e z).1 : E) = r z) :
    ∃ e' : Iic ((p.pullback r).cplIncl g) ≃o Iic g.1.2 × (Fin k → Bool),
      (∀ z, ((e' z).1 : F) = p.stageRetr r z) ∧
        e' ⊤ = (⊤, (e ⊤).2) := by
  classical
  set q := p.pullback r
  have hO' : ∀ c, (q.fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  have hlow := q.isLowerSet_range_cplIncl hO'
  let Φ : Iic (q.cplIncl g) → Iic g.1.2 × (Fin k → Bool) := fun z =>
    (⟨p.stageRetr r z, (p.stageRetr r).monotone z.2⟩,
      (e ⟨z.1.1.1, (p.stage r).proj.monotone z.2⟩).2)
  have hΦ : ∀ z1 z2, Φ z1 ≤ Φ z2 ↔ z1 ≤ z2 := by
    rintro ⟨z1, h1⟩ ⟨z2, h2⟩
    obtain ⟨g1, rfl⟩ := hlow h1 ⟨g, rfl⟩
    obtain ⟨g2, rfl⟩ := hlow h2 ⟨g, rfl⟩
    have h := (e.le_iff_le (x := ⟨g1.1.1, (p.stage r).proj.monotone h1⟩)
      (y := ⟨g2.1.1, (p.stage r).proj.monotone h2⟩))
    rw [Prod.le_def, ← Subtype.coe_le_coe, he, he] at h
    have h' : g1.1.1 ≤ g2.1.1 ↔ r g1.1.1 ≤ r g2.1.1 ∧
        (e ⟨g1.1.1, (p.stage r).proj.monotone h1⟩).2 ≤
          (e ⟨g2.1.1, (p.stage r).proj.monotone h2⟩).2 := h.symm
    change (g1.1.2 ≤ g2.1.2 ∧ (e ⟨g1.1.1, (p.stage r).proj.monotone h1⟩).2 ≤
      (e ⟨g2.1.1, (p.stage r).proj.monotone h2⟩).2) ↔ q.cplIncl g1 ≤ q.cplIncl g2
    rw [q.cplIncl_le_iff]
    change _ ↔ g1.1.1 ≤ g2.1.1 ∧ g1.1.2 ≤ g2.1.2
    rw [h', g1.2, g2.2]
    exact ⟨fun h => ⟨⟨p.proj.monotone h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hΦs : Function.Surjective Φ := by
    rintro ⟨⟨f', hf'⟩, v⟩
    have hpf : p.proj f' ≤ r g.1.1 := g.2 ▸ p.proj.monotone hf'
    set w := e.symm (⟨p.proj f', hpf⟩, v) with hw
    have hew : e w = (⟨p.proj f', hpf⟩, v) := by rw [hw, OrderIso.apply_symm_apply]
    have hrw : r w.1 = p.proj f' := by
      have := he w
      rw [hew] at this
      exact this.symm
    let g' : PullTotal p r := ⟨(w.1, f'), hrw⟩
    refine ⟨⟨q.cplIncl g', q.cplIncl.monotone (show g' ≤ g from ⟨w.2, hf'⟩)⟩, ?_⟩
    refine Prod.ext rfl ?_
    change (e w).2 = v
    rw [hew]
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff Φ hΦ) hΦs, fun z => rfl, rfl⟩

lemma dim_eq_of_eq {f : F} {x : E} (hf : p.proj f = x) : (p.fibre x).dim ⟨f, hf⟩ = p.dim f := by
  subst hf; rfl

lemma stage_dim_cplIncl (r : C →o E) (g : PullTotal p r) :
    (p.stage r).dim ((p.pullback r).cplIncl g) = p.dim g.1.2 :=
  dim_eq_of_eq g.2.symm

/-- **The lower interval of a new end of a completed stage**, either side. -/
theorem exists_iicCube_end (r : C →o E) (hO : ∀ x, (p.fibre x).IsOpen)
    {b : C} {pt : CplPt (PullTotal p r)} (hv : (p.pullback r).CplValid b pt)
    (hnew : pt.isNew = true)
    {k : ℕ} (e : Iic b ≃o Iic (r b) × (Fin k → Bool)) (he : ∀ z, ((e z).1 : E) = r z) :
    ∃ e' : Iic ((p.pullback r).mkCpl b pt hv) ≃o
        Iic (p.stageRetr r ((p.pullback r).mkCpl b pt hv)) × (Fin (k + 1) → Bool),
      (∀ z, ((e' z).1 : F) = p.stageRetr r z) ∧ e' ⊤ = (⊤, Fin.cons true (e ⊤).2) ∧
        p.dim (p.stageRetr r ((p.pullback r).mkCpl b pt hv)) = 1 ∧
        (p.stage r).dim ((p.pullback r).mkCpl b pt hv) = 0 := by
  set q := p.pullback r
  have hO' : ∀ c, (q.fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  rcases pt with _ | g | _
  · have hpt : ∀ c, q.CplValid c .lft := fun c => ((isOpen_iff _).1 (hO' c)).1
    have hretr : ∀ b, p.IsFirst (p.stageRetr r (q.mkCpl b .lft (hpt b))) := by
      intro b
      change p.IsFirst ((q.fibre b).fmin.1.1.2)
      rw [← pullback_isFirst_iff, isFirst_iff_of_eq (q.fibre b).fmin.2]
      exact (q.fibre b).fmin_fLE
    obtain ⟨e', h1, h2⟩ := exists_iicCube_new r hO hpt rfl (Ext := p.IsFirst)
      (fun b z => (le_lft_iff hO' (hpt b) z).trans (and_congr_right fun _ => or_congr_right
        (exists_congr fun g => and_congr_right fun _ => pullback_isFirst_iff g)))
      (fun f g hg => le_isFirst_iff hO hg) hretr e he
    refine ⟨e', h1, h2, ?_, rfl⟩
    have hf := hretr b
    rw [← dim_eq_of_eq rfl]
    exact Cpl.dim_of_fmin ((isOpen_iff _).1 (hO _)).1 hf
  · cases hnew
  · have hpt : ∀ c, q.CplValid c .rgt := fun c => ((isOpen_iff _).1 (hO' c)).2
    have hretr : ∀ b, p.IsLast (p.stageRetr r (q.mkCpl b .rgt (hpt b))) := by
      intro b
      change p.IsLast ((q.fibre b).fmax.1.1.2)
      rw [← pullback_isLast_iff, isLast_iff_of_eq (q.fibre b).fmax.2]
      exact (q.fibre b).fLE_fmax
    obtain ⟨e', h1, h2⟩ := exists_iicCube_new r hO hpt rfl (Ext := p.IsLast)
      (fun b z => (le_rgt_iff hO' (hpt b) z).trans (and_congr_right fun _ => or_congr_right
        (exists_congr fun g => and_congr_right fun _ => pullback_isLast_iff g)))
      (fun f g hg => le_isLast_iff hO hg) hretr e he
    refine ⟨e', h1, h2, ?_, rfl⟩
    have hf := hretr b
    rw [← dim_eq_of_eq rfl]
    exact Cpl.dim_of_fmax ((isOpen_iff _).1 (hO _)).2 hf

end Bundle

/-! ### Towers -/

namespace STower

variable {B : PartOrd.{u}}

lemma fin_cons_true_top {k : ℕ} : (Fin.cons true (⊤ : Fin k → Bool) : Fin (k + 1) → Bool) = ⊤ := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- **Lower intervals of cells of a completion** (Wei's `boundary_lower_interval_counted`,
statement only): in the completion of a fibrewise open tower, the closed lower interval of `y` is
the closed lower interval of `retr y` times a Boolean cube `Fin k → Bool`, with the retraction as
first coordinate and `y` the top, where `k` is the number of levels at which `y` is a new end, so
that the total dimension of `y` is that of `incl (retr y)` less `k`. -/
theorem exists_iicCube {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen)
    (y : T.completion.top) :
    ∃ k, ∃ e : Iic y ≃o Iic (T.completion.retr y) × (Fin k → Bool),
      (∀ z, ((e z).1 : F) = T.completion.retr z) ∧ e ⊤ = (⊤, ⊤) ∧
      totalDim (T.completion.tower.dimSig y) + k =
        totalDim (T.completion.tower.dimSig (T.completion.incl (T.completion.retr y))) := by
  induction T with
  | base =>
    exact ⟨0, (OrderIso.prodUnique _ (Fin 0 → Bool)).symm, fun _ => rfl,
      Prod.ext rfl (Subsingleton.elim _ _), rfl⟩
  | snoc T p ih =>
    obtain ⟨hT, hO⟩ := hT
    set c := T.completion with hc
    set r := c.retr
    set q := p.pullback r
    change q.CplTot at y
    obtain ⟨⟨b, x⟩, hv⟩ := y
    obtain ⟨k, e, he, htop, hdim⟩ := ih hT b
    have hsig : ∀ z : (snoc T p).completion.top,
        totalDim ((snoc T p).completion.tower.dimSig z) =
          totalDim (c.tower.dimSig ((p.stage r).proj z)) + ((p.stage r).dim z : ℕ) :=
      fun z => totalDim_snoc _ _
    cases x with
    | old g =>
      change g.1.1 = b at hv
      subst hv
      obtain ⟨e', h1, h2⟩ := Bundle.exists_iicCube_old r hO g e he
      refine ⟨k, e', h1, h2.trans (by rw [htop]; rfl), ?_⟩
      have d1 := hsig (q.cplIncl g)
      have d2 := hsig (q.cplIncl ⟨(c.incl (p.proj g.1.2), g.1.2), c.retr_incl _⟩)
      rw [Bundle.stage_dim_cplIncl] at d1 d2
      change totalDim ((snoc T p).completion.tower.dimSig (q.cplIncl g)) + k =
        totalDim ((snoc T p).completion.tower.dimSig
          (q.cplIncl ⟨(c.incl (p.proj g.1.2), g.1.2), c.retr_incl _⟩))
      rw [d1, d2]
      change totalDim (c.tower.dimSig g.1.1) + (p.dim g.1.2 : ℕ) + k =
        totalDim (c.tower.dimSig (c.incl (p.proj g.1.2))) + (p.dim g.1.2 : ℕ)
      have h5 : r g.1.1 = p.proj g.1.2 := g.2
      rw [h5] at hdim
      omega
    | lft =>
      obtain ⟨e', h1, h2, h3, h4⟩ := Bundle.exists_iicCube_end r hO hv rfl e he
      refine ⟨k + 1, e', h1, h2.trans (by rw [htop, fin_cons_true_top]; rfl), ?_⟩
      set f := p.stageRetr r (q.mkCpl b .lft hv) with hf
      have d1 := hsig (q.mkCpl b .lft hv)
      have d2 := hsig (q.cplIncl ⟨(c.incl (p.proj f), f), c.retr_incl _⟩)
      rw [Bundle.stage_dim_cplIncl] at d2
      rw [h4] at d1
      change totalDim ((snoc T p).completion.tower.dimSig (q.mkCpl b .lft hv)) + (k + 1) =
        totalDim ((snoc T p).completion.tower.dimSig
          (q.cplIncl ⟨(c.incl (p.proj f), f), c.retr_incl _⟩))
      rw [d1, d2]
      change totalDim (c.tower.dimSig b) + ((0 : Fin 2) : ℕ) + (k + 1) =
        totalDim (c.tower.dimSig (c.incl (p.proj f))) + (p.dim f : ℕ)
      have hpf : p.proj f = r b := p.proj_stageRetr _
      rw [← hpf] at hdim
      rw [h3]
      simp only [Fin.val_zero, Fin.val_one]
      omega
    | rgt =>
      obtain ⟨e', h1, h2, h3, h4⟩ := Bundle.exists_iicCube_end r hO hv rfl e he
      refine ⟨k + 1, e', h1, h2.trans (by rw [htop, fin_cons_true_top]; rfl), ?_⟩
      set f := p.stageRetr r (q.mkCpl b .rgt hv) with hf
      have d1 := hsig (q.mkCpl b .rgt hv)
      have d2 := hsig (q.cplIncl ⟨(c.incl (p.proj f), f), c.retr_incl _⟩)
      rw [Bundle.stage_dim_cplIncl] at d2
      rw [h4] at d1
      change totalDim ((snoc T p).completion.tower.dimSig (q.mkCpl b .rgt hv)) + (k + 1) =
        totalDim ((snoc T p).completion.tower.dimSig
          (q.cplIncl ⟨(c.incl (p.proj f), f), c.retr_incl _⟩))
      rw [d1, d2]
      change totalDim (c.tower.dimSig b) + ((0 : Fin 2) : ℕ) + (k + 1) =
        totalDim (c.tower.dimSig (c.incl (p.proj f))) + (p.dim f : ℕ)
      have hpf : p.proj f = r b := p.proj_stageRetr _
      rw [← hpf] at hdim
      rw [h3]
      simp only [Fin.val_zero, Fin.val_one]
      omega

end STower

end FCT.Truss
