module

public import FCT.Tangle.TorusPieces
public import FCT.Tangle.GlobularGeneration
public import FCT.Geometry.Tangle

/-!
# Normal double cones and the critical pieces of the torus movie (Wei's thesis Ex 4.33)

A combinatorial singularity criterion for the double cones of the torus movie (TT
`TorusCriticalDegrees.lean`, `TorusCriticalTests.lean`, `TorusFolds.lean`; statements only).

* **The cut-change criterion** (`LSTower.isNormal_of_lowerCuts`, Wei `normal_last`, iterated): a
  labelled tower is normal if across every cut of its top bundle the labels change, and across
  every cut of each lower bundle the fibres of the bundle above change (`STower.LowerCuts`).  Each
  singular cell is then nontrivially labelled in its own fibre (`Bundle.isNormal_of_cuts`), and
  the lower labels are strict classes, which remember the fibres up to equivalence.
* For totalisations of families of zigzags the criterion is read in the zigzags
  (`LSTower.lowerCuts_unLast`, `Zig.Cuts`), and for movie slabs in the time diagram
  (`Torus.isNormal_slab`, Wei `three_layers_normal`): the lengths of planar pictures and of
  marked intervals change across cuts, and marked intervals change label across cuts.  Parity
  (`Zig.Parity`) and markedness (`Zig.AllLabels`) pass along joins, double cones and stationary
  zigzags.
* **The four critical cones are normal** (`Torus.isNormal_birth`, `isNormal_death`,
  `isNormal_splitSaddle`, `isNormal_mergeSaddle`; Wei `critical_cuts_change_core`).
* **At a greatest cell of a normal tower the transverse signature is the dimension signature**
  (`LSTower.tdimSig_eq_of_isNormal`): the local brace, rebased, coarsens onto the tower.  Every
  slab double cone has a greatest cell singular at every level (`Torus.exists_apex_slab`), so for
  the critical cones being a singularity is being a tangle (`Torus.isSingularity_birth_iff` and its
  siblings; Wei `cone_singularity_iff`).
* **The folds are not singularities** (`Torus.not_isSingularity_cupFold`, `capFold`; Wei
  `fold_nonsingular`, `fold_normal_forms`): a fold coarsens onto the stationary slab at the cup or
  the cap (`Torus.foldSlabCoarsening`), which is normal and regular in time.
-/

@[expose] public section

open CategoryTheory

namespace FCT.Truss

universe u u₁ v₁ w

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F]

/-- **Cuts leave `R`**: every singular cell of a fibre has a face in its fibre not related to it
by `R` (Wei `CutChanges`, for `R` the equality of labels). -/
def Cuts (p : Bundle E F) (R : F → F → Prop) : Prop :=
  ∀ x (s : {e : F // p.proj e = x}), (p.fibre x).dim s = 0 →
    ∃ r : {e : F // p.proj e = x}, r < s ∧ ¬ R r.1 s.1

lemma Cuts.mono {p : Bundle E F} {R R' : F → F → Prop} (h : p.Cuts R)
    (hR : ∀ a b, R' a b → R a b) : p.Cuts R' := fun x s hs => by
  obtain ⟨r, hr, hne⟩ := h x s hs
  exact ⟨r, hr, fun e => hne (hR _ _ e)⟩

/-- **The cut-change criterion for bundles**: if the labels change across every cut, the
labelled bundle is normal; each singular cell is itself nontrivially labelled. -/
theorem isNormal_of_cuts {C : Type u₁} [Category.{v₁} C] {p : Bundle E F} {L : F ⥤ C}
    (h : p.Cuts fun a b => L.obj a = L.obj b) : p.IsNormal L :=
  isNormal_of_fibreWitness (π := fun _ => PUnit.unit.{1}) fun x s hs => by
    obtain ⟨r, hr, hne⟩ := h x s hs
    exact ⟨x, s, rfl, ⟨hs, fun H => hne (H r hr).1⟩, le_rfl⟩

/-- Fibres with equal strict classes are equivalent. -/
lemma nonempty_equiv_of_skClassifier_obj_eq {C : Type u₁} [Category.{v₁} C] (p : Bundle E F)
    (L : F ⥤ C) {x y : E} (h : (p.skClassifier L).obj x = (p.skClassifier L).obj y) :
    Nonempty ({f : F // p.proj f = x} ≃ {f : F // p.proj f = y}) := by
  obtain ⟨i, e, -, -⟩ := Quotient.exact h
  exact ⟨e.toOrderIso.toEquiv⟩

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- The fibres of a bundle over two points are equivalent. -/
def FibreEquiv {E F : PartOrd.{u}} (p : Bundle E F) (e e' : E) : Prop :=
  Nonempty ({f : F // p.proj f = e} ≃ {f : F // p.proj f = e'})

/-- **Cuts change at every level**: the top bundle has cuts outside `R`, and each lower bundle
has cuts across which the fibres of the bundle above are not equivalent. -/
def LowerCuts : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → (F → F → Prop) → Prop
  | _, _, base, _ => True
  | _, _, snoc T p, R => p.Cuts R ∧ LowerCuts T (FibreEquiv p)

end STower

namespace LSTower

variable {B : PartOrd.{u}}

theorem isNormal_of_lowerCuts_aux : ∀ {n : ℕ} {C : Type (max (u + 1) w)}
    [Category.{max (u + 1) w} C] (A : LSTower B n C) (R : A.top → A.top → Prop),
    A.tower.LowerCuts R → (∀ a b, A.label.obj a = A.label.obj b → R a b) → A.IsNormal := by
  intro n
  induction n with
  | zero => intro C _ A _ _ _; exact isTop_refl_zero A
  | succ n ih =>
    intro C _ A R hc hR
    obtain ⟨F, A₀, L⟩ := A
    cases A₀ with
    | snoc T p =>
      obtain ⟨hp, hT⟩ := hc
      have hN : (⟨F, .snoc T p, L⟩ : LSTower B (n + 1) C).TopNormal :=
        Bundle.isNormal_of_cuts (hp.mono hR)
      refine (isNormal_iff_blocks _).2 ⟨hN, ?_⟩
      have hl := lowerSk_label_of_topNormal _ hN
      refine ih _ (STower.FibreEquiv p) hT fun a b h => ?_
      rw [hl] at h
      exact Bundle.nonempty_equiv_of_skClassifier_obj_eq p L h

/-- **The cut-change criterion** (Wei `normal_last`, iterated): a labelled tower is normal if its
top labels change across every cut of the top bundle, and, at every lower level, the fibres of
the bundle above change across every cut. -/
theorem isNormal_of_lowerCuts {C : Type u₁} [Category.{v₁} C] {n : ℕ} (A : LSTower B n C)
    (h : A.tower.LowerCuts fun a b => A.label.obj a = A.label.obj b) : A.IsNormal :=
  isNormal_toSmall_iff.1 (isNormal_of_lowerCuts_aux.{u, max u₁ v₁} A.toSmall _ h
    fun a b e => by
      change AsSmall.up.obj (A.label.obj a) = AsSmall.up.obj (A.label.obj b) at e
      exact congrArg AsSmall.down.obj e)

end LSTower

namespace STower

variable {B : PartOrd.{u}}

lemma LowerCuts.mono : ∀ {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {R R' : F → F → Prop},
    T.LowerCuts R → (∀ a b, R' a b → R a b) → T.LowerCuts R'
  | _, _, base, _, _, _, _ => trivial
  | _, _, snoc _ _, _, _, h, hR => ⟨h.1.mono hR, h.2⟩

end STower

/-! ### Cuts of zigzags and of totalisations -/

namespace Zig

open Coord

variable {C : Type u₁} [Category.{v₁} C]

/-- **Cuts of a zigzag change `κ`**: every singular height has a regular neighbour with a
different value (Wei `CutChanges`). -/
def Cuts (Z : Zig C) {α : Sort*} (κ : Open Z.len → α) : Prop :=
  ∀ a : Open Z.len, a.dim = 0 → ∃ b, b < a ∧ κ b ≠ κ a

end Zig

namespace Bundle

open Coord

variable {E : Type} [PartialOrder E] {C : Type u₁} [Category.{v₁} C]

/-- **Cuts of the bundle of a family of zigzags** are read in the zigzags. -/
theorem cuts_ofLFunctor (M : E ⥤ Zig C)
    (R : Total ((M ⋙ Zig.incl) ⋙ LTBord.forget) → Total ((M ⋙ Zig.incl) ⋙ LTBord.forget) → Prop)
    (h : ∀ x (a : Open (M.obj x).len), a.dim = 0 → ∃ b, b < a ∧ ¬ R ⟨x, b⟩ ⟨x, a⟩) :
    (ofLFunctor (M ⋙ Zig.incl)).Cuts R := by
  rintro x ⟨⟨y, a⟩, rfl⟩ hs
  obtain ⟨b, hb, hne⟩ := h y a hs
  refine ⟨⟨⟨y, b⟩, rfl⟩, lt_of_le_of_ne ?_ ?_, hne⟩
  · exact ⟨le_rfl, (map_rel_refl ((M ⋙ Zig.incl) ⋙ LTBord.forget) y le_rfl b a).2 hb.le⟩
  · intro e
    have := congrArg (fun z : {e : Total ((M ⋙ Zig.incl) ⋙ LTBord.forget) // e.base = y} =>
      fibreIso ((M ⋙ Zig.incl) ⋙ LTBord.forget) y z) e
    exact hb.ne this

/-- Equivalent fibres of the bundle of a family of zigzags have equal lengths. -/
theorem len_eq_of_fibreEquiv (M : E ⥤ Zig C) {x y : E}
    (h : Nonempty ({f // (ofLFunctor (M ⋙ Zig.incl)).proj f = x} ≃
      {f // (ofLFunctor (M ⋙ Zig.incl)).proj f = y})) : (M.obj x).len = (M.obj y).len := by
  obtain ⟨e⟩ := h
  have e' : Fin (2 * (M.obj x).len + 1) ≃ Fin (2 * (M.obj y).len + 1) :=
    ((Coord.equivFin.symm.trans (fibreIso ((M ⋙ Zig.incl) ⋙ LTBord.forget) x).symm.toEquiv).trans
      e).trans ((fibreIso ((M ⋙ Zig.incl) ⋙ LTBord.forget) y).toEquiv.trans Coord.equivFin)
  have := Fin.equiv_iff_eq.1 ⟨e'⟩
  omega

end Bundle

namespace LSTower

open Coord

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **Cuts of a totalisation**: the cuts of the top zigzags change `R`, and the lower tower has
cuts across which the lengths of the zigzags change. -/
theorem lowerCuts_unLast (X : LSTower B n (Zig C)) (R : (unLast X).top → (unLast X).top → Prop)
    (h : ∀ x (a : Open (X.label.obj x).len), a.dim = 0 → ∃ b, b < a ∧ ¬ R ⟨x, b⟩ ⟨x, a⟩)
    (hX : X.tower.LowerCuts fun a b => (X.label.obj a).len = (X.label.obj b).len) :
    (unLast X).tower.LowerCuts R :=
  ⟨Bundle.cuts_ofLFunctor X.label R h, hX.mono fun _ _ e => Bundle.len_eq_of_fibreEquiv _ e⟩

end LSTower

/-! ### Parity and marking of zigzags -/

namespace Zig

open Coord

variable {C : Type u₁} [Category.{v₁} C]

/-- A singular height has a regular neighbour just below. -/
lemma Open.exists_pred {k : ℕ} (a : Open k) (ha : a.dim = 0) :
    ∃ b : Open k, b < a ∧ b.idx.val + 1 = a.idx.val := by
  rw [dim_eq_zero_iff] at ha
  simp only [Fin.val_one] at ha
  have := a.idx.isLt
  refine ⟨⟨⟨a.idx.val - 1, by omega⟩⟩, ?_, by simp only; omega⟩
  rw [lt_iff]
  refine ⟨?_, Or.inl (by simp only; omega)⟩
  change (1 + (a.idx.val - 1)) % 2 = 1
  omega

/-- **Alternating parity**: the values of `f` on the labels change parity at every step. -/
def Parity (Z : Zig C) (f : C → ℕ) (q : ℕ) : Prop :=
  ∀ c : Open Z.len, f (Z.label.obj c) % 2 = (c.idx.val + q) % 2

theorem Parity.cuts {Z : Zig C} {f : C → ℕ} {q : ℕ} (h : Z.Parity f q) :
    Z.Cuts fun c => f (Z.label.obj c) := fun a ha => by
  obtain ⟨b, hb, hab⟩ := Open.exists_pred a ha
  refine ⟨b, hb, fun e => ?_⟩
  have e' : f (Z.label.obj b) = f (Z.label.obj a) := e
  have h₁ := h a
  have h₂ := h b
  omega

/-- All labels satisfy `P`. -/
def AllLabels (Z : Zig C) (P : C → Prop) : Prop := ∀ c : Open Z.len, P (Z.label.obj c)

section Join

variable {s t u : C}

lemma Ends.join_label_obj_left (X : Ends s t) (Y : Ends t u) (c : Open (X.join Y).zig.len)
    (h : c.idx.val ≤ 2 * X.zig.len) :
    (X.join Y).zig.label.obj c = X.zig.label.obj (leftPos c h) :=
  concatObj_left X.zig Y.zig c h

lemma Ends.join_label_obj_right (X : Ends s t) (Y : Ends t u) (c : Open (X.join Y).zig.len)
    (h : 2 * X.zig.len ≤ c.idx.val) :
    (X.join Y).zig.label.obj c = Y.zig.label.obj (rightPos c h) :=
  concatObj_right X.zig Y.zig (X.top.trans Y.bot.symm) c h

theorem Ends.parity_join {X : Ends s t} {Y : Ends t u} {f : C → ℕ} {q q' : ℕ}
    (hX : X.zig.Parity f q) (hY : Y.zig.Parity f q') : (X.join Y).zig.Parity f q := fun c => by
  by_cases h : c.idx.val ≤ 2 * X.zig.len
  · rw [Ends.join_label_obj_left X Y c h]
    exact hX _
  · rw [Ends.join_label_obj_right X Y c (by omega)]
    have hs := hX (Open.reg (Fin.last X.zig.len))
    have hs' := hY (Open.reg 0)
    change f (X.zig.reg _) % 2 = _ at hs
    change f (Y.zig.reg _) % 2 = _ at hs'
    rw [X.top] at hs
    rw [Y.bot] at hs'
    simp only [Open.reg_val, Fin.val_last, Fin.val_zero] at hs hs'
    have := hY (rightPos c (by omega))
    have hidx : (rightPos c (by omega) : Open Y.zig.len).idx.val = c.idx.val - 2 * X.zig.len := rfl
    rw [hidx] at this
    omega

theorem Ends.allLabels_join {X : Ends s t} {Y : Ends t u} {P : C → Prop}
    (hX : X.zig.AllLabels P) (hY : Y.zig.AllLabels P) : (X.join Y).zig.AllLabels P := fun c => by
  by_cases h : c.idx.val ≤ 2 * X.zig.len
  · rw [Ends.join_label_obj_left X Y c h]; exact hX _
  · rw [Ends.join_label_obj_right X Y c (by omega)]; exact hY _

end Join

lemma parity_stationary {s : C} {f : C → ℕ} {q : ℕ} (h : f s % 2 = q % 2) :
    (Ends.stationary s).zig.Parity f q := fun c => by
  have : c.idx.val = 0 := by
    have := c.idx.isLt
    change _ < 2 * 0 + 1 at this
    omega
  change f s % 2 = _
  rw [this]
  simpa using h

lemma allLabels_stationary {s : C} {P : C → Prop} (h : P s) :
    (Ends.stationary s).zig.AllLabels P := fun _ => h

section Cone

open CategoryTheory.Limits

variable {s t V : C} (hV : IsTerminal V)

lemma cone_label_obj (c : Open 1) : (cone s t hV).zig.label.obj c = coneObj s t V c := rfl

lemma parity_cone {f : C → ℕ} {q : ℕ} (hs : f s % 2 = q % 2) (hc : f V % 2 = (1 + q) % 2)
    (ht : f t % 2 = q % 2) : (cone s t hV).zig.Parity f q := fun (c : Open 1) => by
  change f (coneObj s t V c) % 2 = _
  have := c.idx.isLt
  unfold coneObj
  split_ifs with h₀ h₁
  · rw [h₀]; simpa using hs
  · rw [h₁]; omega
  · have : c.idx.val = 2 := by omega
    rw [this]; omega

lemma allLabels_cone {P : C → Prop} (hs : P s) (hc : P V) (ht : P t) :
    (cone s t hV).zig.AllLabels P := fun (c : Open 1) => by
  change P (coneObj s t V c)
  unfold coneObj
  split_ifs
  exacts [hs, hc, ht]

/-- The cuts of a double cone: the apex differs from one of its ends. -/
lemma cuts_cone {α : Sort*} (f : C → α) (h : f s ≠ f V ∨ f t ≠ f V) :
    (cone s t hV).zig.Cuts fun c => f ((cone s t hV).zig.label.obj c) := fun (a : Open 1) ha => by
  have ha1 : a = Open.sing (0 : Fin 1) := by
    have ha : (1 + a.idx.val) % 2 = 0 := congrArg Fin.val ha
    have := a.idx.isLt
    rw [Open.ext_iff', Open.sing_val]
    simp only [Fin.val_zero]
    omega
  subst ha1
  rcases h with h | h
  · refine ⟨Open.reg (0 : Fin 2), (Open.reg_lt_sing (0 : Fin 1)).1, ?_⟩
    change f (coneObj s t V (Open.reg (0 : Fin 2))) ≠ f (coneObj s t V (Open.sing (0 : Fin 1)))
    simpa [coneObj, Open.reg_val, Open.sing_val] using h
  · refine ⟨Open.reg (1 : Fin 2), (Open.reg_lt_sing (0 : Fin 1)).2, ?_⟩
    change f (coneObj s t V (Open.reg (1 : Fin 2))) ≠ f (coneObj s t V (Open.sing (0 : Fin 1)))
    simpa [coneObj, Open.reg_val, Open.sing_val] using h

end Cone

/-- Marked intervals are marked: singular heights are labelled `true`, regular ones `false`. -/
lemma cuts_markedInterval (m : ℕ) :
    (markedInterval m).zig.Cuts (markedInterval m).zig.label.obj := fun a ha => by
  obtain ⟨b, hb, hab⟩ := Open.exists_pred a ha
  refine ⟨b, hb, ?_⟩
  rw [dim_eq_zero_iff] at ha
  simp only [Fin.val_one] at ha
  change markFun m b ≠ markFun m a
  simp only [markFun]
  intro e
  have h₁ : b.idx.val % 2 = 1 ↔ a.idx.val % 2 = 1 := by simpa using e
  omega

end Zig

/-! ### Transverse signatures of top cells of normal towers -/

namespace STower

variable {B : PartOrd.{u}}

lemma isCoarsening_restrictIncl {E F : PartOrd.{u}} (p : Bundle E F) {x : F} (hx : IsTop x) :
    (p.restrictIncl x).IsCoarsening :=
  (Bundle.HomOver.isCoarsening_iff _).2 ⟨fun _ h => h, fun _ t ht =>
    ⟨⟨t, hx t⟩, Subtype.ext ht, rfl⟩⟩

/-- **The local brace of a greatest cell is the whole tower**: rebased along the principal
down-set of the base, it coarsens onto the tower by the inclusion, a bijection. -/
theorem isCoarsening_rebase_localBraceOver : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F)
    (x : F), IsTop x → ∀ (b : B) (hb : T.proj x = b) (hbt : IsTop b),
    (rebase (OrderIso.iicOfIsTop hbt) (T.localBraceOver x b hb)).IsCoarsening T
      (OrderHom.iicVal x)
  | 0, _, snoc base q, x, hx, _, rfl, _ =>
    ⟨OrderHom.id, rfl, ⟨OrderHom.iicVal x, fun _ => rfl, fun _ _ _ h => h⟩, rfl,
      (Bundle.HomOver.isCoarsening_iff _).2 ⟨fun _ h => h, fun _ t ht =>
        ⟨⟨t, hx t⟩, ht, rfl⟩⟩⟩
  | _ + 1, _, snoc T q, x, hx, b, hb, hbt =>
    ⟨OrderHom.iicVal (q.proj x),
      isCoarsening_rebase_localBraceOver T (q.proj x) (q.isTop_proj hx) b hb hbt,
      q.restrictIncl x, rfl, isCoarsening_restrictIncl q hx⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **At a greatest cell of a normal tower the transverse signature is the dimension
signature**: the local brace is the whole tower, which is its own normal form. -/
theorem tdimSig_eq_of_isNormal (A : LSTower B (n + 1) C) (hA : A.IsNormal) {x : A.top}
    (hx : IsTop x) : A.tdimSig x = A.tower.dimSig x := by
  have hbt : IsTop (A.tower.proj x) := fun y => by
    obtain ⟨t, rfl⟩ := A.tower.proj_surjective y
    exact A.tower.proj.monotone (hx t)
  set L := A.localBraceOver x _ rfl
  let c : Coarsening (L.rebase (OrderIso.iicOfIsTop hbt)) A :=
    ⟨OrderHom.iicVal x, STower.isCoarsening_rebase_localBraceOver _ x hx _ rfl hbt, rfl⟩
  let R : Out L := ⟨A.rebase (OrderIso.iicOfIsTop hbt).symm,
    Coarsening.unrebase (A := L) (D := A) (OrderIso.iicOfIsTop hbt) c⟩
  have hR : IsTop R := (isTop_iff_isNormal_tgt R).2 (hA.rebase _)
  rw [A.tdimSig_eq_of_isTop x rfl hR]
  exact STower.dimSig_rebase _ _ _

/-- **For normal towers with a greatest cell of signature zero, singularities are tangles**
(Wei `cone_singularity_iff`). -/
theorem isSingularity_iff_of_isNormal {A : LSTower B (n + 1) Bool} (hA : A.IsNormal) {x : A.top}
    (hx : IsTop x) (hz : ∀ i, A.tower.dimSig x i = 0) (m : ℕ) :
    A.IsSingularity m ↔ A.IsTangle m := by
  refine ⟨fun h => h.1, fun h => ⟨h, x, hx, hz, ?_⟩⟩
  rw [A.tdimSig_eq_of_isNormal hA hx]
  simp [totalDim, hz]

end LSTower

/-! ### Apexes of totalisations -/

namespace LSTower

open Coord

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **A greatest cell of a totalisation**: a greatest position of the zigzag over a greatest
cell. -/
theorem isTop_unLast (X : LSTower B n (Zig C)) {x : X.top} (hx : IsTop x)
    (a : Open (X.label.obj x).len) (ha : ∀ b, b ≤ a) :
    IsTop (Bundle.Total.mk x a : (unLast X).top) := by
  rintro ⟨y, b⟩
  refine ⟨hx y, ?_⟩
  obtain ⟨d, hd⟩ := (((X.label ⋙ Zig.incl) ⋙ LTBord.forget).map
    (homOfLE (hx y))).isBordism.exists_rel_right b
  exact (((X.label ⋙ Zig.incl) ⋙ LTBord.forget).map (homOfLE (hx y))).isBordism.mono le_rfl
    (ha d) hd

/-- The dimension signature of a cell of a totalisation: that of its base, followed by the
dimension of its position. -/
theorem dimSig_unLast (X : LSTower B n (Zig C)) (x : X.top) (a : Open (X.label.obj x).len) :
    (unLast X).tower.dimSig (Bundle.Total.mk x a : (unLast X).top) =
      Fin.snoc (α := fun _ => Fin 2) (X.tower.dimSig x) a.dim := rfl

theorem dimSig_unLast_eq_zero (X : LSTower B n (Zig C)) {x : X.top}
    (hx : ∀ i, X.tower.dimSig x i = 0) {a : Open (X.label.obj x).len} (ha : a.dim = 0) :
    ∀ i, (unLast X).tower.dimSig (Bundle.Total.mk x a : (unLast X).top) i = 0 := fun i => by
  rw [dimSig_unLast]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; exact ha
  · rw [Fin.snoc_castSucc]; exact hx i

theorem dimSig_unLast_castSucc (X : LSTower B n (Zig C)) (x : X.top)
    (a : Open (X.label.obj x).len) (i : Fin n) :
    (unLast X).tower.dimSig (Bundle.Total.mk x a : (unLast X).top) i.castSucc =
      X.tower.dimSig x i := by
  rw [dimSig_unLast, Fin.snoc_castSucc]

end LSTower

/-! ### Normality of the critical double cones of the torus movie -/

noncomputable section

namespace Torus

open Zig Zig.Ends LSTower Coord

/-- The tower of a movie slab is the triple totalisation of its time diagram. -/
lemma tower_slab_eq {j k : ℕ} {s t : Lvl2 j k} (X : Ends s t) :
    Boundary.tower (slabBoundary s t) X =
      unLast ((unLast ((unLast ((⟨pointPoset.{0}, .base, (Functor.const _).obj X⟩ :
        LSTower pointPoset.{0} 0 (Cat.of (Ends s t))).mapLabel (Ends.forget s t))).mapLabel
          (Ends.forget (mi j) (mi k)))).mapLabel (Ends.forget false false)) := rfl

/-- **The cut-change criterion for movie slabs** (Wei `three_layers_normal`): the time diagram
changes the length of its planar pictures across every cut, each planar picture changes the
length of its marked intervals across every cut, and every marked interval appearing changes its
label across every cut. -/
theorem isNormal_slab {j k : ℕ} {s t : Lvl2 j k} (X : Ends s t)
    (h₁ : X.zig.Cuts fun a => (X.zig.label.obj a).zig.len)
    (h₂ : ∀ a, (X.zig.label.obj a).zig.Cuts
      fun b => ((X.zig.label.obj a).zig.label.obj b).zig.len)
    (h₃ : ∀ a b, ((X.zig.label.obj a).zig.label.obj b).zig.Cuts
      ((X.zig.label.obj a).zig.label.obj b).zig.label.obj) :
    (Boundary.tower (slabBoundary s t) X).IsNormal := by
  rw [tower_slab_eq]
  refine isNormal_of_lowerCuts _ (lowerCuts_unLast _ _ ?_
    (lowerCuts_unLast _ _ ?_ (lowerCuts_unLast _ _ ?_ trivial)))
  · rintro ⟨⟨_, a⟩, b⟩ c hc
    exact h₃ a b c hc
  · rintro ⟨_, a⟩ b hb
    exact h₂ a b hb
  · intro _ a ha
    exact h₁ a ha

/-- A marked interval. -/
def IsMI (Y : Lvl1) : Prop := ∃ m, Y = mi m

/-- The length of a level-one object. -/
abbrev len1 (Y : Lvl1) : ℕ := Y.zig.len

/-- The length of a planar picture. -/
abbrev len2 {j k : ℕ} (Y : Lvl2 j k) : ℕ := Y.zig.len

lemma parity_apex {j k : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0) :
    (Boundary.terminal (intervals j k)).1.zig.Parity len1 0 :=
  parity_cone _ (show j % 2 = 0 % 2 by omega) rfl (show k % 2 = 0 % 2 by omega)

lemma allLabels_apex (j k : ℕ) : (Boundary.terminal (intervals j k)).1.zig.AllLabels IsMI :=
  allLabels_cone _ ⟨j, rfl⟩ ⟨1, apex_pointEnds⟩ ⟨k, rfl⟩

lemma cuts_of_allLabels {j k : ℕ} (Y : Lvl2 j k) (hY : Y.zig.AllLabels IsMI) (b) :
    (Y.zig.label.obj b).zig.Cuts (Y.zig.label.obj b).zig.label.obj := by
  obtain ⟨m, hm⟩ := hY b
  rw [hm]
  exact cuts_markedInterval m

/-- **Normality of a critical double cone**: the ends of the apex are even, one end of the slab
is not a single critical height, and the ends are planar pictures of marked intervals with
alternating parity. -/
theorem isNormal_doubleCone_slab {j k : ℕ} {s t : Lvl2 j k} (hj : j % 2 = 0) (hk : k % 2 = 0)
    (hst : len2 s ≠ 1 ∨ len2 t ≠ 1) (hs : s.zig.Parity len1 0) (ht : t.zig.Parity len1 0)
    (hms : s.zig.AllLabels IsMI) (hmt : t.zig.AllLabels IsMI) :
    (Boundary.doubleCone (slabBoundary s t)).IsNormal := by
  refine isNormal_slab _ (cuts_cone _ len2 hst) ?_ ?_
  · exact allLabels_cone (P := fun Y : Lvl2 j k => Y.zig.Cuts fun b => len1 (Y.zig.label.obj b))
      _ hs.cuts (parity_apex hj hk).cuts ht.cuts
  · have key := @cuts_of_allLabels j k
    exact allLabels_cone (P := fun Y : Lvl2 j k =>
      ∀ b, (Y.zig.label.obj b).zig.Cuts (Y.zig.label.obj b).zig.label.obj) _
      (key _ hms) (key _ (allLabels_apex j k)) (key _ hmt)

/-! The planar pictures of the movie alternate in parity and consist of marked intervals. -/

lemma parity_emptySlice : emptySlice.zig.Parity len1 0 := parity_stationary rfl
lemma parity_strands : strands.zig.Parity len1 0 := parity_stationary rfl
lemma parity_cupPiece : cupPiece.zig.Parity len1 0 := parity_apex rfl rfl
lemma parity_capPiece : capPiece.zig.Parity len1 0 := parity_apex rfl rfl
lemma parity_circle : circle.zig.Parity len1 0 :=
  parity_join parity_cupPiece (parity_join parity_strands parity_capPiece)
lemma parity_exchange : exchange.zig.Parity len1 0 := parity_join parity_capPiece parity_cupPiece

lemma allLabels_emptySlice : emptySlice.zig.AllLabels IsMI := allLabels_stationary ⟨0, rfl⟩
lemma allLabels_strands : strands.zig.AllLabels IsMI := allLabels_stationary ⟨2, rfl⟩
lemma allLabels_circle : circle.zig.AllLabels IsMI :=
  allLabels_join (allLabels_apex 0 2) (allLabels_join allLabels_strands (allLabels_apex 2 0))
lemma allLabels_exchange : exchange.zig.AllLabels IsMI :=
  allLabels_join (allLabels_apex 2 0) (allLabels_apex 0 2)

/-- **The birth is normal.** -/
theorem isNormal_birth : birth.IsNormal :=
  isNormal_doubleCone_slab rfl rfl (Or.inl (by decide)) parity_emptySlice parity_circle
    allLabels_emptySlice allLabels_circle

/-- **The death is normal.** -/
theorem isNormal_death : death.IsNormal :=
  isNormal_doubleCone_slab rfl rfl (Or.inr (by decide)) parity_circle parity_emptySlice
    allLabels_circle allLabels_emptySlice

/-- **The split saddle is normal.** -/
theorem isNormal_splitSaddle : splitSaddle.IsNormal :=
  isNormal_doubleCone_slab rfl rfl (Or.inl (by decide)) parity_strands parity_exchange
    allLabels_strands allLabels_exchange

/-- **The merge saddle is normal.** -/
theorem isNormal_mergeSaddle : mergeSaddle.IsNormal :=
  isNormal_doubleCone_slab rfl rfl (Or.inr (by decide)) parity_exchange parity_strands
    allLabels_exchange allLabels_strands

/-- **The apex of a movie slab double cone**: a greatest cell, singular at every level. -/
theorem exists_apex_slab {j k : ℕ} (s t : Lvl2 j k) :
    ∃ x : (Boundary.doubleCone (slabBoundary s t)).top,
      IsTop x ∧ ∀ i, (Boundary.doubleCone (slabBoundary s t)).tower.dimSig x i = 0 := by
  let A₀ : LSTower pointPoset.{0} 0 (Cat.of (Ends s t)) :=
    ⟨pointPoset.{0}, .base, (Functor.const _).obj (Boundary.terminal (slabBoundary s t)).1⟩
  let A₁ := unLast (A₀.mapLabel (Ends.forget s t))
  let A₂ := unLast (A₁.mapLabel (Ends.forget (mi j) (mi k)))
  have h₀ : IsTop (PUnit.unit : pointPoset.{0}) := fun y => (Subsingleton.elim y _).le
  have h₁ := isTop_unLast (A₀.mapLabel (Ends.forget s t)) h₀ (Open.sing (0 : Fin 1)) Open.le_apex
  have h₂ := isTop_unLast (A₁.mapLabel (Ends.forget (mi j) (mi k))) h₁ (Open.sing (0 : Fin 1))
    Open.le_apex
  have h₃ := isTop_unLast (A₂.mapLabel (Ends.forget false false)) h₂ (Open.sing (0 : Fin 1))
    Open.le_apex
  have z₁ := dimSig_unLast_eq_zero (A₀.mapLabel (Ends.forget s t)) (x := PUnit.unit)
    (fun i => i.elim0) (Open.sing_dim (0 : Fin 1))
  have z₂ := dimSig_unLast_eq_zero (A₁.mapLabel (Ends.forget (mi j) (mi k))) z₁
    (Open.sing_dim (0 : Fin 1))
  have z₃ := dimSig_unLast_eq_zero (A₂.mapLabel (Ends.forget false false)) z₂
    (Open.sing_dim (0 : Fin 1))
  exact ⟨_, h₃, z₃⟩

/-- **The birth is a singularity exactly when it is a tangle** (Wei `cone_singularity_iff`). -/
theorem isSingularity_birth_iff (m : ℕ) : birth.IsSingularity m ↔ birth.IsTangle m :=
  have ⟨_, hx, hz⟩ := exists_apex_slab emptySlice circle
  isSingularity_iff_of_isNormal isNormal_birth hx hz m

/-- **The death is a singularity exactly when it is a tangle.** -/
theorem isSingularity_death_iff (m : ℕ) : death.IsSingularity m ↔ death.IsTangle m :=
  have ⟨_, hx, hz⟩ := exists_apex_slab circle emptySlice
  isSingularity_iff_of_isNormal isNormal_death hx hz m

/-- **The split saddle is a singularity exactly when it is a tangle.** -/
theorem isSingularity_splitSaddle_iff (m : ℕ) :
    splitSaddle.IsSingularity m ↔ splitSaddle.IsTangle m :=
  have ⟨_, hx, hz⟩ := exists_apex_slab strands exchange
  isSingularity_iff_of_isNormal isNormal_splitSaddle hx hz m

/-- **The merge saddle is a singularity exactly when it is a tangle.** -/
theorem isSingularity_mergeSaddle_iff (m : ℕ) :
    mergeSaddle.IsSingularity m ↔ mergeSaddle.IsTangle m :=
  have ⟨_, hx, hz⟩ := exists_apex_slab exchange strands
  isSingularity_iff_of_isNormal isNormal_mergeSaddle hx hz m

/-! ### The folds are not singularities -/

section Fold

open CategoryTheory.Limits

variable {D : Cat.{0, 0}} {V : D} (hV : IsTerminal V)

/-- The tower of height one of a time diagram. -/
abbrev timeTower {s t : D} (X : Ends s t) : LSTower pointPoset.{0} 1 D :=
  unLast ((⟨pointPoset.{0}, .base, (Functor.const _).obj X⟩ :
    LSTower pointPoset.{0} 0 (Cat.of (Ends s t))).mapLabel (Ends.forget s t))

/-- **A fold collapses**: the double cone from the terminal object to itself coarsens onto the
stationary zigzag. -/
noncomputable def foldCoarsening :
    Coarsening (timeTower (cone V V hV)) (timeTower (Ends.stationary V)) where
  toFun := ⟨fun e => ⟨e.base, Open.reg (0 : Fin 1)⟩, fun a b h =>
    ⟨h.1, (Bundle.map_rel_refl _ _ _ _ _).2 le_rfl⟩⟩
  isCoarsening := by
    refine ⟨OrderHom.id, rfl, ⟨_, fun _ => rfl, fun x s t _ => OneTrussStr.fLE_refl _ _⟩, rfl, ?_⟩
    refine (Bundle.HomOver.isCoarsening_iff _).2 ⟨fun _ _ => Open.reg_dim _, fun x t ht => ?_⟩
    obtain ⟨u, b⟩ := t
    have hb : ∀ c : Open 0, c = Open.reg (0 : Fin 1) := fun c => by
      rw [Open.ext_iff']
      have := c.idx.isLt
      simp only [Open.reg_val, Fin.val_zero]
      omega
    obtain rfl : u = x := ht
    obtain rfl := hb b
    exact ⟨⟨u, Open.reg (0 : Fin 2)⟩, rfl, rfl⟩
  label := by
    have hobj : ∀ c : Open 1, coneObj V V V c = V := fun c => by
      unfold coneObj; split_ifs <;> rfl
    fapply CategoryTheory.Functor.ext
    · rintro ⟨u, c⟩
      exact (hobj c).symm
    · rintro ⟨u, c⟩ ⟨u', c'⟩ f
      exact hV.hom_ext _ _

/-- The stationary slab at a planar double cone. -/
abbrev stationarySlab {j k : ℕ} (Y : Lvl2 j k) : LSTower pointPoset.{0} 3 Bool :=
  Boundary.tower (slabBoundary Y Y) (Ends.stationary Y)

/-- **A fold coarsens onto the stationary slab** (Wei `fold_normal_forms`): the time direction
of the double cone from a planar double cone to itself collapses. -/
noncomputable def foldSlabCoarsening (j k : ℕ) :
    Coarsening (Boundary.doubleCone (slabBoundary (Boundary.terminal (intervals j k)).1
      (Boundary.terminal (intervals j k)).1))
      (stationarySlab (Boundary.terminal (intervals j k)).1) :=
  Coarsening.unLast ((Coarsening.unLast
    ((foldCoarsening (Boundary.terminal (intervals j k)).2).mapLabel
      (Ends.forget (mi j) (mi k)))).mapLabel (Ends.forget false false))

/-- **The stationary slab at an even planar double cone is normal.** -/
theorem isNormal_stationarySlab {j k : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0) :
    (stationarySlab (Boundary.terminal (intervals j k)).1).IsNormal := by
  refine isNormal_slab _ (fun (a : Open 0) ha => ?_) (fun _ => (parity_apex hj hk).cuts)
    fun _ b => cuts_of_allLabels _ (allLabels_apex j k) b
  exfalso
  have := a.idx.isLt
  have ha : (1 + a.idx.val) % 2 = 0 := congrArg Fin.val ha
  omega

/-- Every cell of the stationary slab is regular in the time direction. -/
theorem dimSig_stationarySlab_zero {j k : ℕ} (Y : Lvl2 j k) (y : (stationarySlab Y).top) :
    (stationarySlab Y).tower.dimSig y 0 = 1 := by
  obtain ⟨⟨⟨u, a⟩, b⟩, c⟩ := y
  let A₀ : LSTower pointPoset.{0} 0 (Cat.of (Ends Y Y)) :=
    ⟨pointPoset.{0}, .base, (Functor.const _).obj (Ends.stationary Y)⟩
  let A₁ := unLast (A₀.mapLabel (Ends.forget Y Y))
  let A₂ := unLast (A₁.mapLabel (Ends.forget (mi j) (mi k)))
  have e₃ := dimSig_unLast_castSucc (A₂.mapLabel (Ends.forget false false))
    (Bundle.Total.mk (Bundle.Total.mk u a) b) c 0
  have e₂ := dimSig_unLast_castSucc (A₁.mapLabel (Ends.forget (mi j) (mi k)))
    (Bundle.Total.mk u a) b 0
  have e₁ := dimSig_unLast (A₀.mapLabel (Ends.forget Y Y)) u a
  have ha : a.dim = 1 := by
    have := a.idx.isLt
    change _ < 2 * 0 + 1 at this
    exact Fin.ext (by change (1 + a.idx.val) % 2 = 1; omega)
  refine e₃.trans (e₂.trans ((congrFun e₁ 0).trans ?_))
  change Fin.snoc (α := fun _ => Fin 2) _ a.dim (Fin.last 0) = 1
  rw [Fin.snoc_last]
  exact ha

/-- **The folds are not singularities** (Wei `fold_nonsingular`): the transverse signature
of the greatest cell is read in the stationary slab, where it is regular in time. -/
theorem not_isSingularity_fold {j k : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0) (m : ℕ) :
    ¬ (Boundary.doubleCone (slabBoundary (Boundary.terminal (intervals j k)).1
      (Boundary.terminal (intervals j k)).1)).IsSingularity m := by
  rintro ⟨-, x, hx, -, h0⟩
  set c := foldSlabCoarsening j k
  have hcx : IsTop (c.toFun x) := fun y => by
    obtain ⟨z, rfl⟩ := c.surjective y
    exact c.toFun.monotone (hx z)
  rw [← c.tdimSig_map x, tdimSig_eq_of_isNormal _ (isNormal_stationarySlab hj hk) hcx] at h0
  have h1 := dimSig_stationarySlab_zero _ (c.toFun x)
  have : 1 ≤ totalDim ((stationarySlab (Boundary.terminal (intervals j k)).1).tower.dimSig
      (c.toFun x)) := by
    unfold totalDim
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
    rw [h1]
    rfl
  omega

/-- **The cup fold is not a singularity.** -/
theorem not_isSingularity_cupFold (m : ℕ) : ¬ cupFold.IsSingularity m :=
  not_isSingularity_fold rfl rfl m

/-- **The cap fold is not a singularity.** -/
theorem not_isSingularity_capFold (m : ℕ) : ¬ capFold.IsSingularity m :=
  not_isSingularity_fold rfl rfl m

end Fold

end Torus

end

end FCT.Truss
