module

public import FCT.Tangle.RawClassifier
public import FCT.Tangle.FixedBoundary

/-!
# Recognition of fixed-boundary towers and terminality of the double cone (Wei Prop 4.22)

A **specification** `Zig.Spec n C D` (TT `FixedBoundaryTowers.EndsAtLevels`) prescribes, top
layer first, the two end objects `s t` of each classifier layer, and continues on `Ends s t`.
A functor `F : E ⥤ D` then reconstructs a fibrewise-open tower `Zig.Spec.tot K F` over `E`
(TT `totalise`), by forgetting the fixed ends of `F` and totalising, one layer at a time.  Its
basic properties: reconstruction commutes with pullback (`Spec.tot_pull`), is boundary raw
globular (`Spec.boundaryRawGlobular_tot`) and is injective up to isomorphism
(`Spec.tot_injective`, `Spec.pres_injective`).

Over a connected nonempty base, such as the point or the walking arrow, **boundary raw
globularity is being specified**, up to isomorphism (`Spec.boundaryRawGlobular_iff_exists_tot`,
TT `raw_iff_totalise`): peel the top layer with `LSTower.boundaryRawGlobular_succ_iff`, lift the
top classifier into `Ends s t` because its end labels are locally constant on a connected poset,
and recurse.  The sides of a tower specified with prescribed bottom ends `s t` are the inner
towers at `s` and `t` (`Spec.isom_side_tot_snoc`), which gives recognition at fixed inner ends
(`Spec.fixed_ends_iff`).

For iterated boundary conditions `B : Zig.Boundary n D` this gives the tower of an object,
`Zig.Boundary.tower B X`, in snoc form, and the double-cone tower `Zig.Boundary.doubleCone B`
(Constr 4.21).  Recognition of objects and bordisms of Def 4.20 (`Boundary.objects_iff`,
`Boundary.bordisms_iff`) and the terminality of the double cone among relative bordisms
(Prop 4.22: `Boundary.doubleCone_terminal`, `Boundary.doubleCone_terminal_of_raw`) follow.  W
states these with equalities of strict coordinate towers; natively towers are compared up to
labelled isomorphism (`LSTower.Isom`), and uniqueness of the relative bordism is uniqueness up to
isomorphism.

## Main declarations

* `Zig.Spec`, `Spec.tot`, `Spec.snoc`, `Spec.tot_pull`, `Spec.boundaryRawGlobular_tot`,
  `Spec.tot_injective`, `Spec.pres_injective`, `Spec.exists_snoc`.
* **`Spec.boundaryRawGlobular_iff_exists_tot`**, `Spec.isom_side_tot_snoc`,
  **`Spec.fixed_ends_iff`**.
* `Zig.Boundary.specification`, `Boundary.tower`, `Boundary.doubleCone`,
  `Boundary.tower_injective`.
* **`Boundary.objects_iff`**, **`Boundary.bordisms_iff`**.
* `Boundary.edge`, `Boundary.bordism`, `Boundary.Relative`, `Boundary.bordism_relative`.
* **`Boundary.doubleCone_terminal`**, **`Boundary.doubleCone_terminal_of_raw`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace LSTower

variable {E : PartOrd.{0}}

/-! ### Totalised last layers -/

/-- **The top classifier of a totalised last layer** is its labelling. -/
theorem topCl_unLast {n : ℕ} {C : Type*} [Category C] (X : LSTower E n (Zig C))
    (h : (unLast X).tower.IsFibOpen) : topCl (unLast X) h = X.label := by
  have e := lastLayer_unLast X h
  obtain ⟨F, T, M⟩ := X
  exact eq_of_heq (LSTower.mk.inj e).2.2

/-- Isomorphisms of totalised last layers come from isomorphisms of the last layers. -/
theorem isom_of_unLast {n : ℕ} {C : Type*} [Category C] {X Y : LSTower E n (Zig C)}
    (hX : X.tower.IsFibOpen) (hY : Y.tower.IsFibOpen) (h : Isom (unLast X) (unLast Y)) :
    Isom X Y := by
  obtain ⟨_, hc⟩ := h
  have h' := exists_isIso_lastLayer (isFibOpen_unLast hX) (isFibOpen_unLast hY) hc
  rwa [lastLayer_unLast, lastLayer_unLast] at h'

/-- **Totalising the last layer commutes with pullback**, up to isomorphism. -/
theorem isom_unLast_pull {E' : PartOrd.{0}} {n : ℕ} {C : Type} [Category.{0} C]
    (X : LSTower E n (Zig C)) (hX : X.tower.IsFibOpen) (G : E' →o E) :
    Isom ((unLast X).pull G) (unLast (X.pull G)) := by
  have h1 : (unLast X).tower.IsFibOpen := isFibOpen_unLast hX
  have h2 : (X.pull G).tower.IsFibOpen := STower.IsFibOpen.pull G hX
  refine (isIso_iff_clS_eq (STower.IsFibOpen.pull G h1) (isFibOpen_unLast h2)).2 ?_
  rw [clS_pull]
  change G.monotone.functor ⋙ clS n (lastLayer (unLast X) h1) (isFibOpen_lastLayer h1) =
    clS n (lastLayer (unLast (X.pull G)) (isFibOpen_unLast h2))
      (isFibOpen_lastLayer (isFibOpen_unLast h2))
  rw [clS_congr (lastLayer_unLast X h1) _ hX, clS_congr (lastLayer_unLast _ _) _ h2, clS_pull]

lemma boundaryRawGlobular_congr {N : ℕ} {C : Type*} [Category C] {A A' : LSTower E N C}
    (e : A = A') (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen) :
    A.BoundaryRawGlobular hA ↔ A'.BoundaryRawGlobular hA' := by
  subst e; rfl

/-- Isomorphic towers stay isomorphic at any other written height. -/
lemma Isom.castHeight {N M : ℕ} {C : Type*} [Category C] (h : N = M) {A A' : LSTower E N C}
    (hi : Isom A A') : Isom (A.castHeight h) (A'.castHeight h) := by
  subst h; exact hi

lemma castHeight_castHeight {N M K : ℕ} {C : Type*} [Category C] (h : N = M) (h' : M = K)
    (A : LSTower E N C) : (A.castHeight h).castHeight h' = A.castHeight (h.trans h') := by
  subst h h'; rfl

/-! ### Sides of totalised last layers -/

lemma side_congr {C : Type*} [Category C] {e : FrameEnd} {n k : ℕ} {A A' : LSTower E (n + 1 + k) C}
    (h : A = A') (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen) :
    side e n k A hA = side e n k A' hA' := by
  subst h; rfl

/-- **Top sides** are the last layer read at an end. -/
lemma side_zero_eq {C : Type} [Category.{0} C] (e : FrameEnd) {n : ℕ} (X : LSTower E (n + 1) C)
    (hX : X.tower.IsFibOpen) : side e n 0 X hX = (lastLayer X hX).mapLabel (Zig.endFun e) := by
  change (⟨_, _, _⟩ : LSTower E n C) = ⟨_, _, topCl X hX ⋙ Zig.endFun e⟩
  rw [topCl_comp_endFun]
  rfl

/-- The top side of a totalised last layer reads the labels at an end. -/
lemma side_unLast_zero {C : Type} [Category.{0} C] (e : FrameEnd) {n : ℕ}
    (Y : LSTower E n (Zig C)) (h : (unLast Y).tower.IsFibOpen) :
    side e n 0 (unLast Y) h = Y.mapLabel (Zig.endFun e) :=
  (side_zero_eq e _ h).trans (congrArg (mapLabel (Zig.endFun e)) (lastLayer_unLast Y h))

/-- **Sides commute with totalising the last layer**, up to isomorphism. -/
theorem isom_side_unLast {C : Type} [Category.{0} C] (e : FrameEnd) (n k : ℕ)
    (Y : LSTower E (n + 1 + k) (Zig C)) (hY : Y.tower.IsFibOpen) :
    Isom (side e n (k + 1) (unLast Y) (isFibOpen_unLast hY)) (unLast (side e n k Y hY)) := by
  have h := exists_isIso_unLast_lastLayer (side e n (k + 1) (unLast Y) (isFibOpen_unLast hY))
    (STower.isFibOpen_side _)
  have e₁ : unLast (lastLayer (side e n (k + 1) (unLast Y) (isFibOpen_unLast hY))
      (STower.isFibOpen_side _)) = unLast (side e n k Y hY) :=
    congrArg unLast ((lastLayer_side e n k _ _).trans
      (side_congr (lastLayer_unLast Y _) _ hY))
  exact e₁ ▸ h

lemma castHeight_unLast {C : Type*} [Category C] {m m' : ℕ} (h : m = m')
    (Y : LSTower E m (Zig C)) :
    (unLast Y).castHeight (congrArg Nat.succ h) = unLast (Y.castHeight h) := by
  subst h; rfl

lemma castHeight_mapLabel {C D : Type*} [Category C] [Category D] {m m' : ℕ} (h : m = m')
    (G : C ⥤ D) (Y : LSTower E m C) :
    (Y.mapLabel G).castHeight h = (Y.castHeight h).mapLabel G := by
  subst h; rfl

end LSTower

namespace Zig

/-! ### Fixed ends, prescribed inner first -/

/-- **Prescribed ends, top layer first** (TT `FixedBoundaryTowers.EndsAtLevels`): a
specification of height `n + 1` on `C` prescribes the two end objects `s t : C` of the top
classifier, and continues on `Ends s t`. -/
inductive Spec : ℕ → Cat.{0, 0} → Cat.{0, 0} → Type 1 where
  | done (C : Cat.{0, 0}) : Spec 0 C C
  | step {n : ℕ} {C D : Cat.{0, 0}} (s t : C) (K : Spec n (Cat.of (Ends s t)) D) :
      Spec (n + 1) C D

namespace Ends

variable {C : Type*} [Category C] {s t : C}

instance : (forget s t).Faithful where
  map_injective h := Ends.hom_ext h

lemma forget_obj_injective : Function.Injective (forget s t).obj := by
  rintro ⟨X, _, _⟩ ⟨Y, _, _⟩ (h : X = Y)
  subst h
  rfl

/-- **Lift a functor into zigzags** whose end labels are locally constant at `s` and `t`. -/
noncomputable def lift {P : Type*} [Preorder P] (M : P ⥤ Zig C) (hs : ∀ x, (M.obj x).reg 0 = s)
    (ht : ∀ x, (M.obj x).reg (Fin.last (M.obj x).len) = t) (hb : LSTower.IsLocConst (M ⋙ botEnd))
    (htp : LSTower.IsLocConst (M ⋙ topEnd)) : P ⥤ Ends s t where
  obj x := ⟨M.obj x, hs x, ht x⟩
  map f := ⟨M.map f, (hb (leOfHom f)).2, (htp (leOfHom f)).2⟩
  map_id x := hom_ext (M.map_id x)
  map_comp f g := hom_ext (M.map_comp f g)

lemma lift_comp_forget {P : Type*} [Preorder P] (M : P ⥤ Zig C) (hs : ∀ x, (M.obj x).reg 0 = s)
    (ht : ∀ x, (M.obj x).reg (Fin.last (M.obj x).len) = t) (hb : LSTower.IsLocConst (M ⋙ botEnd))
    (htp : LSTower.IsLocConst (M ⋙ topEnd)) : lift M hs ht hb htp ⋙ forget s t = M := rfl

lemma eqToHom_id_sandwich {X Y Z : C} (p : X = Y) (q : X = Z) (r : Y = Z) :
    eqToHom p = eqToHom q ≫ 𝟙 Z ≫ eqToHom r.symm := by
  subst p q; simp

/-- A functor into `Ends s t` has constant lower end `s`. -/
lemma comp_forget_endFun_lower {I : Type*} [Category I] (F : I ⥤ Ends s t) :
    F ⋙ forget s t ⋙ endFun .lower = (Functor.const I).obj s :=
  CategoryTheory.Functor.ext (fun x => (F.obj x).bot) fun _ y f =>
    (F.map f).2.1.trans (eqToHom_id_sandwich _ _ (F.obj y).bot)

/-- A functor into `Ends s t` has constant upper end `t`. -/
lemma comp_forget_endFun_upper {I : Type*} [Category I] (F : I ⥤ Ends s t) :
    F ⋙ forget s t ⋙ endFun .upper = (Functor.const I).obj t :=
  CategoryTheory.Functor.ext (fun x => (F.obj x).top) fun _ y f =>
    (F.map f).2.2.trans (eqToHom_id_sandwich _ _ (F.obj y).top)

end Ends

namespace Spec

/-- **The tower of a specified classifier** (TT `FixedBoundaryTowers.totalise`): totalise the
top layer of the tower of the lower specification, read through the forgetful functor. -/
noncomputable def tot {E : PartOrd.{0}} : {n : ℕ} → {C D : Cat.{0, 0}} → Spec n C D → (E ⥤ D) →
    LSTower E n C
  | _, _, _, .done _, F => ⟨E, .base, F⟩
  | _, _, _, .step s t K, F => LSTower.unLast ((tot K F).mapLabel (Ends.forget s t))

lemma isFibOpen_tot {E : PartOrd.{0}} : ∀ {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D)
    (F : E ⥤ D), (tot K F).tower.IsFibOpen
  | _, _, _, .done _, _ => trivial
  | _, _, _, .step _ _ K, F => LSTower.isFibOpen_unLast (isFibOpen_tot K F)

/-- **Prescribe the ends of the bottom layer** (TT `EndsAtLevels.snoc`). -/
noncomputable def snoc : {n : ℕ} → {C D : Cat.{0, 0}} → Spec n C D → (s t : D) →
    Spec (1 + n) C (Cat.of (Ends s t))
  | _, _, _, .done _, s, t => .step s t (.done _)
  | _, _, _, .step a b K, s, t => .step a b (K.snoc s t)

/-- Change the height of a specification along an equality. -/
def changeHeight {m n : ℕ} {C D : Cat.{0, 0}} (h : m = n) (K : Spec m C D) : Spec n C D := h ▸ K

lemma tot_changeHeight {E : PartOrd.{0}} {m n : ℕ} {C D : Cat.{0, 0}} (h : m = n) (K : Spec m C D)
    (F : E ⥤ D) : tot (changeHeight h K) F = (tot K F).castHeight h := by
  subst h; rfl

end Spec

namespace Spec

open LSTower

variable {E : PartOrd.{0}}

/-- **Reconstruction commutes with pullback**, up to isomorphism (TT `totalise_pull`). -/
theorem tot_pull {E' : PartOrd.{0}} (G : E' →o E) : ∀ {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D)
    (F : E ⥤ D), Isom ((tot K F).pull G) (tot K (G.monotone.functor ⋙ F))
  | _, _, _, .done _, _ => Isom.refl _
  | _, _, _, .step s t K, F =>
    (isom_unLast_pull _ (isFibOpen_tot K F) G).trans
      (exists_isIso_unLast (exists_isIso_mapLabel (Ends.forget s t) (tot_pull G K F)))

lemma isLocConst_forget_endFun {P : Type*} [Preorder P] {C : Type*} [Category C] {s t : C}
    (L : P ⥤ Ends s t) (fe : FrameEnd) : IsLocConst (L ⋙ Ends.forget s t ⋙ endFun fe) := by
  cases fe
  · exact fun a b h => ⟨_, (L.map (homOfLE h)).2.1⟩
  · exact fun a b h => ⟨_, (L.map (homOfLE h)).2.2⟩

/-- **Specified towers are boundary raw globular**, over any base (TT `totalise_raw`). -/
theorem boundaryRawGlobular_tot : ∀ {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D) (F : E ⥤ D),
    (tot K F).BoundaryRawGlobular (isFibOpen_tot K F)
  | _, _, _, .done _, _ => boundaryRawGlobular_zero _ _
  | _, _, _, .step s t K, F => by
    refine (boundaryRawGlobular_succ_iff _ _).2 ⟨?_, ?_⟩
    · rw [topRaw_iff_topCl]
      intro fe
      have e : topCl (tot (.step s t K) F) (isFibOpen_tot _ F) =
          (tot K F).label ⋙ Ends.forget s t :=
        topCl_unLast _ _
      rw [e]
      exact isLocConst_forget_endFun _ fe
    · refine (boundaryRawGlobular_congr (lastLayer_unLast _ _) _ (isFibOpen_tot K F)).2 ?_
      exact (boundaryRawGlobular_mapLabel_iff (Ends.forget s t) Ends.forget_obj_injective _ _).2
        (boundaryRawGlobular_tot K F)

/-- **Reconstruction is injective** up to isomorphism (TT `totalise_injective`). -/
theorem tot_injective : ∀ {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D) {F F' : E ⥤ D},
    Isom (tot K F) (tot K F') → F = F'
  | _, _, _, .done _, F, F', h =>
    clS_eq_of_isIso (A := ⟨E, .base, F⟩) (D := ⟨E, .base, F'⟩) trivial trivial h.choose_spec
  | _, _, _, .step s t K, F, F', h => by
    have : (Ends.forget s t : Cat.of (Ends s t) ⥤ _).Faithful := ⟨fun h => Ends.hom_ext h⟩
    exact tot_injective K (exists_isIso_of_mapLabel (Ends.forget s t) Ends.forget_obj_injective
      (isom_of_unLast (isFibOpen_tot K F) (isFibOpen_tot K F') h))

/-- A specified classifier over `E`: its target category, specification and functor. -/
abbrev Pres (E : PartOrd.{0}) (n : ℕ) (C : Cat.{0, 0}) :=
  Σ D : Cat.{0, 0}, Σ _ : Spec n C D, (E ⥤ D)

/-- The tower of a specified classifier. -/
noncomputable abbrev Pres.tot {n : ℕ} {C : Cat.{0, 0}} (R : Pres E n C) : LSTower E n C :=
  Spec.tot R.2.1 R.2.2

/-- **Over a nonempty base the tower determines its specification**, even the prescribed
ends (TT `presentation_injective`). -/
theorem pres_injective [Nonempty E] : ∀ {n : ℕ} {C : Cat.{0, 0}} (R R' : Pres E n C),
    Isom R.tot R'.tot → R = R'
  | 0, C, ⟨_, .done _, F⟩, ⟨_, .done _, F'⟩, h => by
    obtain rfl := tot_injective (.done C) h
    rfl
  | n + 1, C, ⟨_, .step s t K, F⟩, ⟨_, .step s' t' K', F'⟩, h => by
    have h₁ := isom_of_unLast (isFibOpen_tot K F) (isFibOpen_tot K' F') h
    obtain ⟨c, -⟩ := h₁
    obtain ⟨z, -⟩ := STower.proj_surjective (tot K F).tower (Classical.arbitrary E)
    have hz := Functor.congr_obj c.label z
    change ((tot K' F').label.obj (c.toFun z)).zig = ((tot K F).label.obj z).zig at hz
    have hs : s = s' := (((tot K' F').label.obj (c.toFun z)).bot.symm.trans
      ((congrArg (fun Z : Zig C => Z.reg 0) hz).trans ((tot K F).label.obj z).bot)).symm
    have ht : t = t' := (((tot K' F').label.obj (c.toFun z)).top.symm.trans
      ((congrArg (fun Z : Zig C => Z.reg (Fin.last Z.len)) hz).trans
        ((tot K F).label.obj z).top)).symm
    subst hs ht
    have : (Ends.forget s t : Cat.of (Ends s t) ⥤ _).Faithful := ⟨fun h => Ends.hom_ext h⟩
    have h₂ := exists_isIso_of_mapLabel (Ends.forget s t) Ends.forget_obj_injective
      (isom_of_unLast (isFibOpen_tot K F) (isFibOpen_tot K' F') h)
    have := pres_injective (C := Cat.of (Ends s t)) ⟨_, K, F⟩ ⟨_, K', F'⟩ h₂
    exact congrArg (fun R : Pres E n (Cat.of (Ends s t)) =>
      (⟨R.1, .step s t R.2.1, R.2.2⟩ : Pres E (n + 1) C)) this

/-- **Recognition over a connected base** (TT `raw_iff_totalise`): over a connected nonempty
base, a fibrewise-open tower is boundary raw globular exactly when it is specified, up to
isomorphism. -/
theorem exists_tot_of_boundaryRawGlobular [Nonempty E] (hE : IsConn E) :
    ∀ {n : ℕ} {C : Cat.{0, 0}} (A : LSTower E n C) (hA : A.tower.IsFibOpen),
      A.BoundaryRawGlobular hA → ∃ (D : Cat.{0, 0}) (K : Spec n C D) (F : E ⥤ D), Isom (tot K F) A
  | 0, C, ⟨_, .base, L⟩, _, _ => ⟨C, .done C, L, Isom.refl _⟩
  | n + 1, C, A, hA, h => by
    obtain ⟨htop, hlow⟩ := (boundaryRawGlobular_succ_iff A hA).1 h
    have hl := (topRaw_iff_topCl A hA).1 htop
    have hc : IsConn (lastLayer A hA).top := STower.isConn_top hE _ (isFibOpen_lastLayer hA)
    obtain ⟨z, -⟩ := STower.proj_surjective (lastLayer A hA).tower (Classical.arbitrary E)
    let M := topCl A hA
    let s := (M.obj z).reg 0
    let t := (M.obj z).reg (Fin.last (M.obj z).len)
    let L : (lastLayer A hA).top ⥤ Ends s t :=
      Ends.lift M (fun x => (hl .lower).obj_eq hc x z) (fun x => (hl .upper).obj_eq hc x z)
        (hl .lower) (hl .upper)
    let Y : LSTower E n (Cat.of (Ends s t)) :=
      ⟨_, (lastLayer A hA).tower, L⟩
    have : (Ends.forget s t : Cat.of (Ends s t) ⥤ _).Faithful := ⟨fun h => Ends.hom_ext h⟩
    have hY : Y.BoundaryRawGlobular (isFibOpen_lastLayer hA) :=
      (boundaryRawGlobular_mapLabel_iff (Ends.forget _ _) Ends.forget_obj_injective Y _).1 hlow
    obtain ⟨D, K, F, hK⟩ := exists_tot_of_boundaryRawGlobular hE Y _ hY
    exact ⟨D, .step _ _ K, F, Isom.trans
      (exists_isIso_unLast (exists_isIso_mapLabel (Ends.forget _ _) hK))
      (Isom.symm (exists_isIso_unLast_lastLayer A hA))⟩

/-- **Boundary raw globularity over a connected base** is being specified. -/
theorem boundaryRawGlobular_iff_exists_tot [Nonempty E] (hE : IsConn E) {n : ℕ} {C : Cat.{0, 0}}
    (A : LSTower E n C) (hA : A.tower.IsFibOpen) :
    A.BoundaryRawGlobular hA ↔ ∃ (D : Cat.{0, 0}) (K : Spec n C D) (F : E ⥤ D), Isom (tot K F) A :=
  ⟨exists_tot_of_boundaryRawGlobular hE A hA, fun ⟨_, K, F, h⟩ =>
    (boundaryRawGlobular_iff_of_isom (isFibOpen_tot K F) hA h).1 (boundaryRawGlobular_tot K F)⟩

/-- **The sides of a tower with prescribed bottom ends** (TT `bottomSection_snoc`): its side `e`
in direction `1` is the tower specified by the inner levels, read at the `e`-ends. -/
theorem isom_side_tot_snoc (e : FrameEnd) : ∀ {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D)
    (s t : D) (F : E ⥤ Ends s t),
    Isom ((side e 0 n (tot (K.snoc s t) F) (isFibOpen_tot (K.snoc s t) F)).castHeight
        (Nat.zero_add n))
      (tot K (F ⋙ Ends.forget s t ⋙ Zig.endFun e))
  | _, _, _, .done _, s, t, F => by
    have h := side_unLast_zero e (⟨E, .base, F ⋙ Ends.forget s t⟩ : LSTower E 0 _)
      (isFibOpen_tot (.step s t (.done _)) F)
    exact h ▸ Isom.refl _
  | n + 1, _, _, .step a b J, s, t, F => by
    have hZ := isFibOpen_tot (J.snoc s t) F
    have h₁ := isom_side_unLast e 0 n ((tot (J.snoc s t) F).mapLabel (Ends.forget a b)) hZ
    have h₂ := Isom.castHeight (congrArg Nat.succ (Nat.zero_add n)) h₁
    rw [castHeight_unLast (Nat.zero_add n)] at h₂
    have : (Ends.forget a b : Cat.of (Ends a b) ⥤ _).Faithful := ⟨fun h => Ends.hom_ext h⟩
    refine h₂.trans (exists_isIso_unLast ?_)
    change Isom (((side e 0 n (tot (J.snoc s t) F) hZ).mapLabel (Ends.forget a b)).castHeight _) _
    rw [castHeight_mapLabel]
    exact exists_isIso_mapLabel (Ends.forget a b) (isom_side_tot_snoc e J s t F)

/-- **Every specification of height `1 + n` prescribes the ends of a bottom layer** (TT
`outer_ends`). -/
theorem exists_snoc : ∀ {n : ℕ} {C : Cat.{0, 0}} (R : Pres E (1 + n) C),
    ∃ (D : Cat.{0, 0}) (K : Spec n C D) (s t : D) (F : E ⥤ Ends s t),
      R = ⟨_, K.snoc s t, F⟩
  | 0, C, ⟨_, .step s t (.done _), F⟩ => ⟨C, .done C, s, t, F, rfl⟩
  | n + 1, _, ⟨D, .step a b J, G⟩ => by
    obtain ⟨D', K, s, t, F, he⟩ := exists_snoc (n := n) (⟨D, J, G⟩ : Pres E (1 + n) _)
    exact ⟨D', .step a b K, s, t, F, congrArg (fun R : Pres E (1 + n) _ =>
      (⟨R.1, .step a b R.2.1, R.2.2⟩ : Pres E (1 + (n + 1)) _)) he⟩

/-- **Recognition at fixed inner ends** (TT `fixed_ends_iff`): over a connected nonempty base, a
boundary-raw-globular tower whose source and target are the towers specified by `K` at `s` and
`t` is specified by `K.snoc s t` and a unique functor into `Ends s t`. -/
theorem fixed_ends_iff [Nonempty E] (hE : IsConn E) {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D)
    (s t : D) (A : LSTower E (1 + n) C) (hA : A.tower.IsFibOpen) :
    (A.BoundaryRawGlobular hA ∧
      Isom ((source A hA).castHeight (Nat.zero_add n)) (tot K ((Functor.const E).obj s)) ∧
      Isom ((target A hA).castHeight (Nat.zero_add n)) (tot K ((Functor.const E).obj t))) ↔
      ∃! F : E ⥤ Ends s t, Isom (tot (K.snoc s t) F) A := by
  have hside : ∀ (e : FrameEnd) {D' : Cat.{0, 0}} (J : Spec n C D') (a b : D')
      (H : E ⥤ Ends a b), Isom (tot (J.snoc a b) H) A →
      Isom ((side e 0 n A hA).castHeight (Nat.zero_add n))
        (tot J (H ⋙ Ends.forget a b ⋙ Zig.endFun e)) := fun e _ J a b H h =>
    (Isom.castHeight _ (isom_side e 0 n hA (isFibOpen_tot (J.snoc a b) H) h.symm)).trans
      (isom_side_tot_snoc e J a b H)
  constructor
  · rintro ⟨hraw, hl, hr⟩
    obtain ⟨D', K', G, hG⟩ := exists_tot_of_boundaryRawGlobular hE A hA hraw
    obtain ⟨D'', J, a, b, H, hh⟩ := exists_snoc (⟨D', K', G⟩ : Pres E (1 + n) C)
    have hH : Isom (tot (J.snoc a b) H) A := by
      change Isom (Pres.tot ⟨_, J.snoc a b, H⟩) A
      rw [← hh]
      exact hG
    have hl' := hside .lower J a b H hH
    have hr' := hside .upper J a b H hH
    rw [Ends.comp_forget_endFun_lower] at hl'
    rw [Ends.comp_forget_endFun_upper] at hr'
    have hL : (⟨D'', J, (Functor.const E).obj a⟩ : Pres E n C) = ⟨D, K, (Functor.const E).obj s⟩ :=
      pres_injective _ _ (hl'.symm.trans hl)
    obtain rfl : D'' = D := congrArg Sigma.fst hL
    have hK : J = K := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj hL).2)
    subst hK
    have ha := Functor.congr_obj (tot_injective J (hl'.symm.trans hl)) (Classical.arbitrary E)
    have hb := Functor.congr_obj (tot_injective J (hr'.symm.trans hr)) (Classical.arbitrary E)
    change a = s at ha
    change b = t at hb
    subst ha hb
    exact ⟨H, hH, fun F hF => tot_injective _ (hF.trans hH.symm)⟩
  · rintro ⟨F, hF, -⟩
    refine ⟨(boundaryRawGlobular_iff_of_isom (isFibOpen_tot (K.snoc s t) F) hA hF).1
      (boundaryRawGlobular_tot (K.snoc s t) F), ?_, ?_⟩
    · have h := hside .lower K s t F hF
      rwa [Ends.comp_forget_endFun_lower] at h
    · have h := hside .upper K s t F hF
      rwa [Ends.comp_forget_endFun_upper] at h

end Spec

namespace Boundary

/-- **The specification of iterated boundary conditions**, read top layer first (TT
`DoubleConeComparison.specification`). -/
noncomputable def specification : {n : ℕ} → {D : Cat.{0, 0}} → Boundary n D → Spec n (Cat.of Bool) D
  | _, _, .point => .done _
  | _, _, .step (n := n) B s t => Spec.changeHeight (Nat.add_comm 1 n) ((specification B).snoc s t)

/-- **The tower** of an object of an iterated fixed-boundary category (TT
`DoubleConeTower.tower`): the open Boolean-labelled snoc tower over a point that it specifies. -/
noncomputable def tower {n : ℕ} {D : Cat.{0, 0}} (B : Boundary n D) (X : D) :
    LSTower pointPoset.{0} n Bool :=
  Spec.tot (specification B) ((Functor.const _).obj X)

/-- **The double-cone tower** (Wei Constr 4.21; TT `DoubleConeTower.doubleCone`): the tower of
the iterated double cone. -/
noncomputable def doubleCone {n : ℕ} {D : Cat.{0, 0}} (B : Boundary n D) :
    LSTower pointPoset.{0} n Bool :=
  tower B (terminal B).1

open LSTower

variable {n : ℕ} {D : Cat.{0, 0}}

lemma _root_.FCT.Truss.LSTower.functor_point_eq {C : Type*} [Category C]
    (G : pointPoset.{0} ⥤ C) : G = (Functor.const _).obj (G.obj PUnit.unit) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    obtain rfl : x = y := Subsingleton.elim _ _
    rw [Subsingleton.elim f (𝟙 x), G.map_id]
    simp

/-- **Fibres of a specified tower** are specified by the value at the point. -/
theorem _root_.FCT.Truss.Zig.Spec.isom_tot_pull_pointAt {m : ℕ} {C D' : Cat.{0, 0}}
    (K : Spec m C D') {E : PartOrd.{0}} (F : E ⥤ D') (p : E) :
    Isom ((Spec.tot K F).pull (pointAt p)) (Spec.tot K ((Functor.const _).obj (F.obj p))) := by
  refine (Spec.tot_pull (pointAt p) K F).trans ?_
  rw [functor_point_eq ((pointAt p).monotone.functor ⋙ F)]
  exact Isom.refl _

/-- **The tower determines the object** (TT `tower_injective`). -/
theorem tower_injective (B : Boundary n D) {X Y : D} (h : Isom (tower B X) (tower B Y)) : X = Y :=
  Functor.congr_obj (Spec.tot_injective _ h) PUnit.unit

lemma isom_of_castHeight {E : PartOrd.{0}} {C : Type*} [Category C] {N M : ℕ} (h : N = M)
    {A A' : LSTower E N C} (hi : Isom (A.castHeight h) (A'.castHeight h)) : Isom A A' := by
  subst h; exact hi

lemma boundaryRawGlobular_castHeight_iff {E : PartOrd.{0}} {C : Type} [Category.{0} C] {N M : ℕ}
    (h : N = M) (A : LSTower E N C) (hA : A.tower.IsFibOpen) :
    (A.castHeight h).BoundaryRawGlobular (IsFibOpen.castHeight h hA) ↔
      A.BoundaryRawGlobular hA := by
  subst h; rfl

/-- The specified tower of a successor boundary, read at height `1 + n`. -/
lemma tot_step_castHeight (B : Boundary n D) (s t : D) {E : PartOrd.{0}} (F : E ⥤ Ends s t) :
    (Spec.tot (specification (.step B s t)) F).castHeight (Nat.add_comm n 1) =
      Spec.tot ((specification B).snoc s t) F := by
  change (Spec.tot (Spec.changeHeight (Nat.add_comm 1 n) ((specification B).snoc s t)) F).castHeight
    _ = _
  rw [Spec.tot_changeHeight, castHeight_castHeight]
  exact castHeight_rfl _

lemma tower_step_castHeight (B : Boundary n D) (s t : D) (X : Ends s t) :
    (tower (.step B s t) X).castHeight (Nat.add_comm n 1) =
      Spec.tot ((specification B).snoc s t) ((Functor.const _).obj X) :=
  tot_step_castHeight B s t _

/-- **Recognition of objects** (Wei Def 4.20; TT `objects_iff`): a boundary-raw-globular tower
over the point whose source and target are the towers of `s` and `t` is the tower of a unique
object of `Ends s t`, up to isomorphism. -/
theorem objects_iff (B : Boundary n D) (s t : D) (A : LSTower pointPoset.{0} (1 + n) Bool)
    (hA : A.tower.IsFibOpen) :
    (A.BoundaryRawGlobular hA ∧
      Isom ((source A hA).castHeight (Nat.zero_add n)) (tower B s) ∧
      Isom ((target A hA).castHeight (Nat.zero_add n)) (tower B t)) ↔
      ∃! X : Ends s t, Isom ((tower (.step B s t) X).castHeight (Nat.add_comm n 1)) A := by
  refine (Spec.fixed_ends_iff isConn_pointPoset (specification B) s t A hA).trans ?_
  simp only [tower_step_castHeight]
  constructor
  · rintro ⟨F, hF, hu⟩
    refine ⟨F.obj PUnit.unit, ?_, fun Y hY => Functor.congr_obj (hu _ hY) PUnit.unit⟩
    rwa [functor_point_eq F] at hF
  · rintro ⟨X, hX, -⟩
    exact ⟨(Functor.const _).obj X, hX, fun G hG => Spec.tot_injective _ (hG.trans hX.symm)⟩

/-- A constant family of towers of `B` is specified by a constant functor. -/
lemma isom_const_tower (B : Boundary n D) (d : D) :
    Isom ((tower B d).const arrowPoset.{0})
      (Spec.tot (specification B) ((Functor.const _).obj d)) :=
  Spec.tot_pull (toPoint _) (specification B) ((Functor.const _).obj d)

/-- **Recognition of bordisms** (TT `bordisms_iff`): a boundary-raw-globular tower over the
walking arrow whose source and target are constant on the towers of `s` and `t` is specified by a
unique functor from the walking arrow into `Ends s t`, up to isomorphism. -/
theorem bordisms_iff (B : Boundary n D) (s t : D) (A : LSTower arrowPoset.{0} (1 + n) Bool)
    (hA : A.tower.IsFibOpen) :
    (A.BoundaryRawGlobular hA ∧
      Isom ((source A hA).castHeight (Nat.zero_add n)) ((tower B s).const arrowPoset) ∧
      Isom ((target A hA).castHeight (Nat.zero_add n)) ((tower B t).const arrowPoset)) ↔
      ∃! F : arrowPoset.{0} ⥤ Ends s t,
        Isom ((Spec.tot (specification (.step B s t)) F).castHeight (Nat.add_comm n 1)) A := by
  simp only [tot_step_castHeight]
  have h := Spec.fixed_ends_iff isConn_arrowPoset (specification B) s t A hA
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact h.1 ⟨h1, h2.trans (isom_const_tower B s), h3.trans (isom_const_tower B t)⟩
  · intro hF
    obtain ⟨h1, h2, h3⟩ := h.2 hF
    exact ⟨h1, h2.trans (isom_const_tower B s).symm, h3.trans (isom_const_tower B t).symm⟩

/-! ### The arrow diagram of a morphism -/

section Edge

variable {C : Type*} [Category C]

/-- The values of the arrow diagram of a morphism `X ⟶ Y`. -/
def edgeObj (X Y : C) (a : arrowPoset.{0}) : C := if a.down = 0 then X else Y

lemma strict_arrow {a b : arrowPoset.{0}} (h : a ≤ b) (e : a ≠ b) : a.down = 0 ∧ b.down = 1 := by
  have hn : a.down ≠ b.down := fun he => e (ULift.ext he)
  change a.down ≤ b.down at h
  constructor <;> apply Fin.ext <;> omega

/-- The arrows of the arrow diagram of a morphism. -/
noncomputable def edgeMap {X Y : C} (f : X ⟶ Y) {a b : arrowPoset.{0}} (h : a ≤ b) :
    edgeObj X Y a ⟶ edgeObj X Y b :=
  if e : a = b then eqToHom (congrArg (edgeObj X Y) e) else
    eqToHom (show edgeObj X Y a = X by simp [edgeObj, (strict_arrow h e).1]) ≫ f ≫
      eqToHom (show edgeObj X Y b = Y by simp [edgeObj, (strict_arrow h e).2]).symm

/-- **The arrow diagram** of a morphism, on the walking arrow (TT `edge`). -/
noncomputable def edge {X Y : C} (f : X ⟶ Y) : arrowPoset.{0} ⥤ C where
  obj := edgeObj X Y
  map g := edgeMap f (leOfHom g)
  map_id a := by simp [edgeMap]
  map_comp {a b c} g h := by
    by_cases e : a = b
    · subst b; simp [edgeMap]
    by_cases e' : b = c
    · subst c; simp [edgeMap]
    have h₁ := (strict_arrow (leOfHom g) e).2
    have h₂ := (strict_arrow (leOfHom h) e').1
    exact ((by decide : (1 : Fin 2) ≠ 0) (h₁.symm.trans h₂)).elim

lemma edge_map {X Y : C} (f : X ⟶ Y) : (edge f).map (homOfLE arrowPoset_le) = f := by
  simp only [edge, edgeMap]
  split_ifs with h
  · exact absurd (congrArg ULift.down h) (by decide)
  · exact Zig.eqToHom_conj_self _ _ _

end Edge

/-- **The bordism of a morphism** (TT `bordism`): the tower over the walking arrow specified by
its arrow diagram. -/
noncomputable def bordism (B : Boundary n D) {X Y : D} (f : X ⟶ Y) :
    LSTower arrowPoset.{0} n Bool :=
  Spec.tot (specification B) (edge f)

/-- **Relative bordisms** (Wei Def 4.20; TT `Relative`): fibrewise-open boundary-raw-globular
towers over the walking arrow with constant source and target on the towers of `s` and `t`, and
with given fibres at `0` and `1`, up to isomorphism. -/
def Relative (B : Boundary n D) (s t : D) (X Y : LSTower pointPoset.{0} (n + 1) Bool)
    (H : LSTower arrowPoset.{0} (n + 1) Bool) : Prop :=
  ∃ hH : H.tower.IsFibOpen, H.BoundaryRawGlobular hH ∧
    Isom ((source (H.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hH)).castHeight
      (Nat.zero_add n)) ((tower B s).const arrowPoset) ∧
    Isom ((target (H.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hH)).castHeight
      (Nat.zero_add n)) ((tower B t).const arrowPoset) ∧
    Isom (H.pull (pointAt ⟨0⟩)) X ∧ Isom (H.pull (pointAt ⟨1⟩)) Y

lemma Relative.of_isom {B : Boundary n D} {s t : D} {X X' Y : LSTower pointPoset.{0} (n + 1) Bool}
    {H : LSTower arrowPoset.{0} (n + 1) Bool} (h : Relative B s t X Y H) (hX : Isom X X') :
    Relative B s t X' Y H := by
  obtain ⟨hH, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hH, h1, h2, h3, h4.trans hX, h5⟩

/-- **The bordism of a morphism of `Ends s t` is relative** (TT `bordism_relative`). -/
theorem bordism_relative (B : Boundary n D) {s t : D} {X Y : Ends s t} (f : X ⟶ Y) :
    Relative B s t (tower (.step B s t) X) (tower (.step B s t) Y) (bordism (.step B s t) f) := by
  have hH := Spec.isFibOpen_tot (specification (.step B s t)) (edge f)
  obtain ⟨-, h2, h3⟩ := (bordisms_iff B s t _ (IsFibOpen.castHeight (Nat.add_comm n 1) hH)).2
    ⟨edge f, Isom.refl _, fun G hG => Spec.tot_injective _
      (isom_of_castHeight (Nat.add_comm n 1) hG)⟩
  have h4 := Spec.isom_tot_pull_pointAt (specification (.step B s t)) (edge f) ⟨0⟩
  have h5 := Spec.isom_tot_pull_pointAt (specification (.step B s t)) (edge f) ⟨1⟩
  exact ⟨hH, Spec.boundaryRawGlobular_tot _ _, h2, h3, h4, h5⟩

/-- **The double cone is terminal** (Wei Prop 4.22; TT `doubleCone_terminal`): the bordism of the
unique morphism into the iterated double cone is relative, and every relative bordism from the
tower of `X` to the double-cone tower is isomorphic to it. -/
theorem doubleCone_terminal (B : Boundary n D) {s t : D} (X : Ends s t) :
    Relative B s t (tower (.step B s t) X) (doubleCone (.step B s t))
        (bordism (.step B s t) ((terminal (.step B s t)).2.from X)) ∧
      ∀ H, Relative B s t (tower (.step B s t) X) (doubleCone (.step B s t)) H →
        Isom H (bordism (.step B s t) ((terminal (.step B s t)).2.from X)) := by
  refine ⟨bordism_relative B _, fun H hrel => ?_⟩
  obtain ⟨hH, hraw, hl, hr, hx, hv⟩ := hrel
  obtain ⟨F, hF, -⟩ := (bordisms_iff B s t (H.castHeight (Nat.add_comm n 1))
    (IsFibOpen.castHeight (Nat.add_comm n 1) hH)).1
    ⟨(boundaryRawGlobular_castHeight_iff _ H hH).2 hraw, hl, hr⟩
  have hFH := isom_of_castHeight _ hF
  have p0 := Spec.isom_tot_pull_pointAt (specification (.step B s t)) F (⟨0⟩ : arrowPoset.{0})
  have p1 := Spec.isom_tot_pull_pointAt (specification (.step B s t)) F (⟨1⟩ : arrowPoset.{0})
  have h0 : F.obj ⟨0⟩ = X :=
    tower_injective (.step B s t) (p0.symm.trans ((hFH.pull (pointAt ⟨0⟩)).trans hx))
  have h1 : F.obj ⟨1⟩ = (terminal (.step B s t)).1 :=
    tower_injective (.step B s t) (p1.symm.trans ((hFH.pull (pointAt ⟨1⟩)).trans hv))
  have ht : Limits.IsTerminal (F.obj ⟨1⟩) := h1 ▸ (terminal (.step B s t)).2
  have hFe : F = edge ((terminal (.step B s t)).2.from X) :=
    arrow_functor_ext h0 h1 (ht.hom_ext _ _)
  subst hFe
  exact hFH.symm

/-- **Terminality from the raw conditions** (Wei Prop 4.22; TT `doubleCone_terminal_of_raw`): a
boundary-raw-globular tower over the point with source and target the towers of `s` and `t` is
the tower of an object `X` of `Ends s t`, and the bordism of the unique morphism from `X` into the
double cone is, up to isomorphism, the unique relative bordism into the double-cone tower. -/
theorem doubleCone_terminal_of_raw (B : Boundary n D) (s t : D)
    (A : LSTower pointPoset.{0} (n + 1) Bool) (hA : A.tower.IsFibOpen)
    (hr : A.BoundaryRawGlobular hA)
    (hs : Isom ((source (A.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hA)).castHeight
      (Nat.zero_add n)) (tower B s))
    (ht : Isom ((target (A.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hA)).castHeight
      (Nat.zero_add n)) (tower B t)) :
    ∃ X : Ends s t, Isom (tower (.step B s t) X) A ∧
      Relative B s t A (doubleCone (.step B s t))
        (bordism (.step B s t) ((terminal (.step B s t)).2.from X)) ∧
      ∀ H, Relative B s t A (doubleCone (.step B s t)) H →
        Isom H (bordism (.step B s t) ((terminal (.step B s t)).2.from X)) := by
  obtain ⟨X, hX, -⟩ := (objects_iff B s t (A.castHeight (Nat.add_comm n 1))
    (IsFibOpen.castHeight (Nat.add_comm n 1) hA)).1
    ⟨(boundaryRawGlobular_castHeight_iff _ A hA).2 hr, hs, ht⟩
  have hXA := isom_of_castHeight _ hX
  obtain ⟨h1, h2⟩ := doubleCone_terminal B X
  exact ⟨X, hXA, h1.of_isom hXA, fun H hH => h2 H (hH.of_isom hXA.symm)⟩

end Boundary

end Zig

end FCT.Truss
