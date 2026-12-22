module

public import FCT.Truss.TowerRelabel
public import FCT.Tangle.Identities
public import FCT.Tangle.Splice

/-!
# Boundary raw globularity through the snoc classifier

The snoc classifier `LSTower.clS` of a fibrewise-open labelled tower commutes with pullback
(`LSTower.lastLayer_pull`, `LSTower.clS_pull`), so constancy and local raw triviality are read on
the classifier: over a nonempty base a tower is constant iff its classifier factors through the
point (`LSTower.isConst_iff_clS`), and over the walking arrow it is locally raw trivial iff the
classifier sends the arrow to an `eqToHom` (`LSTower.locallyRawTrivial_iff_clS`).

Boundary raw globularity (Def 4.14) is then checked one layer at a time, peeling the top bundle as
W does with `lastLayer` (TT `RecursiveRawGlobularity`): the top test `LSTower.TopRaw` asks that
the labels along the end sections of the top bundle be locally constant, which is to say that
the end labels of the top classifier are (`LSTower.topRaw_iff_topCl`), and
`LSTower.boundaryRawGlobular_succ_iff` (W `raw_succ_iff`) splits boundary raw globularity at
height `n + 1` into the top test and boundary raw globularity of the last layer.  Boundary raw
globularity is invariant under isomorphism and under relabelling along a faithful functor that is
injective on objects (`LSTower.boundaryRawGlobular_iff_of_isom`,
`LSTower.boundaryRawGlobular_mapLabel_iff`, W `raw_relabel_iff`).

Total posets of fibrewise-open towers over connected bases are connected
(`STower.isConn_top`), and sides are invariant under isomorphism (`LSTower.isom_side`), through
the last `k` layers of a tower (`LSTower.lastLayers`, `LSTower.lastLayers_side`).

## Main declarations

* `LSTower.lastLayer_pull`, `LSTower.clS_pull`.
* `LSTower.isConst_iff_clS`, `LSTower.locallyRawTrivial_iff_clS`.
* `LSTower.TopRaw`, `LSTower.topRaw_iff_topCl`, **`LSTower.boundaryRawGlobular_succ_iff`**.
* `LSTower.boundaryRawGlobular_iff_of_isom`, `LSTower.boundaryRawGlobular_mapLabel_iff`.
* `LSTower.IsConn`, `STower.isConn_top`, `LSTower.IsLocConst.obj_eq`.
* `LSTower.lastLayers`, `LSTower.isom_of_lastLayers`, **`LSTower.isom_side`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u w u₁ v₁ u₂ v₂

/-! ### Openness descends along coarsenings -/

namespace OneTrussStr

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S}

/-- **A coarsening of an open 1-truss is open**: the frame ends are regular and go to regular
elements below and above every singular element. -/
theorem IsOpen.of_isCoarsening {F : Hom X Y} (hF : F.IsCoarsening) (hX : X.IsOpen) :
    Y.IsOpen := by
  intro y hy
  obtain ⟨x, rfl⟩ := hF.2 y
  have h1 : X.dim X.fmin = 1 := X.dim_frameEnd hX .lower
  have h2 : X.dim X.fmax = 1 := X.dim_frameEnd hX .upper
  refine ⟨⟨F.toFun X.fmin, Y.fLT_of_fLE_of_ne (F.frame_mono (X.fmin_fLE x)) ?_⟩,
    ⟨F.toFun X.fmax, Y.fLT_of_fLE_of_ne (F.frame_mono (X.fLE_fmax x)) ?_⟩⟩
  · exact (Y.ne_of_dim_eq_zero_of_dim_eq_one hy (hF.1 _ h1)).symm
  · exact Y.ne_of_dim_eq_zero_of_dim_eq_one hy (hF.1 _ h2)

end OneTrussStr

namespace STower

variable {B : PartOrd.{u}}

/-- **Coarsenings of fibrewise-open towers are fibrewise open.** -/
theorem IsFibOpen.of_isCoarsening : ∀ {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'}, T.IsCoarsening T' f → T.IsFibOpen → T'.IsFibOpen
  | 0, _, _, base, base, _, _, _ => trivial
  | _ + 1, _, _, snoc _ _, snoc _ _, _, hf, hT => by
    obtain ⟨_, ha, _, -, hc⟩ := isCoarsening_snoc_iff.1 hf
    refine ⟨of_isCoarsening ha hT.1, fun x' => ?_⟩
    obtain ⟨x, rfl⟩ := ha.surjective x'
    exact (hT.2 x).of_isCoarsening (hc x)

/-- **Fibrewise openness descends along pullbacks by surjections.** -/
theorem IsFibOpen.of_pull : ∀ {k : ℕ} {E F E' : PartOrd.{u}} {U : STower E k F} {G : E' →o E},
    Function.Surjective G → (U.pull G).IsFibOpen → U.IsFibOpen
  | 0, _, _, _, base, _, _, _ => trivial
  | _ + 1, _, _, _, snoc U q, G, hG, h => by
    refine ⟨of_pull hG h.1, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := surjective_pullMap U hG x
    exact (h.2 z).of_iso (q.pullFibreTrussIso (pullMap U G) z).symm

end STower

/-! ### Frame ends of coordinate zigzags -/

namespace OneTrussStr

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S]

/-- **Isomorphisms preserve frame ends.** -/
lemma Iso.map_frameEnd {X : OneTrussStr T} {Y : OneTrussStr S} (e : X.Iso Y) (fe : FrameEnd) :
    e.toOrderIso (X.frameEnd fe) = Y.frameEnd fe := by
  cases fe
  · refine eq_fmin (X := Y) fun t => ?_
    have := (e.frame_iff X.fmin (e.toOrderIso.symm t)).2 (X.fmin_fLE _)
    rwa [OrderIso.apply_symm_apply] at this
  · refine eq_fmax (X := Y) fun t => ?_
    have := (e.frame_iff (e.toOrderIso.symm t) X.fmax).2 (X.fLE_fmax _)
    rwa [OrderIso.apply_symm_apply] at this

end OneTrussStr

namespace Zig

/-- The index of the regular end `fe` of a zigzag of length `k`. -/
def frameEndIdx (k : ℕ) : FrameEnd → Fin (k + 1)
  | .lower => 0
  | .upper => Fin.last k

open Coord in
/-- The frame ends of `Open k` are its first and last regular elements. -/
lemma frameEnd_str (k : ℕ) (fe : FrameEnd) :
    (Coord.str (2 * k + 1) 1).frameEnd fe = Open.reg (frameEndIdx k fe) := by
  cases fe
  · refine (OneTrussStr.eq_fmin (X := Coord.str (2 * k + 1) 1) fun t => ?_).symm
    rw [str_fLE]
    simp [Open.reg, frameEndIdx]
  · refine (OneTrussStr.eq_fmax (X := Coord.str (2 * k + 1) 1) fun t => ?_).symm
    rw [str_fLE]
    simp only [Open.reg, frameEndIdx, Fin.val_last]
    omega

variable {C : Type u₁} [Category.{v₁} C]

/-- **The end functors** of zigzags: the label of the first, or the last, regular element. -/
noncomputable def endFun : FrameEnd → Zig C ⥤ C
  | .lower => botEnd
  | .upper => topEnd

lemma endFun_obj (fe : FrameEnd) (X : Zig C) :
    (endFun fe).obj X = X.label.obj (Coord.Open.reg (frameEndIdx X.len fe)) := by
  cases fe <;> rfl

lemma eqToHom_conj_self {D : Type*} [Category D] {X Y : D} (p : X = X) (q : Y = Y)
    (f : X ⟶ Y) : eqToHom p ≫ f ≫ eqToHom q = f := by
  simp

/-- Cross labels of a labelled bordism conjugated by labelled isomorphisms. -/
lemma _root_.FCT.Truss.LBordism.crossLabel_ofIso_comp_ofIso {T' T S S' : Type*} [PartialOrder T']
    [PartialOrder T] [PartialOrder S] [PartialOrder S'] {X' : OneTrussStr T'} {X : OneTrussStr T}
    {Y : OneTrussStr S} {Y' : OneTrussStr S'} (e : X'.Iso X) (f : Y.Iso Y') {L' : T' ⥤ C}
    {L : T ⥤ C} {M : S ⥤ C} {M' : S' ⥤ C} (he : e.toOrderIso.monotone.functor ⋙ L = L')
    (hf : f.toOrderIso.monotone.functor ⋙ M' = M) {B : Bordism X Y} (F : LBordism B L M)
    {a : T'} {b : S'} (h : ((Bordism.ofIso e).comp (B.comp (Bordism.ofIso f))).rel a b)
    (h' : B.rel (e.toOrderIso a) (f.toOrderIso.symm b))
    (hb : M.obj (f.toOrderIso.symm b) = M'.obj b) :
    ((LBordism.ofIso e he).comp (F.comp (LBordism.ofIso f hf))).crossLabel h =
      eqToHom (Functor.congr_obj he a).symm ≫ F.crossLabel h' ≫ eqToHom hb := by
  have h₁ : (Bordism.ofIso e).rel a (e.toOrderIso a) := (Bordism.ofIso_rel _).2 le_rfl
  have h₃ : (Bordism.ofIso f).rel (f.toOrderIso.symm b) b :=
    (Bordism.ofIso_rel _).2 (le_of_eq (OrderIso.apply_symm_apply _ _))
  have h₂ : (B.comp (Bordism.ofIso f)).rel (e.toOrderIso a) b := ⟨_, h', h₃⟩
  rw [LBordism.comp_crossLabel _ _ h h₁ h₂, LBordism.comp_crossLabel _ _ h₂ h' h₃,
    LBordism.ofIso_crossLabel_self, LBordism.ofIso_crossLabel]
  have key : ∀ {u v : S'} (e : u = v) (huv : u ≤ v),
      M'.map (homOfLE huv) = eqToHom (congrArg M'.obj e) := by
    rintro u _ rfl huv
    exact map_homOfLE_refl _ _ _
  rw [key (OrderIso.apply_symm_apply _ _), eqToHom_trans]

/-- **Cross labels of a conjugated map of open labelled 1-trusses** are its cross labels at the
corresponding points. -/
lemma crossLabel_conj {P Q : LTBord.{0} C} (hP : P.truss.str.IsOpen) (hQ : Q.truss.str.IsOpen)
    (g : P ⟶ Q) {a : Coord.Open (ofOpen P hP).len} {b : Coord.Open (ofOpen Q hQ).len}
    (h : ((isoOfOpen P hP).inv ≫ g ≫ (isoOfOpen Q hQ).hom).1.rel a b)
    (h' : g.1.rel (hP.iso.symm.toOrderIso a) (hQ.iso.symm.toOrderIso b)) :
    ((isoOfOpen P hP).inv ≫ g ≫ (isoOfOpen Q hQ).hom).2.crossLabel h = g.2.crossLabel h' :=
  (LBordism.crossLabel_ofIso_comp_ofIso hP.iso.symm hQ.iso _ _ g.2 h h' rfl).trans
    (eqToHom_conj_self _ _ _)

lemma rel_end {X Y : Zig C} (g : X ⟶ Y) (fe : FrameEnd) :
    (Hom.bord g).rel (Coord.Open.reg (frameEndIdx X.len fe)) (Coord.Open.reg (frameEndIdx Y.len fe)) := by
  cases fe
  · exact Hom.rel_bot g
  · exact Hom.rel_top g

lemma endFun_map (fe : FrameEnd) {X Y : Zig C} (g : X ⟶ Y) :
    (endFun fe).map g = eqToHom (endFun_obj fe X) ≫ (Hom.lab g).crossLabel (rel_end g fe) ≫
      eqToHom (endFun_obj fe Y).symm := by
  cases fe <;> exact (eqToHom_conj_self _ _ _).symm

lemma eqToHom_sandwich {D : Type*} [Category D] {X₀ X₁ X₂ Y₂ Y₁ Y₀ : D} (a : X₀ = X₁)
    (b : X₁ = X₂) (g : X₂ ⟶ Y₂) (c : Y₂ = Y₁) (d : Y₁ = Y₀) (e : X₀ = X₂) (e' : Y₂ = Y₀) :
    eqToHom a ≫ (eqToHom b ≫ g ≫ eqToHom c) ≫ eqToHom d = eqToHom e ≫ g ≫ eqToHom e' := by
  subst a b c d
  simp

lemma map_homOfLE_congr {P : Type*} [Preorder P] (L : P ⥤ C) {u u' v v' : P} (hu : u = u')
    (hv : v = v') (h₁ : u ≤ v) (h₂ : u' ≤ v') :
    L.map (homOfLE h₁) =
      eqToHom (congrArg L.obj hu) ≫ L.map (homOfLE h₂) ≫ eqToHom (congrArg L.obj hv).symm := by
  subst hu hv
  simp

end Zig

namespace Bundle

variable {C : Type u₁} [Category.{v₁} C] {X E : Type} [PartialOrder X] [PartialOrder E]

/-- **The end labels of the classifier of a bundle** with open fibres are the labels along its end
sections. -/
theorem ofOpenFunctor_comp_endFun (p : Bundle X E) (L : E ⥤ C) (ho : ∀ x, (p.fibre x).IsOpen)
    (fe : FrameEnd) :
    Zig.ofOpenFunctor (p.toLFunctor L) ho ⋙ Zig.endFun fe =
      (p.endSec ho fe).monotone.functor ⋙ L := by
  have hpt : ∀ x, (ho x).iso.symm.toOrderIso
      (Coord.Open.reg (Zig.frameEndIdx ((p.fibre x).card / 2) fe)) = (p.fibre x).frameEnd fe :=
    fun x => by
    rw [← Zig.frameEnd_str]
    exact OneTrussStr.Iso.map_frameEnd _ fe
  refine CategoryTheory.Functor.ext (fun x => (Zig.endFun_obj fe _).trans
    (congrArg (fun s : {e : E // p.proj e = x} => L.obj s.1) (hpt x))) fun x y f => ?_
  have h' : ((p.toLFunctor L).map f).1.rel
      ((ho x).iso.symm.toOrderIso (Coord.Open.reg (Zig.frameEndIdx ((p.fibre x).card / 2) fe)))
      ((ho y).iso.symm.toOrderIso (Coord.Open.reg (Zig.frameEndIdx ((p.fibre y).card / 2) fe))) := by
    refine (p.arrowBordism_rel (leOfHom f)).2 ?_
    rw [hpt, hpt]
    exact (p.endSec ho fe).monotone (leOfHom f)
  have hc : (Zig.Hom.lab ((Zig.ofOpenFunctor (p.toLFunctor L) ho).map f)).crossLabel
      (Zig.rel_end _ fe) = L.map (homOfLE ((p.arrowBordism_rel (leOfHom f)).1 h')) :=
    (Zig.crossLabel_conj (ho x) (ho y) ((p.toLFunctor L).map f) _ h').trans
      (p.arrowLBordism_crossLabel L _ h')
  refine (Zig.endFun_map fe _).trans ?_
  rw [hc, Zig.map_homOfLE_congr L (congrArg Subtype.val (hpt x)) (congrArg Subtype.val (hpt y)) _
    ((p.endSec ho fe).monotone (leOfHom f))]
  exact Zig.eqToHom_sandwich _ _ _ _ _ _ _

end Bundle

/-! ### The snoc classifier commutes with pullback -/

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C]

/-- **The last layer commutes with pullback.** -/
theorem lastLayer_pull {E E' : PartOrd.{0}} {n : ℕ} (A : LSTower E (n + 1) C)
    (hA : A.tower.IsFibOpen) (G : E' →o E) :
    lastLayer (A.pull G) (STower.IsFibOpen.pull G hA) = (lastLayer A hA).pull G := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with
  | snoc T p =>
    change (⟨_, T.pull G, topCl (LSTower.pull ⟨F, .snoc T p, L⟩ G) _⟩ : LSTower E' n (Zig C)) =
      ⟨_, T.pull G, _⟩
    congr 1
    exact Zig.ofOpenFunctor_eq _ _ _ _ (Bundle.pullbackLFunctorIso p (STower.pullMap T G) L)
      fun x => LTBord.isStrict_isoOfIso _ _

/-- **The snoc classifier commutes with pullback.** -/
theorem clS_pull {E E' : PartOrd.{0}} {C : Type w} [Category.{w} C] : ∀ (n : ℕ)
    (A : LSTower E n C) (hA : A.tower.IsFibOpen) (G : E' →o E),
    clS n (A.pull G) (STower.IsFibOpen.pull G hA) = G.monotone.functor ⋙ clS n A hA
  | 0, ⟨_, .base, _⟩, _, _ => rfl
  | n + 1, A, hA, G =>
    (clS_congr (lastLayer_pull A hA G) _
      (STower.IsFibOpen.pull G (isFibOpen_lastLayer hA))).trans
      (clS_pull (C := Zig C) n _ _ G)

/-! ### Constancy through the classifier -/

/-- **A family over a nonempty base is constant iff its classifier factors through the point.** -/
theorem isConst_iff_clS {E : PartOrd.{0}} [Nonempty E] {n : ℕ} {C : Type w} [Category.{w} C]
    (A : LSTower E n C) (hA : A.tower.IsFibOpen) :
    A.IsConst ↔
      ∃ L₀ : pointPoset.{0} ⥤ ZIter' n C, clS n A hA = (toPoint E).monotone.functor ⋙ L₀ := by
  have hs : Function.Surjective (toPoint E) := fun _ => ⟨Classical.arbitrary E, rfl⟩
  constructor
  · rintro ⟨F, c, hc⟩
    have hD := STower.IsFibOpen.of_isCoarsening c.isCoarsening hA
    have hF : F.tower.IsFibOpen := STower.IsFibOpen.of_pull hs hD
    exact ⟨clS n F hF, (clS_eq_of_isIso hA hD hc).trans (clS_pull n F hF (toPoint E))⟩
  · rintro ⟨L₀, h⟩
    have hF := isFibOpen_totS n L₀
    refine ⟨totS n L₀, (isIso_iff_clS_eq hA (STower.IsFibOpen.pull (toPoint E) hF)).2 ?_⟩
    rw [h, clS_pull, clS_totS]
    exact hF

instance : Nonempty (arrowPoset.{u} : Type u) := ⟨⟨0⟩⟩

/-- The two points of the walking arrow. -/
lemma arrowPoset_cases (a : arrowPoset.{0}) : a = ⟨0⟩ ∨ a = ⟨1⟩ := by
  obtain ⟨a⟩ := a
  rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with h | h <;> simp_all

lemma arrowPoset_le : (⟨0⟩ : arrowPoset.{0}) ≤ ⟨1⟩ := Fin.zero_le _

/-- **Functors out of the walking arrow are determined by their arrow.** -/
lemma arrow_functor_ext {D : Type*} [Category D] {F G : arrowPoset.{0} ⥤ D}
    (h0 : F.obj ⟨0⟩ = G.obj ⟨0⟩) (h1 : F.obj ⟨1⟩ = G.obj ⟨1⟩)
    (h : F.map (homOfLE arrowPoset_le) =
      eqToHom h0 ≫ G.map (homOfLE arrowPoset_le) ≫ eqToHom h1.symm) : F = G := by
  have he : ∀ a, F.obj a = G.obj a := fun a => by
    rcases arrowPoset_cases a with rfl | rfl
    · exact h0
    · exact h1
  refine CategoryTheory.Functor.ext he fun a b g => ?_
  rcases arrowPoset_cases a with rfl | rfl <;> rcases arrowPoset_cases b with rfl | rfl
  · rw [Subsingleton.elim g (𝟙 _), F.map_id, G.map_id]; simp
  · rw [Subsingleton.elim g (homOfLE arrowPoset_le)]; exact h
  · exact absurd (leOfHom g) (by decide)
  · rw [Subsingleton.elim g (𝟙 _), F.map_id, G.map_id]; simp

lemma eqToHom_id_eqToHom {D : Type*} [Category D] {X Y Z : D} (a : X = Y) (b : Y = Z)
    (c : X = Z) : eqToHom a ≫ 𝟙 Y ≫ eqToHom b = eqToHom c := by
  simp

/-- **Along an arrow, a functor factors through the point iff the arrow goes to an identity.** -/
theorem factors_arrowMap_iff {E : PartOrd.{0}} {D : Type*} [Category D] (M : E ⥤ D) {x y : E}
    (h : x ≤ y) :
    (∃ L₀ : pointPoset.{0} ⥤ D,
      (arrowMap h).monotone.functor ⋙ M = (toPoint arrowPoset).monotone.functor ⋙ L₀) ↔
      ∃ e : M.obj x = M.obj y, M.map (homOfLE h) = eqToHom e := by
  constructor
  · rintro ⟨L₀, hL⟩
    have e0 := Functor.congr_obj hL ⟨0⟩
    have e1 := Functor.congr_obj hL ⟨1⟩
    refine ⟨e0.trans e1.symm, ?_⟩
    have hm := Functor.congr_hom hL (homOfLE arrowPoset_le)
    simp only [Functor.comp_map] at hm
    have hp : (toPoint arrowPoset).monotone.functor.map (homOfLE arrowPoset_le) = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [hp, L₀.map_id] at hm
    have hh : M.map (homOfLE h) =
        M.map ((arrowMap h).monotone.functor.map (homOfLE arrowPoset_le)) := rfl
    exact hh.trans (hm.trans (eqToHom_id_eqToHom _ _ _))
  · rintro ⟨e, he⟩
    refine ⟨(Functor.const _).obj (M.obj x), arrow_functor_ext rfl e.symm ?_⟩
    change M.map (homOfLE h) = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    exact he.trans (eqToHom_id_eqToHom _ _ _).symm

/-- **Local raw triviality through the classifier**: the classifier sends the arrow to an
identity. -/
theorem locallyRawTrivial_iff_clS {E : PartOrd.{0}} {k : ℕ} {C : Type w} [Category.{w} C]
    (U : LSTower E k C) (hU : U.tower.IsFibOpen) {x y : E} (h : x ≤ y) :
    U.LocallyRawTrivial h ↔
      ∃ e : (clS k U hU).obj x = (clS k U hU).obj y, (clS k U hU).map (homOfLE h) = eqToHom e := by
  unfold LocallyRawTrivial
  rw [isConst_iff_clS (E := arrowPoset.{0}) _ (STower.IsFibOpen.pull _ hU), clS_pull]
  exact factors_arrowMap_iff _ h

/-! ### Boundary raw globularity, one layer at a time -/

/-- A functor out of a preorder is **locally constant** if it sends every arrow to an identity. -/
def IsLocConst {P : Type*} [Preorder P] {D : Type*} [Category D] (F : P ⥤ D) : Prop :=
  ∀ ⦃a b : P⦄ (h : a ≤ b), ∃ e : F.obj a = F.obj b, F.map (homOfLE h) = eqToHom e

/-- **The end labels of the top classifier** are the labels along the end sections of the top
bundle. -/
theorem topCl_comp_endFun {B : PartOrd.{0}} {n : ℕ} (A : LSTower B (n + 1) C)
    (hA : A.tower.IsFibOpen) (fe : FrameEnd) :
    topCl A hA ⋙ Zig.endFun fe =
      (A.tower.topBundle.endSec (isOpen_topBundle hA) fe).monotone.functor ⋙ A.label :=
  Bundle.ofOpenFunctor_comp_endFun _ _ _ fe

/-- **The top test**: the labels along both end sections of the top bundle are locally
constant. -/
def TopRaw {B : PartOrd.{0}} {n : ℕ} (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) : Prop :=
  ∀ fe, IsLocConst ((A.tower.topBundle.endSec (isOpen_topBundle hA) fe).monotone.functor ⋙ A.label)

/-- The top test reads the end labels of the top classifier. -/
theorem topRaw_iff_topCl {B : PartOrd.{0}} {n : ℕ} (A : LSTower B (n + 1) C)
    (hA : A.tower.IsFibOpen) : TopRaw A hA ↔ ∀ fe, IsLocConst (topCl A hA ⋙ Zig.endFun fe) := by
  simp only [TopRaw, topCl_comp_endFun]

variable {B : PartOrd.{0}}

/-- **Boundary raw globularity at the top level is the top test.** -/
theorem boundaryRawAt_zero_iff {n : ℕ} {C : Type w} [Category.{w} C] (A : LSTower B (n + 1 + 0) C)
    (hA : A.tower.IsFibOpen) : BoundaryRawAt n 0 A hA ↔ TopRaw A hA := by
  simp only [BoundaryRawAt, locallyRawTrivial_iff_clS (upperPart 0 A)
    (STower.IsFibOpen.upperPart hA)]
  rfl

/-- **The level shift**: below the top level, the raw tests are those of the last layer. -/
theorem boundaryRawAt_succ_iff {n r : ℕ} {C : Type w} [Category.{w} C]
    (A : LSTower B (n + 1 + (r + 1)) C) (hA : A.tower.IsFibOpen) :
    BoundaryRawAt n (r + 1) A hA ↔
      BoundaryRawAt n r (lastLayer A hA) (isFibOpen_lastLayer hA) := by
  simp only [BoundaryRawAt, locallyRawTrivial_iff_clS (upperPart (r + 1) A)
    (STower.IsFibOpen.upperPart hA), locallyRawTrivial_iff_clS (upperPart r (lastLayer A hA))
    (STower.IsFibOpen.upperPart (isFibOpen_lastLayer hA))]
  rfl

/-- In height zero there is nothing to test. -/
theorem boundaryRawGlobular_zero {C : Type w} [Category.{w} C] (A : LSTower B 0 C)
    (hA : A.tower.IsFibOpen) : A.BoundaryRawGlobular hA :=
  fun _ _ h => absurd h (by omega)

/-- **Boundary raw globularity, one layer at a time** (Wei `raw_succ_iff`). -/
theorem boundaryRawGlobular_succ_iff {n : ℕ} {C : Type w} [Category.{w} C]
    (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    A.BoundaryRawGlobular hA ↔
      TopRaw A hA ∧ (lastLayer A hA).BoundaryRawGlobular (isFibOpen_lastLayer hA) := by
  constructor
  · intro h
    refine ⟨(boundaryRawAt_zero_iff A hA).1 (h n 0 rfl), fun j r e => ?_⟩
    subst e
    exact (boundaryRawAt_succ_iff A hA).1 (h j (r + 1) rfl)
  · rintro ⟨ht, hl⟩ j r e
    cases r with
    | zero =>
      obtain rfl : n = j := by omega
      exact (boundaryRawAt_zero_iff A hA).2 ht
    | succ r =>
      obtain rfl : n = j + 1 + r := by omega
      exact (boundaryRawAt_succ_iff A hA).2 (hl j r rfl)

/-! ### Invariance under isomorphism and relabelling -/

lemma isLocConst_comp_iff {P Q : Type*} [Preorder P] [Preorder Q] {D : Type*} [Category D]
    (f : P →o Q) (g : Q →o P) (hfg : ∀ q, f (g q) = q) (M : Q ⥤ D) :
    IsLocConst (f.monotone.functor ⋙ M) ↔ IsLocConst M := by
  constructor
  · intro h q q' hq
    obtain ⟨e, he⟩ := h (g.monotone hq)
    have key : ∀ {u v : Q} (hu : u = q) (hv : v = q') (huv : u ≤ v),
        (∃ e, M.map (homOfLE huv) = eqToHom e) → ∃ e, M.map (homOfLE hq) = eqToHom e := by
      rintro u v rfl rfl huv h
      exact h
    exact key (hfg q) (hfg q') _ ⟨e, he⟩
  · intro h p p' hp
    exact h (f.monotone hp)

/-- **The top test is invariant under isomorphism.** -/
theorem topRaw_iff_of_isIso {n : ℕ} {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) {c : Coarsening A D} (hc : c.IsIso) :
    TopRaw A hA ↔ TopRaw D hD := by
  obtain ⟨d, hcd, hdc⟩ := hc
  obtain ⟨c'⟩ := exists_coarsening_lastLayer hA hD c d fun e =>
    congrArg (fun k : Coarsening A A => k.toFun e) hcd
  obtain ⟨d'⟩ := exists_coarsening_lastLayer hD hA d c fun e =>
    congrArg (fun k : Coarsening D D => k.toFun e) hdc
  have h1 : ∀ q, c'.toFun (d'.toFun q) = q := fun q =>
    congrArg (fun k : Coarsening _ _ => k.toFun q) (Coarsening.eq_id (d'.comp c'))
  rw [topRaw_iff_topCl, topRaw_iff_topCl]
  refine forall_congr' fun fe => ?_
  have hl : c'.toFun.monotone.functor ⋙ topCl D hD = topCl A hA := c'.label
  rw [← hl]
  exact isLocConst_comp_iff c'.toFun d'.toFun h1 (topCl D hD ⋙ Zig.endFun fe)

/-- **Boundary raw globularity is invariant under isomorphism.** -/
theorem boundaryRawGlobular_iff_of_isIso {C : Type w} [Category.{w} C] : ∀ {n : ℕ}
    {A D : LSTower B n C} (hA : A.tower.IsFibOpen) (hD : D.tower.IsFibOpen)
    {c : Coarsening A D}, c.IsIso → (A.BoundaryRawGlobular hA ↔ D.BoundaryRawGlobular hD)
  | 0, _, _, _, _, _, _ =>
    ⟨fun _ => boundaryRawGlobular_zero _ _, fun _ => boundaryRawGlobular_zero _ _⟩
  | _ + 1, _, _, hA, hD, _, hc => by
    rw [boundaryRawGlobular_succ_iff, boundaryRawGlobular_succ_iff, topRaw_iff_of_isIso hA hD hc]
    obtain ⟨_, hc'⟩ := exists_isIso_lastLayer hA hD hc
    rw [boundaryRawGlobular_iff_of_isIso (C := Zig C) _ _ hc']

theorem boundaryRawGlobular_iff_of_isom {C : Type w} [Category.{w} C] {n : ℕ}
    {A D : LSTower B n C} (hA : A.tower.IsFibOpen) (hD : D.tower.IsFibOpen) (h : Isom A D) :
    A.BoundaryRawGlobular hA ↔ D.BoundaryRawGlobular hD :=
  boundaryRawGlobular_iff_of_isIso hA hD h.choose_spec

section MapLabel

variable {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)

/-- **Constancy is invariant under a faithful relabelling injective on objects.** -/
theorem isConst_mapLabel_iff [G.Faithful] (hG : Function.Injective G.obj) {E : PartOrd.{0}}
    [Nonempty E] {k : ℕ} (V : LSTower E k C) : (V.mapLabel G).IsConst ↔ V.IsConst := by
  constructor
  · rintro ⟨F, c, hc⟩
    let x₀ := Classical.arbitrary E
    have hF : Isom ((V.mapLabel G).fibre x₀) F :=
      (Isom.pull ⟨c, hc⟩ (pointAt x₀)).trans (isom_const_fibre F E x₀)
    have h2 : Isom (V.mapLabel G) (((V.mapLabel G).fibre x₀).const E) :=
      Isom.trans ⟨c, hc⟩ (Isom.pull hF.symm (toPoint E))
    exact ⟨V.fibre x₀, exists_isIso_of_mapLabel G hG h2⟩
  · rintro ⟨F, c, hc⟩
    exact ⟨F.mapLabel G, exists_isIso_mapLabel G ⟨c, hc⟩⟩

/-- **Boundary raw globularity is invariant under a faithful relabelling injective on objects**
(Wei `raw_relabel_iff`). -/
theorem boundaryRawGlobular_mapLabel_iff [G.Faithful] (hG : Function.Injective G.obj) {N : ℕ}
    (A : LSTower B N C) (hA : A.tower.IsFibOpen) :
    (A.mapLabel G).BoundaryRawGlobular hA ↔ A.BoundaryRawGlobular hA :=
  forall_congr' fun j => forall_congr' fun r => forall_congr' fun h =>
    forall_congr' fun e => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hab =>
    isConst_mapLabel_iff (E := arrowPoset.{0}) G hG ((upperPart r (A.castHeight h)).pull
      (arrowMap ((STower.sideSec e j r (A.castHeight h).tower
        (IsFibOpen.castHeight h hA)).monotone hab)))

end MapLabel

/-! ### Connectivity -/

/-- A preorder is **connected** if every equivalence relation containing the order is total. -/
def IsConn (P : Type*) [Preorder P] : Prop :=
  ∀ r : P → P → Prop, Equivalence r → (∀ a b, a ≤ b → r a b) → ∀ a b, r a b

lemma isConn_pointPoset : IsConn (pointPoset.{u} : Type u) := fun r hr _ a b => by
  obtain rfl : a = b := Subsingleton.elim _ _
  exact hr.refl a

lemma isConn_arrowPoset : IsConn (arrowPoset.{u} : Type u) := fun r hr hle a b => by
  have h0 : ∀ c : arrowPoset.{u}, r ⟨0⟩ c := fun c => hle _ _ (Fin.zero_le _)
  exact hr.trans (hr.symm (h0 a)) (h0 b)

/-- **Total posets of fibrewise-open towers over connected bases are connected.** -/
theorem _root_.FCT.Truss.STower.isConn_top {E : PartOrd.{u}} (hE : IsConn E) :
    ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower E n F), T.IsFibOpen → IsConn F
  | 0, _, .base, _ => hE
  | _ + 1, _, .snoc T p, hT => fun r hr hle a b => by
    let s := p.endSec hT.2 .lower
    have hs := STower.isConn_top hE T hT.1 (fun x y => r (s x) (s y))
      ⟨fun _ => hr.refl _, hr.symm, hr.trans⟩ (fun _ _ h => hle _ _ (s.monotone h))
    have ha := p.rel_of_le_fibre hr hle (f := a) (g := s (p.proj a)) (Bundle.proj_endSec _).symm
    have hb := p.rel_of_le_fibre hr hle (f := b) (g := s (p.proj b)) (Bundle.proj_endSec _).symm
    exact hr.trans ha (hr.trans (hs _ _) (hr.symm hb))

/-- A locally constant functor on a connected preorder is constant on objects. -/
lemma IsLocConst.obj_eq {P : Type*} [Preorder P] (hP : IsConn P) {D : Type*} [Category D]
    {F : P ⥤ D} (hF : IsLocConst F) (a b : P) : F.obj a = F.obj b :=
  hP (fun a b => F.obj a = F.obj b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun _ _ h => (hF h).1) a b

/-! ### Sides through the last layers -/

/-- **The last `k` layers**: peel `k` top bundles off a tower of height `m + k`. -/
noncomputable def lastLayers {C : Type w} [Category.{w} C] {m : ℕ} : (k : ℕ) →
    (A : LSTower B (m + k) C) → A.tower.IsFibOpen → LSTower B m (ZIter' k C)
  | 0, A, _ => A
  | k + 1, A, hA => lastLayers (C := Zig C) k (lastLayer A hA) (isFibOpen_lastLayer hA)

lemma isFibOpen_lastLayers {C : Type w} [Category.{w} C] {m : ℕ} : ∀ (k : ℕ)
    (A : LSTower B (m + k) C) (hA : A.tower.IsFibOpen), (lastLayers k A hA).tower.IsFibOpen
  | 0, _, hA => hA
  | k + 1, A, hA => isFibOpen_lastLayers (C := Zig C) k (lastLayer A hA) (isFibOpen_lastLayer hA)

lemma lastLayers_congr {C : Type w} [Category.{w} C] {m k : ℕ} {A A' : LSTower B (m + k) C}
    (e : A = A') (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen) :
    lastLayers k A hA = lastLayers k A' hA' := by
  subst e; rfl

/-- Isomorphisms descend to the last layers. -/
theorem exists_isIso_lastLayers {C : Type w} [Category.{w} C] {m : ℕ} : ∀ (k : ℕ)
    {A A' : LSTower B (m + k) C} (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen),
    Isom A A' → Isom (lastLayers k A hA) (lastLayers k A' hA')
  | 0, _, _, _, _, h => h
  | k + 1, _, _, hA, hA', ⟨_, hc⟩ =>
    exists_isIso_lastLayers (C := Zig C) k _ _ (exists_isIso_lastLayer hA hA' hc)

/-- **The last layers determine the tower** up to isomorphism. -/
theorem isom_of_lastLayers {C : Type w} [Category.{w} C] {m : ℕ} : ∀ (k : ℕ)
    {A A' : LSTower B (m + k) C} (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen),
    Isom (lastLayers k A hA) (lastLayers k A' hA') → Isom A A'
  | 0, _, _, _, _, h => h
  | k + 1, A, A', hA, hA', h => by
    have h' := isom_of_lastLayers (C := Zig C) k _ _ h
    exact (Isom.trans (exists_isIso_unLast_lastLayer A hA) (exists_isIso_unLast h')).trans
      (Isom.symm (exists_isIso_unLast_lastLayer A' hA'))

/-- **The last layer of a side** is the side of the last layer. -/
theorem lastLayer_side {C : Type w} [Category.{w} C] (e : FrameEnd) (n k : ℕ)
    (A : LSTower B (n + 1 + (k + 1)) C) (hA : A.tower.IsFibOpen) :
    lastLayer (side e n (k + 1) A hA) (STower.isFibOpen_side hA) =
      side e n k (lastLayer A hA) (isFibOpen_lastLayer hA) := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with
  | snoc T p =>
    change (⟨_, _, topCl (side e n (k + 1) ⟨F, .snoc T p, L⟩ hA) _⟩ : LSTower B (n + k) (Zig C)) =
      ⟨_, _, _⟩
    congr 1
    exact Zig.ofOpenFunctor_eq _ _ _ _ (Bundle.pullbackLFunctorIso p _ L)
      fun x => LTBord.isStrict_isoOfIso _ _

/-- **The last layers of a side** are the top side of the last layers. -/
theorem lastLayers_side {C : Type w} [Category.{w} C] (e : FrameEnd) (n : ℕ) : ∀ (k : ℕ)
    (A : LSTower B (n + 1 + k) C) (hA : A.tower.IsFibOpen),
    lastLayers k (side e n k A hA) (STower.isFibOpen_side hA) =
      side e n 0 (lastLayers k A hA) (isFibOpen_lastLayers k A hA)
  | 0, _, _ => rfl
  | k + 1, A, hA =>
    (lastLayers_congr (lastLayer_side e n k A hA) _
      (STower.isFibOpen_side (isFibOpen_lastLayer hA))).trans
      (lastLayers_side (C := Zig C) e n k (lastLayer A hA) (isFibOpen_lastLayer hA))

/-- **Top sides are invariant under isomorphism.** -/
theorem isom_side_zero {C : Type w} [Category.{w} C] (e : FrameEnd) {n : ℕ}
    {A A' : LSTower B (n + 1 + 0) C} (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen)
    (h : Isom A A') : Isom (side e n 0 A hA) (side e n 0 A' hA') := by
  obtain ⟨c, d, hcd, hdc⟩ := h
  obtain ⟨c'⟩ := exists_coarsening_lastLayer hA hA' c d fun x =>
    congrArg (fun k : Coarsening A A => k.toFun x) hcd
  obtain ⟨d'⟩ := exists_coarsening_lastLayer hA' hA d c fun x =>
    congrArg (fun k : Coarsening A' A' => k.toFun x) hdc
  have hs : ∀ (X : LSTower B (n + 1) C) (hX : X.tower.IsFibOpen),
      side e n 0 X hX = (lastLayer X hX).mapLabel (Zig.endFun e) := fun X hX => by
    change (⟨_, _, _⟩ : LSTower B n C) = ⟨_, _, topCl X hX ⋙ Zig.endFun e⟩
    rw [topCl_comp_endFun]
    rfl
  rw [hs, hs]
  exact Isom.of_coarsenings (c'.mapLabel _) (d'.mapLabel _)

/-- **Sides are invariant under isomorphism.** -/
theorem isom_side {C : Type w} [Category.{w} C] (e : FrameEnd) (n k : ℕ)
    {A A' : LSTower B (n + 1 + k) C} (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen)
    (h : Isom A A') : Isom (side e n k A hA) (side e n k A' hA') := by
  refine isom_of_lastLayers k (STower.isFibOpen_side hA) (STower.isFibOpen_side hA') ?_
  rw [lastLayers_side, lastLayers_side]
  exact isom_side_zero e _ _ (exists_isIso_lastLayers k hA hA' h)

end LSTower

end FCT.Truss
