module

public import FCT.Truss.NormalTower

/-!
# Stratified trusses: connected-quotient labels and their descent (DD 5.69, part 1)

`docs/ReferenceResults.md` row CN8, PLAN §5.3 B5.  Dorn–Douglas (arXiv:2112.14700) define a
**stratified `n`-truss** as a labelled `n`-truss whose labelling `T_n → P` is the characteristic
map of a stratification (Def. 5.2 `defn:norm-strat-trusses`, `pq.tex` L5860).  By their
Lemma B.? `lem:cquot_are_charact` (L7086) and Rmk `defn:cquot-map-of-posets` (L7074), these are
exactly the **connected-quotient maps** of posets: surjective poset maps whose point preimages
are connected, and such that a subset of the target is downward closed iff its preimage is.

This file restricts the native labelled towers of CN6 (`LSTower B n C`) to this subclass and
proves that the subclass is stable under labelled coarsening.

## Main declarations

* `IsZigConn s`: `s` is nonempty and zigzag-connected inside itself.
* `IsCQuot f`: `f` is a connected-quotient map (DD Rmk `defn:cquot-map-of-posets`).
* `IsCQuot.of_comp`: **descent**.  If `g ∘ c` is a connected-quotient map and `c` is a monotone
  surjection, then `g` is a connected-quotient map: its fibres stay connected and its order stays
  the quotient order.
* `IsCQuot.comp`: connected-quotient maps compose (DD Obs. `pq.tex` L7104, there unproved).  The
  proof lifts every relation `b ≤ b'` of the target to an increasing chain of lifted arrows
  (`IsCQuot.reflTransGen_lift`).
* `LSTower.IsStrat A`: `A` is stratified, i.e. its labelling in a poset `P` is a
  connected-quotient map.
* `LSTower.Coarsening.isStrat_tgt`: **the target of a labelled coarsening of a stratified tower
  is stratified.**  DD's *label preserving truss coarsenings* (Term. `term:strat-truss-coarsenings`
  (2), L6138) between stratified towers are therefore exactly the native labelled coarsenings
  `Coarsening A D` with labels in `P`: the subcategory is closed under all outgoing arrows, and
  the normal form theory of CN6 applies to it unchanged (`FCT.Truss.StratifiedNormalForm`).
* `LSTower.StratCoarsening A D`: DD's general *coarsenings* of stratified trusses
  (Term. `term:strat-truss-coarsenings` (3), with DD's typo `\und F` for `\lbl F` in the
  connected-quotient clause corrected): a truss coarsening together with a connected-quotient
  map of label posets.
* `LSTower.StratCoarsening.labelFirst`: every such coarsening is a label coarsening followed by
  a label preserving truss coarsening, and the middle object is forced
  (`StratCoarsening.labelFirst_unique`).
* `LSTower.StratCoarsening.label_eq_of_trussFirst`: the other order, a truss coarsening followed
  by a label coarsening, forces the source labels to be constant on the fibres of the truss map.
  So DD's claim (L6154) that *every* coarsening is also a unique composite of a truss coarsening
  followed by a label coarsening is false; `Tests.not_trussFirst` is a counterexample (the
  collapse of `𝕋(3,1)` to a point, labelled by the identity of its face poset).
* `Tests.not_isCQuot_rsr`: a quotient map label that violates connectedness.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ u₂ v₁

/-! ### Connected subsets and connected-quotient maps -/

section CQuot

variable {α : Type*} {β : Type*} {γ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ]

/-- A zigzag step inside `s`: two comparable elements of `s`. -/
def ZigStep (s : Set α) (a b : α) : Prop := a ∈ s ∧ b ∈ s ∧ (a ≤ b ∨ b ≤ a)

/-- `s` is **connected**: nonempty, and any two of its elements are joined by a zigzag in `s`
(DD's "connected" entails "non-empty", Def. `defn:cquot-map`). -/
def IsZigConn (s : Set α) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen (ZigStep s) a b

lemma ZigStep.symm {s : Set α} {a b : α} (h : ZigStep s a b) : ZigStep s b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma reflTransGen_zigStep_symm {s : Set α} {a b : α}
    (h : Relation.ReflTransGen (ZigStep s) a b) : Relation.ReflTransGen (ZigStep s) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head hbc.symm ih

lemma ZigStep.mono {s t : Set α} (hst : s ⊆ t) {a b : α} (h : ZigStep s a b) : ZigStep t a b :=
  ⟨hst h.1, hst h.2.1, h.2.2⟩

lemma reflTransGen_zigStep_mono {s t : Set α} (hst : s ⊆ t) {a b : α}
    (h : Relation.ReflTransGen (ZigStep s) a b) : Relation.ReflTransGen (ZigStep t) a b :=
  Relation.ReflTransGen.mono (fun _ _ (h : ZigStep s _ _) => h.mono hst) _ _ h

/-- The image of a connected set under a monotone map is connected. -/
theorem IsZigConn.image {s : Set α} (hs : IsZigConn s) {f : α → β} (hf : Monotone f) :
    IsZigConn (f '' s) := by
  refine ⟨hs.1.image f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine Relation.ReflTransGen.lift f (fun x y h => ?_) _ _ (hs.2 a ha b hb)
  exact ⟨⟨x, h.1, rfl⟩, ⟨y, h.2.1, rfl⟩, h.2.2.elim (fun h => .inl (hf h)) fun h => .inr (hf h)⟩

/-- A **connected-quotient map** of posets (DD Rmk `defn:cquot-map-of-posets`, `pq.tex` L7074,
with "quotient" as in Rmk L6107): a surjective monotone map such that a subset of the target is
downward closed (open) iff its preimage is, and whose point preimages are connected. -/
structure IsCQuot (f : α → β) : Prop where
  monotone : Monotone f
  surjective : Function.Surjective f
  /-- The order of the target is the quotient order: preimage-open sets are open. -/
  isLowerSet_of_preimage : ∀ s : Set β, IsLowerSet (f ⁻¹' s) → IsLowerSet s
  /-- Point preimages (strata) are connected. -/
  conn : ∀ b, IsZigConn (f ⁻¹' {b})

/-- The identity is a connected-quotient map. -/
theorem isCQuot_id : IsCQuot (id : α → α) where
  monotone := monotone_id
  surjective := Function.surjective_id
  isLowerSet_of_preimage _ h := h
  conn b := ⟨⟨b, rfl⟩, fun a ha c hc => by
    obtain rfl : a = b := ha
    obtain rfl : c = a := hc
    exact .refl⟩

/-- **Descent of connected-quotient maps.**  If `g ∘ c` is a connected-quotient map, `c` is a
monotone surjection and `g` is monotone, then `g` is a connected-quotient map.  The fibres of
`g` are the images of those of `g ∘ c`, hence connected, and a set whose `g`-preimage is
downward closed has downward closed `g ∘ c`-preimage. -/
theorem IsCQuot.of_comp {c : α → γ} {g : γ → β} (hc : Monotone c) (hcs : Function.Surjective c)
    (hg : Monotone g) (h : IsCQuot (g ∘ c)) : IsCQuot g where
  monotone := hg
  surjective := Function.Surjective.of_comp h.surjective
  isLowerSet_of_preimage s hs := h.isLowerSet_of_preimage s fun _ _ hba hb => hs (hc hba) hb
  conn b := by
    have : g ⁻¹' {b} = c '' ((g ∘ c) ⁻¹' {b}) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hcs y
        exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [this]
    exact (h.conn b).image hc

/-- A relation `y → y'` of the target lifted to a relation of the source. -/
def LiftRel (f : α → β) (y y' : β) : Prop := ∃ a a', f a = y ∧ f a' = y' ∧ a ≤ a'

/-- **Arrow lifting** for quotient maps: every relation `b ≤ b'` of the target is the end of a
chain of lifted relations starting at `b`.  The set of elements reachable from `b` has an upward
closed preimage, so it is upward closed by the quotient property. -/
theorem IsCQuot.reflTransGen_lift {f : α → β} (hf : IsCQuot f) {b b' : β} (h : b ≤ b') :
    Relation.ReflTransGen (LiftRel f) b b' := by
  let I : Set β := {y | Relation.ReflTransGen (LiftRel f) b y}
  have hup : IsUpperSet (f ⁻¹' I) := fun x x' hxx' hx =>
    Relation.ReflTransGen.tail hx ⟨x, x', rfl, rfl, hxx'⟩
  have hlow : IsLowerSet Iᶜ := hf.isLowerSet_of_preimage _ (by
    rw [Set.preimage_compl]; exact fun _ _ hba ha hb => ha (hup hba hb))
  have hI : IsUpperSet I := fun a b hab ha => by
    by_contra hb
    exact hlow hab hb ha
  exact hI h (Relation.ReflTransGen.refl : b ∈ I)

lemma LiftRel.le {f : α → β} (hf : Monotone f) {y y' : β} (h : LiftRel f y y') : y ≤ y' := by
  obtain ⟨a, a', rfl, rfl, h⟩ := h
  exact hf h

lemma reflTransGen_liftRel_le {f : α → β} (hf : Monotone f) {y y' : β}
    (h : Relation.ReflTransGen (LiftRel f) y y') : y ≤ y' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (h.le hf)

/-- **Connected-quotient maps compose** (DD Obs. `pq.tex` L7104, stated there without proof). -/
theorem IsCQuot.comp {f : α → γ} {g : γ → β} (hf : IsCQuot f) (hg : IsCQuot g) :
    IsCQuot (g ∘ f) where
  monotone := hg.monotone.comp hf.monotone
  surjective := hg.surjective.comp hf.surjective
  isLowerSet_of_preimage s hs := hg.isLowerSet_of_preimage s (hf.isLowerSet_of_preimage _ hs)
  conn c := by
    set T := (g ∘ f) ⁻¹' {c}
    have hsub : ∀ y, g y = c → f ⁻¹' {y} ⊆ T := fun y hy a ha => by
      change g (f a) = c
      rw [show f a = y from ha, hy]
    -- two points over comparable points of `g ⁻¹' {c}` are joined in `T`
    have key : ∀ y y', g y = c → g y' = c → y ≤ y' → ∀ a a', f a = y → f a' = y' →
        Relation.ReflTransGen (ZigStep T) a a' := by
      intro y y' hy hy' hyy' a a' ha ha'
      -- induction along the lifted chain from `y`
      have chain := hf.reflTransGen_lift hyy'
      suffices ∀ z, Relation.ReflTransGen (LiftRel f) y z → z ≤ y' →
          ∀ a'', f a'' = z → Relation.ReflTransGen (ZigStep T) a a'' from this y' chain le_rfl a' ha'
      intro z hz
      induction hz with
      | refl =>
        intro _ a'' ha''
        exact reflTransGen_zigStep_mono (hsub y hy) ((hf.conn y).2 a ha a'' ha'')
      | @tail z z' hyz hzz' ih =>
        intro hz' a'' ha''
        obtain ⟨b, b', hb, hb', hbb'⟩ := hzz'
        have hzle : z ≤ z' := hb ▸ hb' ▸ hf.monotone hbb'
        have gz' : g z' = c := le_antisymm (hy' ▸ hg.monotone hz')
          (hy ▸ hg.monotone ((reflTransGen_liftRel_le hf.monotone hyz).trans hzle))
        have gz : g z = c := le_antisymm (hy' ▸ hg.monotone (hzle.trans hz'))
          (hy ▸ hg.monotone (reflTransGen_liftRel_le hf.monotone hyz))
        have h1 := ih (hzle.trans hz') b hb
        have hbT : b ∈ T := hsub z gz hb
        have hb'T : b' ∈ T := hsub z' gz' hb'
        refine (h1.tail ⟨hbT, hb'T, .inl hbb'⟩).trans ?_
        exact reflTransGen_zigStep_mono (hsub z' gz') ((hf.conn z').2 b' hb' a'' ha'')
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := hg.surjective c
      obtain ⟨a, rfl⟩ := hf.surjective y
      exact ⟨a, hy⟩
    · intro a ha a' ha'
      have hga : g (f a) = c := ha
      have hga' : g (f a') = c := ha'
      obtain ⟨-, hc⟩ := hg.conn c
      have hzz := hc (f a) hga (f a') hga'
      -- induction along the zigzag in `g ⁻¹' {c}`
      suffices ∀ z, Relation.ReflTransGen (ZigStep (g ⁻¹' {c})) (f a) z →
          ∀ a'', f a'' = z → Relation.ReflTransGen (ZigStep T) a a'' from this _ hzz a' rfl
      intro z hz
      induction hz with
      | refl => intro a'' ha''; exact key _ _ hga hga le_rfl a a'' rfl ha''
      | @tail z z' _ hzz' ih =>
        intro a'' ha''
        obtain ⟨b, hb⟩ := hf.surjective z
        have h1 := ih b hb
        rcases hzz'.2.2 with hle | hle
        · exact h1.trans (key z z' hzz'.1 hzz'.2.1 hle b a'' hb ha'')
        · exact h1.trans (reflTransGen_zigStep_symm (key z' z hzz'.2.1 hzz'.1 hle a'' b ha'' hb))

end CQuot

/-! ### Stratified towers -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- A labelled tower with labels in a poset `P` is **stratified** if its labelling is a
connected-quotient map (DD Def. `defn:norm-strat-trusses` with Rmk L6107: the strata are the
label fibres and `P` is the entrance path poset). -/
def IsStrat (A : LSTower B n P) : Prop := IsCQuot A.label.obj

namespace Coarsening

variable {A D : LSTower B n P}

/-- The label equation of a coarsening on objects. -/
lemma label_obj (c : Coarsening A D) (e : A.top) : D.label.obj (c.toFun e) = A.label.obj e :=
  congrArg (fun F : A.top ⥤ P => F.obj e) c.label

/-- **Descent preserves stratifications**: the target of a labelled coarsening of a stratified
tower is stratified, with the same entrance path poset. -/
theorem isStrat_tgt (c : Coarsening A D) (hA : A.IsStrat) : D.IsStrat := by
  have : A.label.obj = D.label.obj ∘ c.toFun := funext fun e => (c.label_obj e).symm
  unfold IsStrat at hA
  rw [this] at hA
  exact IsCQuot.of_comp c.toFun.monotone c.surjective D.label.monotone hA

end Coarsening

/-- Outgoing coarsenings of stratified towers stay stratified. -/
theorem Out.isStrat_tgt {A : LSTower B n P} (R : Out A) (hA : A.IsStrat) : R.tgt.IsStrat :=
  R.map.isStrat_tgt hA

/-! ### Coarsenings of stratified towers and their factorisation -/

/-- Relabel a tower along a monotone map of label posets. -/
def relabel (A : LSTower B n P) (φ : P →o Q) : LSTower B n Q :=
  ⟨A.top, A.tower, A.label ⋙ φ.monotone.functor⟩

@[simp] lemma relabel_label_obj (A : LSTower B n P) (φ : P →o Q) (e : A.top) :
    (A.relabel φ).label.obj e = φ (A.label.obj e) := rfl

/-- A relabelling along a connected-quotient map is again stratified (DD's *label coarsening*,
Term. `term:strat-truss-coarsenings` (1), L6137). -/
theorem IsStrat.relabel {A : LSTower B n P} (hA : A.IsStrat) {φ : P →o Q} (hφ : IsCQuot φ) :
    (A.relabel φ).IsStrat :=
  show IsCQuot (φ ∘ A.label.obj) from IsCQuot.comp hA hφ

/-- A **coarsening of stratified towers** (DD Term. `term:strat-truss-coarsenings` (3), L6139,
where `\und F` in the connected-quotient clause should read `\lbl F`): a coarsening of the
underlying towers, together with a connected-quotient map `φ` of entrance path posets with
`lbl_D ∘ F = φ ∘ lbl_A`. -/
structure StratCoarsening (A : LSTower B n P) (D : LSTower B n Q) where
  /-- The top total map. -/
  toFun : A.top →o D.top
  isCoarsening : A.tower.IsCoarsening D.tower toFun
  /-- The map of entrance path posets. -/
  lbl : P →o Q
  lbl_isCQuot : IsCQuot lbl
  label_obj : ∀ e, D.label.obj (toFun e) = lbl (A.label.obj e)

namespace StratCoarsening

variable {A : LSTower B n P} {D : LSTower B n Q}

/-- Labels in a poset are determined by their object maps. -/
lemma functor_ext {X : Type*} [Preorder X] {F G : X ⥤ Q} (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- **Label coarsening first.**  Every coarsening of stratified towers is the relabelling of `A`
along `lbl` (a label coarsening, which keeps `A` stratified), followed by a label preserving
truss coarsening `A.relabel lbl → D`. -/
def labelFirst (F : StratCoarsening A D) : Coarsening (A.relabel F.lbl) D where
  toFun := F.toFun
  isCoarsening := F.isCoarsening
  label := functor_ext fun e => F.label_obj e

lemma labelFirst_toFun (F : StratCoarsening A D) : F.labelFirst.toFun = F.toFun := rfl

/-- The factorisation through a label coarsening is unique: any factorisation through a label
coarsening `(id, ψ)` with truss part `F.toFun` has `ψ = lbl`, so the middle object is
`A.relabel lbl`. -/
theorem labelFirst_unique (hA : A.IsStrat) (F : StratCoarsening A D) {ψ : P →o Q}
    (c : Coarsening (A.relabel ψ) D) (hc : c.toFun = F.toFun) : ψ = F.lbl := by
  ext p
  obtain ⟨e, rfl⟩ := hA.surjective p
  calc ψ (A.label.obj e) = D.label.obj (c.toFun e) := (Coarsening.label_obj c e).symm
    _ = D.label.obj (F.toFun e) := congrArg D.label.obj (DFunLike.congr_fun hc e)
    _ = F.lbl (A.label.obj e) := F.label_obj e

/-- **Truss coarsening first forces fibrewise constant labels.**  If a coarsening `F` of
stratified towers factors as a label preserving truss coarsening `c : A → M` followed by a
stratified map `G : M → D` that is injective on top elements (a label coarsening has identity
underlying truss map), then the labels of `A` are constant on the fibres of `F`. -/
theorem label_eq_of_trussFirst (F : StratCoarsening A D) {M : LSTower B n P} (c : Coarsening A M)
    (G : StratCoarsening M D) (hG : Function.Injective G.toFun)
    (hF : ∀ e, G.toFun (c.toFun e) = F.toFun e) {a b : A.top} (hab : F.toFun a = F.toFun b) :
    A.label.obj a = A.label.obj b := by
  have : c.toFun a = c.toFun b := hG (by rw [hF, hF, hab])
  rw [← c.label_obj a, ← c.label_obj b, this]

end StratCoarsening

/-! ### Towers over the point from 1-trusses -/

section Point

variable {T : Type u} [PartialOrder T] {S : Type u} [PartialOrder S]

/-- The fibre of the constant map to the point is the whole poset. -/
def pointFibreIso (T : Type u) [PartialOrder T] (x : PUnit.{u + 1}) :
    {e : T // (OrderHom.const T PUnit.unit) e = x} ≃o T where
  toFun := Subtype.val
  invFun a := ⟨a, Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A 1-truss as a 1-truss bundle over the point. -/
def pointBundle (X : OneTrussStr T) : Bundle PUnit.{u + 1} T where
  proj := OrderHom.const T PUnit.unit
  fibre x := X.ofOrderIso (pointFibreIso T x)
  arrow {x y} _ := by
    cases x; cases y
    exact ((IsBordism.id X).comap (pointFibreIso T _) (pointFibreIso T _)).congr fun _ _ => Iff.rfl

/-- A labelled 1-truss as a labelled tower of height one over the point. -/
def pointTower {C : Type u₁} [Category.{v₁} C] (X : OneTrussStr T) (L : T ⥤ C) :
    LSTower (PartOrd.of PUnit.{u + 1}) 1 C :=
  ⟨PartOrd.of T, .snoc .base (pointBundle X), L⟩

/-- A coarsening of 1-trusses is a coarsening of the towers over the point. -/
theorem isCoarsening_point {X : OneTrussStr T} {Y : OneTrussStr S} {F : OneTrussStr.Hom X Y}
    (hF : F.IsCoarsening) :
    (STower.snoc (B := PartOrd.of PUnit.{u + 1}) .base (pointBundle X)).IsCoarsening
      (.snoc .base (pointBundle Y))
      (OrderHom.mk (α := PartOrd.of T) (β := PartOrd.of S) F.toFun F.face_mono) := by
  refine ⟨OrderHom.id, rfl, ⟨⟨F.toFun, F.face_mono⟩, fun _ => Subsingleton.elim _ _,
    fun _ _ _ h => F.frame_mono h⟩, rfl, fun x => ⟨fun a ha => hF.1 a.1 ha, fun y => ?_⟩⟩
  obtain ⟨a, ha⟩ := hF.2 y.1
  exact ⟨⟨a, Subsingleton.elim _ _⟩, Subtype.ext ha⟩

end Point

end LSTower

/-! ### Checks -/

namespace Tests

open LSTower Coord

/-- `𝕋(3, 1) = r₀ s₁ r₂` labelled by `r ↦ 0`, `s ↦ 1` in `Fin 2`. -/
def rsrLabel : Coord 3 1 →o Fin 2 := ⟨fun a => if a.idx.val = 1 then 1 else 0, by decide⟩

/-- **A quotient that violates connectedness.**  The label `r₀, r₂ ↦ 0`, `s₁ ↦ 1` of `𝕋(3, 1)` is
a surjective monotone quotient map (`{1}` is not downward closed, and neither is its preimage
`{s₁}`), but its stratum over `0` is `{r₀, r₂}`, which is not connected.  So it is not the
characteristic map of a stratification. -/
theorem not_isCQuot_rsr :
    Function.Surjective rsrLabel ∧
      (∀ s : Set (Fin 2), IsLowerSet (rsrLabel ⁻¹' s) → IsLowerSet s) ∧ ¬ IsCQuot rsrLabel := by
  have hq : ∀ s : Set (Fin 2), IsLowerSet (rsrLabel ⁻¹' s) → IsLowerSet s := by
    intro s hs a b hba ha
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · exact ha
      · exact (hs (show (⟨0⟩ : Coord 3 1) ≤ ⟨1⟩ by decide) (show rsrLabel ⟨1⟩ ∈ s from ha) :)
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · exact absurd hba (by decide)
      · exact ha
  refine ⟨fun y => ?_, hq, fun h => ?_⟩
  · rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
    · exact ⟨⟨0⟩, rfl⟩
    · exact ⟨⟨1⟩, rfl⟩
  · -- inside `{r₀, r₂}` only equal elements are comparable
    have hstep : ∀ a b, ZigStep (rsrLabel ⁻¹' {0}) a b → a = b := by
      rintro a b ⟨ha, hb, h⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
      revert ha hb h
      revert a b
      decide
    have key : ∀ {x y : Coord 3 1}, Relation.ReflTransGen (ZigStep (rsrLabel ⁻¹' {0})) x y →
        x = y := fun h => by
      induction h with
      | refl => rfl
      | tail _ h ih => exact ih.trans (hstep _ _ h)
    exact absurd (key ((h.conn 0).2 ⟨0⟩ rfl ⟨2⟩ rfl)) (by decide)

/-- `r₀ s₁ r₂`, labelled by the identity of its face poset: a stratified tower over the point
with three strata. -/
def rsrId : LSTower (PartOrd.of PUnit.{1}) 1 (Coord 3 1) := pointTower (str 3 1) (𝟭 _)

/-- The point `r`, labelled by the point. -/
def rPt : LSTower (PartOrd.of PUnit.{1}) 1 PUnit.{1} := pointTower (str 1 1) ((Functor.const _).obj PUnit.unit)

theorem isStrat_rsrId : rsrId.IsStrat := isCQuot_id

/-- The collapse of `r₀ s₁ r₂` to `r`, with the collapse of its three strata to one: a coarsening
of stratified towers. -/
def collapse : StratCoarsening rsrId rPt where
  toFun := ⟨collapseOpen.toFun, collapseOpen.face_mono⟩
  isCoarsening := LSTower.isCoarsening_point
    ⟨fun _ _ => rfl, fun y => ⟨⟨0⟩, Coord.ext (Subsingleton.elim _ _)⟩⟩
  lbl := OrderHom.const _ PUnit.unit
  lbl_isCQuot := by
    refine ⟨fun _ _ _ => le_rfl, fun _ => ⟨⟨0⟩, rfl⟩, fun s _ a b _ h => ?_, fun _ => ?_⟩
    · cases a; cases b; exact h
    · refine ⟨⟨⟨0⟩, rfl⟩, fun a _ b _ => ?_⟩
      -- every element is joined to `s₁`
      have hs : ∀ a : Coord 3 1, Relation.ReflTransGen (ZigStep (OrderHom.const (Coord 3 1)
          PUnit.unit ⁻¹' {PUnit.unit})) a ⟨1⟩ := by
        intro a
        by_cases ha : a = ⟨1⟩
        · rw [ha]
        · exact .single ⟨rfl, rfl, .inl (by revert a; decide)⟩
      exact (hs a).trans (reflTransGen_zigStep_symm (hs b))
  label_obj _ := rfl

/-- **DD's "truss coarsening, then label coarsening" factorisation fails** (`pq.tex` L6154).
The coarsening `collapse` identifies `r₀` and `r₂`, which lie in different strata, so it has no
factorisation through a label preserving truss coarsening followed by an injective stratified
map; the other order exists (`StratCoarsening.labelFirst`). -/
theorem not_trussFirst :
    ¬ ∃ (M : LSTower (PartOrd.of PUnit.{1}) 1 (Coord 3 1)) (c : Coarsening rsrId M)
        (G : StratCoarsening M rPt), Function.Injective G.toFun ∧
        ∀ e, G.toFun (c.toFun e) = collapse.toFun e := by
  rintro ⟨M, c, G, hG, hF⟩
  have := collapse.label_eq_of_trussFirst c G hG hF (a := ⟨0⟩) (b := ⟨2⟩) rfl
  exact absurd this (by decide)

end Tests

end FCT.Truss
