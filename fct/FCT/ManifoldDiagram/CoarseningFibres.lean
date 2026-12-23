module

public import FCT.ManifoldDiagram.Components
public import FCT.Truss.BundleOps
public import FCT.Geometry.CMD

/-!
# Fibres of coarsenings are connected, and component splitting commutes with normal forms

A coarsening identifies only elements that are joined by a zigzag of identified elements:

* `OneTrussStr.Hom.zig_of_map_eq`: for any 1-truss map, the elements with a given image form a
  frame interval, so consecutive ones are face-comparable.
* `Bundle.HomOver.IsCoarsening.zig_of_map_eq`, then **`STower.IsCoarsening.zig_of_map_eq`**: for
  a coarsening of towers, by induction on the height.  Two identified elements lie over base
  points joined by a zigzag of identified base points (induction hypothesis), and every arrow of
  that zigzag lifts to an arrow between identified elements (`Bundle.HomOver.exists_bridge`; for a
  regular image lift into its preimage, for a singular one lift out of it).
* `LSTower.Coarsening.sameComp_of_map_eq`: so identified elements lie in one component of a label
  fibre.

Consequences for labels in posets (MD arXiv:2208.13758 uses the connected component splitting of
labels throughout).  Let `A` be labelled in `Q` and `π : Q →o P` such that the labels of `A` are
constant on the components of the fibres of `π ∘ label` (`LSTower.IsCompRefining A π`).

* `Coarsening.liftTgt`, `Coarsening.lift`: every coarsening of `A.relabel π` lifts to a coarsening
  of `A` with the same tower map; `relabel_liftTgt`.
* `Coarsening.ofInverse`, `IsNormal.of_relabel` (no hypothesis on `π`), and
  **`isNormal_relabel_iff`**.
* `Out.relabel`, **`isTop_relabel`** and `isTop_lift`: terminal coarsenings correspond.
* `tdimSig_le_tdimSig_relabel`: refining labels does not increase transverse signatures; and
  `LSTower.ConeCrit A x`, the **cone criterion** at `x` (a transversal transverse signature, and
  the image of the apex is the only element of the normal form of the local brace with its
  label), with **`coneCrit_relabel_iff`**: it is invariant under such relabellings.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ u₂ v₁

/-! ### 1-truss maps -/

namespace OneTrussStr.Hom

variable {T S : Type u} [PartialOrder T] [PartialOrder S] {X : OneTrussStr T} {Y : OneTrussStr S}
  (F : Hom X Y)

/-- Along a frame interval with equal images at the ends, the elements are joined by a zigzag of
elements with the same image. -/
theorem zig_of_map_eq_of_fLE {a b : T} (hab : X.FLE a b) (h : F.toFun a = F.toFun b) :
    Relation.ReflTransGen (ZigStep (F.toFun ⁻¹' {F.toFun b})) a b := by
  refine X.fLE_induction (b := b) (P := fun a => F.toFun a = F.toFun b →
    Relation.ReflTransGen (ZigStep (F.toFun ⁻¹' {F.toFun b})) a b) (fun _ => .refl) ?_ a hab h
  intro a c hac hcb ih h
  have hc : F.toFun c = F.toFun b :=
    (map_eq_of_fLE_of_fLE h (X.fLE_of_fLT (X.fLT_of_fCov hac)) hcb).trans h
  refine Relation.ReflTransGen.head ⟨h, hc, ?_⟩ (ih hc)
  rcases (X.lt_or_gt_iff_fAdj a c).2 (Or.inl hac) with h' | h'
  · exact .inl h'.le
  · exact .inr h'.le

/-- **The fibres of a 1-truss map are zigzag connected.** -/
theorem zig_of_map_eq {a b : T} (h : F.toFun a = F.toFun b) :
    Relation.ReflTransGen (ZigStep (F.toFun ⁻¹' {F.toFun a})) a b := by
  rcases le_total (α := X.Fr) a b with hab | hab
  · rw [h]; exact F.zig_of_map_eq_of_fLE hab h
  · exact reflTransGen_zigStep_symm (F.zig_of_map_eq_of_fLE hab h.symm)

end OneTrussStr.Hom

/-! ### Bundle maps over a base map -/

namespace Bundle

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F']

/-- Comparable elements of one fibre below a regular one are equal. -/
lemma eq_of_le_of_proj_eq_of_dim_eq_one (p : Bundle E F) {e e' : F} (h : e ≤ e')
    (hp : p.proj e = p.proj e') (he' : p.dim e' = 1) : e = e' := by
  have hle : (⟨e, hp⟩ : {a : F // p.proj a = p.proj e'}) ≤ ⟨e', rfl⟩ := h
  exact congrArg Subtype.val ((p.fibre (p.proj e')).eq_of_le_of_dim_eq_one hle he')

/-- Comparable elements of one fibre above a singular one are equal. -/
lemma eq_of_le_of_proj_eq_of_dim_eq_zero (p : Bundle E F) {e e' : F} (h : e ≤ e')
    (hp : p.proj e = p.proj e') (he : p.dim e = 0) : e = e' := by
  have hle : (⟨e, rfl⟩ : {a : F // p.proj a = p.proj e}) ≤ ⟨e', hp.symm⟩ := h
  exact congrArg Subtype.val ((p.fibre (p.proj e)).eq_of_le_of_dim_eq_zero hle he)

namespace HomOver

variable {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- **Fibres of a map over a base map are connected inside one fibre.** -/
theorem zig_of_map_eq_of_proj_eq (c : HomOver p p' a) {s t : F} (hp : p.proj s = p.proj t)
    (h : c.toFun s = c.toFun t) :
    Relation.ReflTransGen (ZigStep (c.toFun ⁻¹' {c.toFun s})) s t := by
  have key := (c.fib (p.proj t)).zig_of_map_eq (a := ⟨s, hp⟩) (b := ⟨t, rfl⟩)
    (Subtype.ext h)
  refine Relation.ReflTransGen.lift Subtype.val (fun u v huv => ⟨?_, ?_, ?_⟩) _ _ key
  · exact congrArg Subtype.val huv.1
  · exact congrArg Subtype.val huv.2.1
  · exact huv.2.2

/-- **Arrows between identified base points lift to arrows between identified elements.**  If
`w ≤ w'` have the same image, every `z` over that image has preimages `e` over `w` and `e'` over
`w'` with `e ≤ e'`. -/
theorem exists_bridge {c : HomOver p p' a} (hc : c.IsCoarsening) {w w' : E} (hww : w ≤ w')
    (haw : a w = a w') {z : F'} (hz : p'.proj z = a w) :
    ∃ e e', p.proj e = w ∧ p.proj e' = w' ∧ c.toFun e = z ∧ c.toFun e' = z ∧ e ≤ e' := by
  rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim z) with h0 | h1
  · -- singular image: lift out of a preimage over `w`
    obtain ⟨⟨e, he⟩, hez⟩ := (hc w).2 ⟨z, hz⟩
    have hez' : c.toFun e = z := congrArg Subtype.val hez
    obtain ⟨e', he', hle⟩ := p.exists_lift_out e (he.symm ▸ hww : p.proj e ≤ w')
    have hmap : c.toFun e ≤ c.toFun e' := c.toFun.monotone hle
    have hproj : p'.proj (c.toFun e) = p'.proj (c.toFun e') := by
      rw [c.proj_toFun, c.proj_toFun, he, he', haw]
    refine ⟨e, e', he, he', hez', ?_, hle⟩
    rw [← hez'] at h0 ⊢
    exact (p'.eq_of_le_of_proj_eq_of_dim_eq_zero hmap hproj h0).symm
  · -- regular image: lift into a preimage over `w'`
    obtain ⟨⟨e', he'⟩, hez⟩ := (hc w').2 ⟨z, hz.trans haw⟩
    have hez' : c.toFun e' = z := congrArg Subtype.val hez
    obtain ⟨e, he, hle⟩ := p.exists_lift_in e' (he'.symm ▸ hww : w ≤ p.proj e')
    have hmap : c.toFun e ≤ c.toFun e' := c.toFun.monotone hle
    have hproj : p'.proj (c.toFun e) = p'.proj (c.toFun e') := by
      rw [c.proj_toFun, c.proj_toFun, he, he', haw]
    refine ⟨e, e', he, he', ?_, hez', hle⟩
    rw [← hez'] at h1 ⊢
    exact p'.eq_of_le_of_proj_eq_of_dim_eq_one hmap hproj h1

end HomOver

end Bundle

/-! ### Towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- **The fibres of a coarsening of towers are zigzag connected**: two elements with the same
image are joined by a zigzag of elements with that image. -/
theorem IsCoarsening.zig_of_map_eq {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) {s t : F}
    (h : f s = f t) : Relation.ReflTransGen (ZigStep (f ⁻¹' {f s})) s t := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    obtain rfl : s = t := h
    exact .refl
  | @snoc n E F T p ih =>
    cases T' with | @snoc _ E' F' T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    have hbase : a (p.proj s) = a (p.proj t) := by
      rw [← c.proj_toFun, ← c.proj_toFun, h]
    have hpath := ih ha hbase
    -- every element over a base point identified with `proj s` and with the image of `s` is
    -- joined to `s`
    suffices ∀ w, Relation.ReflTransGen (ZigStep (a ⁻¹' {a (p.proj s)})) (p.proj s) w →
        ∀ e, p.proj e = w → c.toFun e = c.toFun s →
          Relation.ReflTransGen (ZigStep (c.toFun ⁻¹' {c.toFun s})) s e from
      this _ hpath t rfl h.symm
    intro w hw
    induction hw with
    | refl =>
      intro e he hes
      exact c.zig_of_map_eq_of_proj_eq he.symm hes.symm
    | @tail w₁ w₂ _ hst ih' =>
      intro e he hes
      have h₁ : a w₁ = a (p.proj s) := hst.1
      have h₂ : a w₂ = a (p.proj s) := hst.2.1
      have hz : p'.proj (c.toFun s) = a w₁ := (c.proj_toFun s).trans h₁.symm
      rcases hst.2.2 with hle | hle
      · obtain ⟨e₁, e₂, he₁, he₂, hc₁, hc₂, hle'⟩ :=
          Bundle.HomOver.exists_bridge hc hle (h₁.trans h₂.symm) hz
        refine ((ih' e₁ he₁ hc₁).tail ⟨hc₁, hc₂, .inl hle'⟩).trans ?_
        have := c.zig_of_map_eq_of_proj_eq (he₂.trans he.symm) (hc₂.trans hes.symm)
        rwa [hc₂] at this
      · obtain ⟨e₂, e₁, he₂, he₁, hc₂, hc₁, hle'⟩ :=
          Bundle.HomOver.exists_bridge hc hle (h₂.trans h₁.symm) (hz.trans (h₁.trans h₂.symm))
        refine ((ih' e₁ he₁ hc₁).tail ⟨hc₁, hc₂, .inr hle'⟩).trans ?_
        have := c.zig_of_map_eq_of_proj_eq (he₂.trans he.symm) (hc₂.trans hes.symm)
        rwa [hc₂] at this

end STower

/-! ### Labelled coarsenings -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ}

/-- **Identified elements lie in one component of a label fibre.** -/
theorem Coarsening.sameComp_of_map_eq {C : Type u₁} [Category.{v₁} C] {A D : LSTower B n C}
    (c : Coarsening A D) {s t : A.top} (h : c.toFun s = c.toFun t) :
    SameComp A.label.obj s t := by
  have hz := c.isCoarsening.zig_of_map_eq h
  refine SameComp.of_reflTransGen (s := c.toFun ⁻¹' {c.toFun s}) ?_ hz
  intro e he e' he'
  have hl : ∀ e, D.label.obj (c.toFun e) = A.label.obj e := fun e => Functor.congr_obj c.label e
  rw [← hl, ← hl, show c.toFun e = c.toFun e' from he.trans he'.symm]

/-! ### Relabelling along label maps that are injective on components -/

variable {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- Relabel a labelled coarsening along a monotone map of label posets. -/
def Coarsening.relabel {A D : LSTower B n Q} (c : Coarsening A D) (π : Q →o P) :
    Coarsening (A.relabel π) (D.relabel π) where
  toFun := c.toFun
  isCoarsening := c.isCoarsening
  label := by
    change c.toFun.monotone.functor ⋙ D.label ⋙ π.monotone.functor = A.label ⋙ _
    rw [← Functor.assoc, c.label]

/-- Relabel an outgoing coarsening. -/
def Out.relabel {A : LSTower B n Q} (R : Out A) (π : Q →o P) : Out (A.relabel π) :=
  ⟨R.tgt.relabel π, R.map.relabel π⟩

/-- A coarsening with a coarsening of towers in the other direction that is a left inverse on
top elements is an isomorphism; the inverse automatically carries the labels. -/
def Coarsening.ofInverse {A D : LSTower B n Q} (c : Coarsening A D) (g : D.top →o A.top)
    (hg : D.tower.IsCoarsening A.tower g) (hgc : ∀ s, g (c.toFun s) = s) : Coarsening D A where
  toFun := g
  isCoarsening := hg
  label := StratCoarsening.functor_ext fun y => by
    obtain ⟨s, rfl⟩ := c.surjective y
    change A.label.obj (g (c.toFun s)) = D.label.obj (c.toFun s)
    rw [hgc, c.label_obj]

theorem Coarsening.isIso_ofInverse {A D : LSTower B n Q} (c : Coarsening A D)
    (g : D.top →o A.top) (hg : D.tower.IsCoarsening A.tower g) (hgc : ∀ s, g (c.toFun s) = s) :
    c.IsIso :=
  Coarsening.isIso_of_comp_eq_id (d := c.ofInverse g hg hgc) (Coarsening.ext hgc)

/-- **Refining labels keeps normality**: a coarsening of `A` is one of `A.relabel π`, and the
inverse of the latter carries the finer labels. -/
theorem IsNormal.of_relabel {A : LSTower B n Q} {π : Q →o P} (h : (A.relabel π).IsNormal) :
    A.IsNormal := by
  rw [isNormal_iff_forall_isIso]
  intro R
  obtain ⟨d, hcd, -⟩ := h.isIso (R.relabel π)
  exact R.map.isIso_ofInverse d.toFun d.isCoarsening fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun hcd) s

/-- The labels of `A` are **constant on the components** of the fibres of `π ∘ label`. -/
def IsCompRefining (A : LSTower B n Q) (π : Q →o P) : Prop :=
  ∀ a b, SameComp (A.relabel π).label.obj a b → A.label.obj a = A.label.obj b

/-- Local braces of component-refining labellings are component-refining. -/
theorem IsCompRefining.localBraceOver {A : LSTower B n Q} {π : Q →o P} (hA : A.IsCompRefining π)
    (x : A.top) (b : B) (hb : A.tower.proj x = b) : (A.localBraceOver x b hb).IsCompRefining π :=
  fun s t h => hA s.1 t.1
    (SameComp.map (g' := (A.relabel π).label.obj) (OrderHom.iicVal x).monotone (fun _ => rfl) h)

lemma localBraceOver_relabel (A : LSTower B n Q) (π : Q →o P) (x : A.top) (b : B)
    (hb : A.tower.proj x = b) :
    (A.relabel π).localBraceOver x b hb = (A.localBraceOver x b hb).relabel π := rfl

namespace Coarsening

variable {A : LSTower B n Q} {π : Q →o P} {D : LSTower B n P}

theorem label_eq_of_map_eq (hA : A.IsCompRefining π) (c : Coarsening (A.relabel π) D)
    {s t : A.top} (h : c.toFun s = c.toFun t) : A.label.obj s = A.label.obj t :=
  hA s t (c.sameComp_of_map_eq h)

/-- The finer labels of the target of a coarsening of `A.relabel π`. -/
noncomputable def liftFun (c : Coarsening (A.relabel π) D) (y : D.top) : Q :=
  A.label.obj (Function.surjInv c.surjective y)

theorem liftFun_apply (hA : A.IsCompRefining π) (c : Coarsening (A.relabel π) D) (s : A.top) :
    c.liftFun (c.toFun s) = A.label.obj s :=
  c.label_eq_of_map_eq hA (Function.surjInv_eq c.surjective _)

theorem liftFun_mono (hA : A.IsCompRefining π) (c : Coarsening (A.relabel π) D) :
    Monotone c.liftFun := by
  intro y y' h
  obtain ⟨s', rfl⟩ := c.surjective y'
  obtain ⟨s, hs, rfl⟩ := c.isCoarsening.exists_le_of_le_map h
  have e1 := c.liftFun_apply hA s
  have e2 := c.liftFun_apply hA s'
  rw [e1, e2]
  exact (A.label.map (homOfLE hs)).le

/-- The target of a coarsening of `A.relabel π`, with the finer labels. -/
noncomputable def liftTgt (hA : A.IsCompRefining π) (c : Coarsening (A.relabel π) D) :
    LSTower B n Q :=
  ⟨D.top, D.tower, (c.liftFun_mono hA).functor⟩

/-- **Coarsenings lift along component-refining relabellings.** -/
noncomputable def lift (hA : A.IsCompRefining π) (c : Coarsening (A.relabel π) D) :
    Coarsening A (c.liftTgt hA) where
  toFun := c.toFun
  isCoarsening := c.isCoarsening
  label := StratCoarsening.functor_ext fun s => c.liftFun_apply hA s

theorem relabel_liftTgt (hA : A.IsCompRefining π) (c : Coarsening (A.relabel π) D) :
    (c.liftTgt hA).relabel π = D := by
  rcases D with ⟨Dt, DT, DL⟩
  change LSTower.mk Dt DT _ = LSTower.mk Dt DT DL
  congr 1
  refine StratCoarsening.functor_ext fun y => ?_
  obtain ⟨s, rfl⟩ := c.surjective y
  change π (c.liftFun (c.toFun s)) = DL.obj (c.toFun s)
  have e1 := c.liftFun_apply hA s
  rw [e1]
  exact (c.label_obj s).symm

end Coarsening

/-- **Normality is invariant under component-refining relabellings.** -/
theorem isNormal_relabel_iff {A : LSTower B n Q} {π : Q →o P} (hA : A.IsCompRefining π) :
    (A.relabel π).IsNormal ↔ A.IsNormal := by
  refine ⟨IsNormal.of_relabel, fun h => ?_⟩
  rw [isNormal_iff_forall_isIso]
  intro R
  obtain ⟨d, hcd, -⟩ := h.isIso ⟨_, R.map.lift hA⟩
  exact R.map.isIso_ofInverse d.toFun d.isCoarsening fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun hcd) s

/-- **Terminal coarsenings stay terminal after a component-refining relabelling.** -/
theorem isTop_relabel {A : LSTower B n Q} {π : Q →o P} (hA : A.IsCompRefining π) {R : Out A}
    (hR : IsTop R) : IsTop (R.relabel π) := by
  intro R'
  obtain ⟨h, eh⟩ := hR ⟨_, R'.map.lift hA⟩
  have eh' : ∀ s, h.toFun (R'.map.toFun s) = R.map.toFun s := fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun eh) s
  refine ⟨⟨h.toFun, h.isCoarsening, StratCoarsening.functor_ext fun y => ?_⟩,
    Coarsening.ext fun s => eh' s⟩
  obtain ⟨s, rfl⟩ := R'.map.surjective y
  change π (R.tgt.label.obj (h.toFun (R'.map.toFun s))) = R'.tgt.label.obj (R'.map.toFun s)
  have e1 := R.map.label_obj s
  have e2 := R'.map.label_obj s
  rw [eh', e1, e2]
  rfl

/-- **Terminal coarsenings lift along component-refining relabellings.** -/
theorem isTop_lift {A : LSTower B n Q} {π : Q →o P} (hA : A.IsCompRefining π)
    {R : Out (A.relabel π)} (hR : IsTop R) :
    IsTop (⟨R.map.liftTgt hA, R.map.lift hA⟩ : Out A) := by
  intro R'
  obtain ⟨h, eh⟩ := hR (R'.relabel π)
  have eh' : ∀ s, h.toFun (R'.map.toFun s) = R.map.toFun s := fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun eh) s
  refine ⟨⟨h.toFun, h.isCoarsening, StratCoarsening.functor_ext fun y => ?_⟩,
    Coarsening.ext fun s => eh' s⟩
  obtain ⟨s, rfl⟩ := R'.map.surjective y
  change R.map.liftFun (h.toFun (R'.map.toFun s)) = R'.tgt.label.obj (R'.map.toFun s)
  rw [eh', R.map.liftFun_apply hA, R'.map.label_obj]

/-! ### Transverse signatures and the cone criterion under relabelling -/

/-- **Refining the labels does not increase transverse signatures.** -/
theorem tdimSig_le_tdimSig_relabel (A : LSTower B n Q) (π : Q →o P) (x : A.top) :
    A.tdimSig x ≤ (A.relabel π).tdimSig x := by
  set L := A.localBraceOver x _ rfl
  obtain ⟨h, eh⟩ := (isTop_nf (L.relabel π)) (L.nf.relabel π)
  have e : h.toFun (L.nf.map.toFun (A.apex x)) = (L.relabel π).nf.map.toFun (A.apex x) :=
    DFunLike.congr_fun (congrArg Coarsening.toFun eh) _
  have := h.dimSig_le (L.nf.map.toFun (A.apex x))
  rw [e] at this
  exact this

/-- **Transverse signatures are invariant under component-refining relabellings** of the local
brace. -/
theorem tdimSig_relabel {A : LSTower B n Q} {π : Q →o P} (x : A.top)
    (hA : (A.localBraceOver x _ rfl).IsCompRefining π) :
    (A.relabel π).tdimSig x = A.tdimSig x := by
  set L := A.localBraceOver x _ rfl
  have hR : IsTop (L.nf.relabel π) := isTop_relabel hA (isTop_nf L)
  exact (A.relabel π).tdimSig_eq_of_isTop x rfl hR

/-- The image of `t` is the only element of the target of `R` with its label. -/
def OwnLabel {C : Type*} [Category C] {L : LSTower B n C} (R : Out L) (t : L.top) : Prop :=
  ∀ y, R.tgt.label.obj y = R.tgt.label.obj (R.map.toFun t) → y = R.map.toFun t

/-- `OwnLabel` passes along a factorisation with a factorisation back. -/
theorem OwnLabel.of_factor {C : Type*} [Category C] {L : LSTower B n C} {R R' : Out L}
    {t : L.top} (h : OwnLabel R' t) (f : Coarsening R'.tgt R.tgt) (ef : R'.map.comp f = R.map)
    (g : Coarsening R.tgt R'.tgt) (eg : R.map.comp g = R'.map) : OwnLabel R t := by
  have ef' : ∀ s, f.toFun (R'.map.toFun s) = R.map.toFun s := fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun ef) s
  have eg' : ∀ s, g.toFun (R.map.toFun s) = R'.map.toFun s := fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun eg) s
  have hl : ∀ {X Y : LSTower B n C} (c : Coarsening X Y) (e : X.top),
      Y.label.obj (c.toFun e) = X.label.obj e := fun c e => Functor.congr_obj c.label e
  intro y hy
  obtain ⟨s, rfl⟩ := R.map.surjective y
  have : R'.map.toFun s = R'.map.toFun t := by
    refine h _ ?_
    rw [← eg', ← eg', hl g, hl g, hy]
  rw [← ef', this, ef']

/-- `OwnLabel` does not depend on the choice of terminal coarsening. -/
theorem ownLabel_iff_of_isTop {C : Type*} [Category C] {L : LSTower B n C} {R R' : Out L}
    (hR : IsTop R) (hR' : IsTop R') (t : L.top) : OwnLabel R t ↔ OwnLabel R' t := by
  obtain ⟨f, ef⟩ := hR R'
  obtain ⟨g, eg⟩ := hR' R
  exact ⟨fun h => h.of_factor g eg f ef, fun h => h.of_factor f ef g eg⟩

/-- **The cone criterion** at `x`: the transverse signature of `x` is transversal, and the image of
the apex is the only element of the normal form of the local brace of `x` carrying its label. -/
def ConeCrit {C : Type*} [Category C] (A : LSTower B n C) (x : A.top) : Prop :=
  IsTransversal (A.tdimSig x) ∧ OwnLabel (A.localBraceOver x _ rfl).nf (A.apex x)

/-- The cone criterion can be read in any terminal coarsening of the local brace. -/
theorem coneCrit_iff_of_isTop {C : Type*} [Category C] (A : LSTower B n C) (x : A.top)
    {R : Out (A.localBraceOver x _ rfl)} (hR : IsTop R) :
    A.ConeCrit x ↔ IsTransversal (R.tgt.tower.dimSig (R.map.toFun (A.apex x))) ∧
      OwnLabel R (A.apex x) := by
  rw [ConeCrit, A.tdimSig_eq_of_isTop x rfl hR]
  exact and_congr Iff.rfl (ownLabel_iff_of_isTop (isTop_nf _) hR _)

/-- **The cone criterion is invariant under component-refining relabellings** of the local
brace. -/
theorem coneCrit_relabel_iff {A : LSTower B n Q} {π : Q →o P} (x : A.top)
    (hA : (A.localBraceOver x _ rfl).IsCompRefining π) :
    (A.relabel π).ConeCrit x ↔ A.ConeCrit x := by
  set L := A.localBraceOver x _ rfl
  have hR : IsTop (L.nf.relabel π) := isTop_relabel hA (isTop_nf L)
  rw [coneCrit_iff_of_isTop (A.relabel π) x hR, coneCrit_iff_of_isTop A x (isTop_nf L)]
  refine and_congr Iff.rfl ⟨fun h y hy => h y (congrArg π hy), fun h y hy => ?_⟩
  obtain ⟨s, rfl⟩ := L.nf.map.surjective y
  refine h _ ?_
  have e1 := L.nf.map.label_obj s
  have e2 := L.nf.map.label_obj (A.apex x)
  change π (L.nf.tgt.label.obj (L.nf.map.toFun s)) =
    π (L.nf.tgt.label.obj (L.nf.map.toFun (A.apex x))) at hy
  rw [e1, e2] at hy
  rw [e1, e2]
  exact hA s (A.apex x) (SameComp.of_le (g := (L.relabel π).label.obj) (.inl s.2) hy)

end LSTower

end FCT.Truss
