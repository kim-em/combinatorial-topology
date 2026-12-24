module

public import FCT.ManifoldDiagram.CellDiagram
public import FCT.Geometry.ReducedBrace

/-!
# The degeneracy normal form (MD arXiv:2208.13758, §2.4)

MD §2.4 bases combinatorial cell diagrams (MD Defn. 2.4.9, 2.4.10) on the claim
`NF((T, g)†) = NF(T, g)†`.  With `NF` the coarsening normal form this is false
(`LSTower.not_nf_dual_rsrConst`, `FCT.ManifoldDiagram.CellDiagram`): duality exchanges coarsenings
and degeneracies (`STower.isCoarsening_iff_isDegeneracy_dual`), so `NF(T)†` is normal for the dual
class of maps.  This file builds that dual normal form and proves the corrected statement.

* `STower.undual`, `LSTower.undual`: a tower over `Bᵒᵈ` labelled in `Cᵒᵖ`, read as a tower over
  `B` labelled in `C` (dualise every bundle once more; the base `Bᵒᵈᵒᵈ` is `B` by definition).
* `Bundle.HomOver.flip`, `unflip`: maps `p† → p'` over `a` are maps `p → p'†` over the flipped
  base map, with the same function; `flip` exchanges coarsenings and degeneracies
  (`flip_isDegeneracy_iff`, `flip_isCoarsening_iff`).  At tower level:
  `STower.isCoarsening_dual_iff_isDegeneracy_undual` and its three companions.
* `LSTower.Degeneracy A D`: a labelled degeneracy (fibrewise singular surjections, labels
  carried strictly), with `id`, `comp`, `surjective` and rigidity `Degeneracy.eq_id`.
  `DOut A`, preordered by factorisation; `LSTower.IsDNormal A` (**degeneracy-normal**): the
  identity is terminal among outgoing degeneracies.
* **`LSTower.isDNormal_iff_isNormal_dual`**: `A` is degeneracy-normal iff `A†` is normal;
  **`LSTower.isNormal_iff_isDNormal_dual`**: `A` is normal iff `A†` is degeneracy-normal.
* **`LSTower.exists_isTopD`**: every labelled tower has a terminal outgoing degeneracy, read off
  from `NF(A†)`; `LSTower.dnf A`, the **degeneracy normal form**.
  `isTopD_iff_isDNormal_tgt` (terminal iff degeneracy-normal target), `isDNormal_tgt_of_isTopD`,
  **`existsUnique_isoD_of_isTopD`** (unique up to unique compatible isomorphism) and
  `Degeneracy.eq_of_isDNormal` (uniqueness of the arrow).
* `LSTower.toDualUndual`, `toUndualDual` (with `toDualUndual_isIso`, `toUndualDual_isIso`):
  `A ≅ (A†)` read over `B`, and `E ≅ (E read over B)†`, by canonical labelled coarsening
  isomorphisms.
* **The corrected duality of normal forms.**  **`LSTower.isTop_dual_dnf`**: `DNF(A)†` is a normal
  form of `A†`, so `NF(A†) ≅ DNF(A)†` (**`nf_dual_iso_dnf`**); **`LSTower.isTopD_dual_nf`**:
  `NF(A)†` is a degeneracy normal form of `A†`, so `DNF(A†) ≅ NF(A)†` (**`dnf_dual_iso_nf`**).
  In MD's `NF((T, g)†) = NF(T, g)†` one side must therefore be read as the degeneracy normal form.
  For the counterexample `rsrConst` this gives `NF(T†) ≅ DNF(T)†`
  (`nonempty_coarsening_nf_dual_dnf_rsrConst`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OrderDual

universe u u₁ v₁

private lemma fin2_one_sub_eq_zero_iff (i : Fin 2) : 1 - i = 0 ↔ i = 1 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

private lemma fin2_one_sub_eq_one_iff (i : Fin 2) : 1 - i = 1 ↔ i = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

/-! ### Flipping maps between order duals -/

/-- A monotone map out of an order dual, read as a map into an order dual. -/
def flipDual {X Y : Type*} [PartialOrder X] [PartialOrder Y] (a : Xᵒᵈ →o Y) : X →o Yᵒᵈ :=
  ⟨fun x => toDual (a (toDual x)), fun _ _ h => a.monotone h⟩

/-- A monotone map into an order dual, read as a map out of an order dual. -/
def unflipDual {X Y : Type*} [PartialOrder X] [PartialOrder Y] (b : X →o Yᵒᵈ) : Xᵒᵈ →o Y :=
  ⟨fun x => ofDual (b (ofDual x)), fun _ _ h => b.monotone h⟩

@[simp] lemma flipDual_apply {X Y : Type*} [PartialOrder X] [PartialOrder Y] (a : Xᵒᵈ →o Y) (x : X) :
    flipDual a x = toDual (a (toDual x)) := rfl

@[simp] lemma unflipDual_apply {X Y : Type*} [PartialOrder X] [PartialOrder Y] (b : X →o Yᵒᵈ) (x : Xᵒᵈ) :
    unflipDual b x = ofDual (b (ofDual x)) := rfl

/-! ### Flipping bundle maps -/

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'}

/-- **Degeneracies over a base map, read in the total posets**: singular elements stay singular,
and every element over `a x` is the image of an element over `x`. -/
theorem isDegeneracy_iff {a : E →o E'} (c : HomOver p p' a) : c.IsDegeneracy ↔
    (∀ s, p.dim s = 0 → p'.dim (c.toFun s) = 0) ∧
      ∀ x t, p'.proj t = a x → ∃ s, p.proj s = x ∧ c.toFun s = t := by
  constructor
  · intro hc
    refine ⟨fun s hs => ?_, fun x t ht => ?_⟩
    · have := (hc (p.proj s)).1 ⟨s, rfl⟩ hs
      rw [← p'.dim_val] at this
      exact this
    · obtain ⟨s, hs⟩ := (hc x).2 ⟨t, ht⟩
      exact ⟨s.1, s.2, congrArg Subtype.val hs⟩
  · rintro ⟨h₁, h₂⟩ x
    refine ⟨fun s hs => ?_, fun t => ?_⟩
    · exact (p'.dim_val ((c.fib x).toFun s)).symm.trans (h₁ s.1 ((p.dim_val s).trans hs))
    · obtain ⟨s, hs, hst⟩ := h₂ x t.1 t.2
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

/-- A map `p† → p'` over `a`, read as a map `p → p'†` over the flipped base map. -/
def flip {a : Eᵒᵈ →o E'} (c : HomOver p.dual p' a) : HomOver p p'.dual (flipDual a) where
  toFun := flipDual c.toFun
  proj_toFun e := congrArg toDual (c.proj_toFun (toDual e))
  frame_mono x s t h := c.frame_mono (toDual x) (s := ⟨toDual s.1, s.2⟩) (t := ⟨toDual t.1, t.2⟩) h

/-- A map `p → p'†` over `b`, read as a map `p† → p'` over the unflipped base map. -/
def unflip {b : E →o E'ᵒᵈ} (c : HomOver p p'.dual b) : HomOver p.dual p' (unflipDual b) where
  toFun := unflipDual c.toFun
  proj_toFun e := congrArg ofDual (c.proj_toFun (ofDual e))
  frame_mono x s t h := c.frame_mono (ofDual x) (s := ⟨ofDual s.1, s.2⟩) (t := ⟨ofDual t.1, t.2⟩) h

/-- **Flipping turns coarsenings into degeneracies.** -/
theorem flip_isDegeneracy_iff {a : Eᵒᵈ →o E'} (c : HomOver p.dual p' a) :
    c.flip.IsDegeneracy ↔ c.IsCoarsening := by
  rw [isDegeneracy_iff, Bundle.HomOver.isCoarsening_iff]
  refine and_congr ⟨fun h s hs => ?_, fun h s hs => ?_⟩ ⟨fun h x t ht => ?_, fun h x t ht => ?_⟩
  · have hs' : p.dim (ofDual s) = 0 := (fin2_one_sub_eq_one_iff _).1 hs
    exact (fin2_one_sub_eq_zero_iff _).1 (h (ofDual s) hs')
  · have := h (toDual s) ((fin2_one_sub_eq_one_iff _).2 hs)
    exact (fin2_one_sub_eq_zero_iff _).2 this
  · obtain ⟨s, hs, hst⟩ := h (ofDual x) (toDual t) (congrArg toDual ht)
    exact ⟨toDual s, congrArg toDual hs, congrArg ofDual hst⟩
  · obtain ⟨s, hs, hst⟩ := h (toDual x) (ofDual t) (congrArg ofDual ht)
    exact ⟨ofDual s, congrArg ofDual hs, congrArg toDual hst⟩

/-- **Flipping turns degeneracies into coarsenings.** -/
theorem flip_isCoarsening_iff {a : Eᵒᵈ →o E'} (c : HomOver p.dual p' a) :
    c.flip.IsCoarsening ↔ c.IsDegeneracy := by
  rw [isDegeneracy_iff, Bundle.HomOver.isCoarsening_iff]
  refine and_congr ⟨fun h s hs => ?_, fun h s hs => ?_⟩ ⟨fun h x t ht => ?_, fun h x t ht => ?_⟩
  · have hs' : p.dim (ofDual s) = 1 := (fin2_one_sub_eq_zero_iff _).1 hs
    exact (fin2_one_sub_eq_one_iff _).1 (h (ofDual s) hs')
  · have := h (toDual s) ((fin2_one_sub_eq_zero_iff _).2 hs)
    exact (fin2_one_sub_eq_one_iff _).2 this
  · obtain ⟨s, hs, hst⟩ := h (ofDual x) (toDual t) (congrArg toDual ht)
    exact ⟨toDual s, congrArg toDual hs, congrArg ofDual hst⟩
  · obtain ⟨s, hs, hst⟩ := h (toDual x) (ofDual t) (congrArg ofDual ht)
    exact ⟨ofDual s, congrArg ofDual hs, congrArg toDual hst⟩

/-- **Unflipping turns degeneracies into coarsenings.** -/
theorem unflip_isCoarsening_iff {b : E →o E'ᵒᵈ} (c : HomOver p p'.dual b) :
    c.unflip.IsCoarsening ↔ c.IsDegeneracy :=
  (flip_isDegeneracy_iff c.unflip).symm

/-- **Unflipping turns coarsenings into degeneracies.** -/
theorem unflip_isDegeneracy_iff {b : E →o E'ᵒᵈ} (c : HomOver p p'.dual b) :
    c.unflip.IsDegeneracy ↔ c.IsCoarsening :=
  (flip_isCoarsening_iff c.unflip).symm

end Bundle.HomOver

/-! ### Undualising towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- **A tower over `Bᵒᵈ`, read over `B`**: dualise every bundle.  The base `Bᵒᵈᵒᵈ` is `B` by
definition. -/
def undual : {n : ℕ} → {F : PartOrd.{u}} → STower (PartOrd.of Bᵒᵈ) n F →
    STower B n (PartOrd.of Fᵒᵈ)
  | _, _, base => base
  | _, _, snoc T p => snoc (undual T) p.dual

/-- `flipDual` on bundled posets. -/
def flipMap {F F' : PartOrd.{u}} (g : PartOrd.of Fᵒᵈ →o F') : F →o PartOrd.of F'ᵒᵈ :=
  ⟨fun x => toDual (g (toDual x)), fun _ _ h => g.monotone h⟩

/-- `unflipDual` on bundled posets. -/
def unflipMap {G F : PartOrd.{u}} (h : G →o PartOrd.of Fᵒᵈ) : PartOrd.of Gᵒᵈ →o F :=
  ⟨fun x => ofDual (h (ofDual x)), fun _ _ h' => h.monotone h'⟩

@[simp] lemma flipMap_apply {F F' : PartOrd.{u}} (g : PartOrd.of Fᵒᵈ →o F') (x : F) :
    flipMap g x = toDual (g (toDual x)) := rfl

@[simp] lemma unflipMap_apply {G F : PartOrd.{u}} (h : G →o PartOrd.of Fᵒᵈ)
    (x : PartOrd.of Gᵒᵈ) : unflipMap h x = ofDual (h (ofDual x)) := rfl

private lemma flipMap_eq_id_iff (g : PartOrd.of Bᵒᵈ →o PartOrd.of Bᵒᵈ) :
    (flipMap g : B →o B) = OrderHom.id ↔ g = OrderHom.id :=
  ⟨fun h => OrderHom.ext _ _ (funext fun e => congrArg ofDual (DFunLike.congr_fun h (ofDual e))),
    fun h => h ▸ rfl⟩

private lemma unflipMap_eq_id_iff (g : PartOrd.of Bᵒᵈ →o PartOrd.of Bᵒᵈ) :
    (unflipMap g : B →o B) = OrderHom.id ↔ g = OrderHom.id :=
  ⟨fun h => OrderHom.ext _ _ (funext fun e => congrArg toDual (DFunLike.congr_fun h (toDual e))),
    fun h => h ▸ rfl⟩

/-- **Coarsenings out of a dual are degeneracies into the undual.** -/
theorem isCoarsening_dual_iff_isDegeneracy_undual : {n : ℕ} → {F F' : PartOrd.{u}} →
    (T : STower B n F) → (T' : STower (PartOrd.of Bᵒᵈ) n F') → (g : PartOrd.of Fᵒᵈ →o F') →
    (T.dual.IsCoarsening T' g ↔ T.IsDegeneracy T'.undual (flipMap g))
  | 0, _, _, base, base, g => (flipMap_eq_id_iff g).symm
  | _ + 1, _, _, snoc T p, snoc T' p', g => by
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      exact ⟨flipMap a, (isCoarsening_dual_iff_isDegeneracy_undual T T' a).1 ha, c.flip, rfl,
        c.flip_isDegeneracy_iff.2 hc⟩
    · rintro ⟨b, hb, d, hdg, hd⟩
      refine ⟨unflipMap b, (isCoarsening_dual_iff_isDegeneracy_undual T T' _).2 hb, d.unflip, ?_,
        d.unflip_isCoarsening_iff.2 hd⟩
      ext e
      exact congrArg ofDual (DFunLike.congr_fun hdg (ofDual e))

/-- **Degeneracies out of a dual are coarsenings into the undual.** -/
theorem isDegeneracy_dual_iff_isCoarsening_undual : {n : ℕ} → {F F' : PartOrd.{u}} →
    (T : STower B n F) → (T' : STower (PartOrd.of Bᵒᵈ) n F') → (g : PartOrd.of Fᵒᵈ →o F') →
    (T.dual.IsDegeneracy T' g ↔ T.IsCoarsening T'.undual (flipMap g))
  | 0, _, _, base, base, g => (flipMap_eq_id_iff g).symm
  | _ + 1, _, _, snoc T p, snoc T' p', g => by
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      exact ⟨flipMap a, (isDegeneracy_dual_iff_isCoarsening_undual T T' a).1 ha, c.flip, rfl,
        c.flip_isCoarsening_iff.2 hc⟩
    · rintro ⟨b, hb, d, hdg, hd⟩
      refine ⟨unflipMap b, (isDegeneracy_dual_iff_isCoarsening_undual T T' _).2 hb, d.unflip, ?_,
        d.unflip_isDegeneracy_iff.2 hd⟩
      ext e
      exact congrArg ofDual (DFunLike.congr_fun hdg (ofDual e))

/-- **Coarsenings into a dual are degeneracies out of the undual.** -/
theorem isCoarsening_dual_iff_isDegeneracy_undual' : {n : ℕ} → {G F : PartOrd.{u}} →
    (S : STower (PartOrd.of Bᵒᵈ) n G) → (T : STower B n F) → (h : G →o PartOrd.of Fᵒᵈ) →
    (S.IsCoarsening T.dual h ↔ S.undual.IsDegeneracy T (unflipMap h))
  | 0, _, _, base, base, h => (unflipMap_eq_id_iff h).symm
  | _ + 1, G, _, snoc S q, snoc T p, h => by
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      exact ⟨unflipMap a, (isCoarsening_dual_iff_isDegeneracy_undual' S T a).1 ha, c.unflip, rfl,
        c.unflip_isDegeneracy_iff.2 hc⟩
    · rintro ⟨b, hb, d, hdg, hd⟩
      refine ⟨flipMap b, (isCoarsening_dual_iff_isDegeneracy_undual' S T _).2 hb, d.flip, ?_,
        d.flip_isCoarsening_iff.2 hd⟩
      exact OrderHom.ext _ _ (funext fun e => congrArg toDual (DFunLike.congr_fun hdg (@toDual G e)))

/-- **Degeneracies into a dual are coarsenings out of the undual.** -/
theorem isDegeneracy_dual_iff_isCoarsening_undual' : {n : ℕ} → {G F : PartOrd.{u}} →
    (S : STower (PartOrd.of Bᵒᵈ) n G) → (T : STower B n F) → (h : G →o PartOrd.of Fᵒᵈ) →
    (S.IsDegeneracy T.dual h ↔ S.undual.IsCoarsening T (unflipMap h))
  | 0, _, _, base, base, h => (unflipMap_eq_id_iff h).symm
  | _ + 1, G, _, snoc S q, snoc T p, h => by
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      exact ⟨unflipMap a, (isDegeneracy_dual_iff_isCoarsening_undual' S T a).1 ha, c.unflip, rfl,
        c.unflip_isCoarsening_iff.2 hc⟩
    · rintro ⟨b, hb, d, hdg, hd⟩
      refine ⟨flipMap b, (isDegeneracy_dual_iff_isCoarsening_undual' S T _).2 hb, d.flip, ?_,
        d.flip_isDegeneracy_iff.2 hd⟩
      exact OrderHom.ext _ _ (funext fun e => congrArg toDual (DFunLike.congr_fun hdg (@toDual G e)))

/-- The identity is a degeneracy. -/
lemma IsDegeneracy.id {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.IsDegeneracy T OrderHom.id :=
  (isDegeneracy_iff_isCoarsening_dual T T _).2 (IsCoarsening.id T.dual)

/-- Degeneracies compose. -/
lemma IsDegeneracy.comp {n : ℕ} {F F' F'' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {T'' : STower B n F''} {f : F →o F'} {g : F' →o F''}
    (hf : T.IsDegeneracy T' f) (hg : T'.IsDegeneracy T'' g) : T.IsDegeneracy T'' (g.comp f) :=
  (isDegeneracy_iff_isCoarsening_dual T T'' _).2
    (((isDegeneracy_iff_isCoarsening_dual T T' f).1 hf).comp
      ((isDegeneracy_iff_isCoarsening_dual T' T'' g).1 hg))

/-- Total maps of tower degeneracies are surjective. -/
lemma IsDegeneracy.surjective {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsDegeneracy T' f) : Function.Surjective f := by
  intro y
  obtain ⟨x, hx⟩ := ((isDegeneracy_iff_isCoarsening_dual T T' f).1 hf).surjective (toDual y)
  exact ⟨ofDual x, congrArg ofDual hx⟩

/-- **Rigidity for degeneracies**: a degeneracy of a tower to itself is the identity. -/
theorem IsDegeneracy.eq_id {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {f : F →o F}
    (h : T.IsDegeneracy T f) : f = OrderHom.id := by
  have := ((isDegeneracy_iff_isCoarsening_dual T T f).1 h).eq_id
  exact (dualMap_eq_id_iff f).1 this

end STower

/-! ### Labelled degeneracies -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- The labelling of the dual, as a functor on its own. -/
def opLabel {X : PartOrd.{u}} (L : X ⥤ C) : PartOrd.of Xᵒᵈ ⥤ Cᵒᵖ where
  obj a := Opposite.op (L.obj (@ofDual X a))
  map {a a'} f := (L.map (homOfLE (show @ofDual X a' ≤ @ofDual X a from leOfHom f))).op
  map_id _ := by rw [← op_id, ← L.map_id]; rfl
  map_comp _ _ := by rw [← op_comp, ← L.map_comp]; rfl

/-- A labelling in `Cᵒᵖ`, read on the order dual in `C`. -/
def unopLabel {X : PartOrd.{u}} (L : X ⥤ Cᵒᵖ) : PartOrd.of Xᵒᵈ ⥤ C where
  obj a := Opposite.unop (L.obj (@ofDual X a))
  map {a a'} f := (L.map (homOfLE (show @ofDual X a' ≤ @ofDual X a from leOfHom f))).unop
  map_id a := by
    change (L.map (𝟙 (@ofDual X a))).unop = _
    rw [L.map_id]; rfl
  map_comp _ _ := by rw [← unop_comp, ← L.map_comp]; rfl

lemma dual_label_eq (A : LSTower B n C) : A.dual.label = opLabel A.label := rfl

/-- **A labelled tower over `Bᵒᵈ` with labels in `Cᵒᵖ`, read over `B` with labels in `C`.** -/
def undual (D : LSTower (PartOrd.of Bᵒᵈ) n Cᵒᵖ) : LSTower B n C :=
  ⟨PartOrd.of D.topᵒᵈ, D.tower.undual, unopLabel D.label⟩

/-- A labelled **degeneracy** of labelled snoc towers: a degeneracy whose top total map carries
the labels strictly. -/
structure Degeneracy (A D : LSTower B n C) where
  /-- The top total map. -/
  toFun : A.top →o D.top
  isDegeneracy : A.tower.IsDegeneracy D.tower toFun
  label : toFun.monotone.functor ⋙ D.label = A.label

namespace Degeneracy

variable {A D W : LSTower B n C}

theorem ext {c d : Degeneracy A D} (h : ∀ e, c.toFun e = d.toFun e) : c = d := by
  rcases c with ⟨f, _, _⟩
  rcases d with ⟨g, _, _⟩
  obtain rfl : f = g := OrderHom.ext _ _ (funext h)
  rfl

variable (A) in
/-- The identity degeneracy. -/
def id : Degeneracy A A where
  toFun := OrderHom.id
  isDegeneracy := STower.IsDegeneracy.id A.tower
  label := rfl

/-- Composition, in diagrammatic order. -/
def comp (c : Degeneracy A D) (d : Degeneracy D W) : Degeneracy A W where
  toFun := d.toFun.comp c.toFun
  isDegeneracy := c.isDegeneracy.comp d.isDegeneracy
  label := by rw [Coarsening.functor_comp, Functor.assoc, d.label, c.label]

@[simp] lemma comp_toFun (c : Degeneracy A D) (d : Degeneracy D W) (e : A.top) :
    (c.comp d).toFun e = d.toFun (c.toFun e) := rfl

@[simp] lemma id_toFun (e : A.top) : (Degeneracy.id A).toFun e = e := rfl

lemma surjective (c : Degeneracy A D) : Function.Surjective c.toFun :=
  c.isDegeneracy.surjective

/-- Degeneracies are epimorphisms. -/
lemma cancel {W' : LSTower B n C} (c : Degeneracy A D) {d d' : Degeneracy D W'}
    (h : ∀ e, d.toFun (c.toFun e) = d'.toFun (c.toFun e)) : d = d' :=
  ext fun e => by obtain ⟨a, rfl⟩ := c.surjective e; exact h a

/-- **Rigidity**: a labelled degeneracy of a tower to itself is the identity. -/
theorem eq_id (c : Degeneracy A A) : c = Degeneracy.id A :=
  ext fun e => by rw [STower.IsDegeneracy.eq_id c.isDegeneracy]; rfl

/-- A labelled degeneracy is an **isomorphism** if it has a two-sided inverse degeneracy. -/
def IsIso (c : Degeneracy A D) : Prop :=
  ∃ d : Degeneracy D A, c.comp d = Degeneracy.id A ∧ d.comp c = Degeneracy.id D

/-- A degeneracy with a retraction is an isomorphism. -/
theorem isIso_of_comp_eq_id {c : Degeneracy A D} {d : Degeneracy D A}
    (h : c.comp d = Degeneracy.id A) : c.IsIso := by
  refine ⟨d, h, c.cancel fun e => ?_⟩
  have := congrArg (fun k : Degeneracy A A => k.toFun e) h
  simp only [comp_toFun, id_toFun] at this ⊢
  rw [this]

end Degeneracy

/-- An **outgoing degeneracy** of `A`. -/
structure DOut (A : LSTower B n C) where
  /-- The target. -/
  tgt : LSTower B n C
  /-- The degeneracy. -/
  map : Degeneracy A tgt

variable {A : LSTower B n C}

/-- Outgoing degeneracies are preordered by factorisation: `R ≤ R'` iff `R'` factors through
`R`. -/
instance : Preorder (DOut A) where
  le R R' := ∃ h : Degeneracy R.tgt R'.tgt, R.map.comp h = R'.map
  le_refl R := ⟨Degeneracy.id _, Degeneracy.ext fun _ => rfl⟩
  le_trans R R' R'' := by
    rintro ⟨h, e⟩ ⟨h', e'⟩
    refine ⟨h.comp h', ?_⟩
    rw [← e', ← e]
    exact Degeneracy.ext fun _ => rfl

/-- Factorisations through an outgoing degeneracy are unique. -/
lemma DOut.factor_unique {R R' : DOut A} {h h' : Degeneracy R.tgt R'.tgt}
    (e : R.map.comp h = R'.map) (e' : R.map.comp h' = R'.map) : h = h' :=
  R.map.cancel fun a => by
    have := congrArg (fun c : Degeneracy A R'.tgt => c.toFun a) (e.trans e'.symm)
    exact this

/-- The identity as an outgoing degeneracy. -/
def DOut.refl (A : LSTower B n C) : DOut A := ⟨A, Degeneracy.id A⟩

/-- A labelled tower is **degeneracy-normal** if the identity is its terminal outgoing
degeneracy: every degeneracy out of it has a retraction. -/
def IsDNormal (A : LSTower B n C) : Prop := IsTop (DOut.refl A)

/-! ### Duality between coarsenings and degeneracies, labelled -/

section Conversions

variable {A : LSTower B n C} {D : LSTower B n C} {E : LSTower (PartOrd.of Bᵒᵈ) n Cᵒᵖ}

/-- The dual of a labelled degeneracy is a labelled coarsening. -/
def Degeneracy.dual (d : Degeneracy A D) : Coarsening A.dual D.dual where
  toFun := Tower.dualMap d.toFun
  isCoarsening := (STower.isDegeneracy_iff_isCoarsening_dual _ _ _).1 d.isDegeneracy
  label := congrArg opLabel d.label

/-- The dual of a labelled coarsening is a labelled degeneracy. -/
def Coarsening.dualDeg (c : Coarsening A D) : Degeneracy A.dual D.dual where
  toFun := Tower.dualMap c.toFun
  isDegeneracy := (STower.isCoarsening_iff_isDegeneracy_dual _ _ _).1 c.isCoarsening
  label := congrArg opLabel c.label

/-- A labelled coarsening between duals comes from a labelled degeneracy. -/
def Degeneracy.ofDualCrs (c : Coarsening A.dual D.dual) : Degeneracy A D where
  toFun := STower.undualMap c.toFun
  isDegeneracy := (STower.isDegeneracy_iff_isCoarsening_dual _ _ _).2 c.isCoarsening
  label := congrArg unopLabel c.label

/-- A labelled degeneracy between duals comes from a labelled coarsening. -/
def Coarsening.ofDualDeg (c : Degeneracy A.dual D.dual) : Coarsening A D where
  toFun := STower.undualMap c.toFun
  isCoarsening := (STower.isCoarsening_iff_isDegeneracy_dual _ _ _).2 c.isDegeneracy
  label := congrArg unopLabel c.label

/-- A coarsening out of `A†` is a degeneracy out of `A`. -/
def Coarsening.undualDeg (c : Coarsening A.dual E) : Degeneracy A E.undual where
  toFun := STower.flipMap c.toFun
  isDegeneracy := (STower.isCoarsening_dual_iff_isDegeneracy_undual _ _ _).1 c.isCoarsening
  label := congrArg unopLabel c.label

/-- A degeneracy out of `A†` is a coarsening out of `A`. -/
def Degeneracy.undualCrs (c : Degeneracy A.dual E) : Coarsening A E.undual where
  toFun := STower.flipMap c.toFun
  isCoarsening := (STower.isDegeneracy_dual_iff_isCoarsening_undual _ _ _).1 c.isDegeneracy
  label := congrArg unopLabel c.label

/-- A degeneracy into `A` is a coarsening into `A†`. -/
def Degeneracy.toCrsDual (c : Degeneracy E.undual A) : Coarsening E A.dual where
  toFun := STower.flipMap c.toFun
  isCoarsening := (STower.isCoarsening_dual_iff_isDegeneracy_undual' _ _ _).2 c.isDegeneracy
  label := congrArg opLabel c.label

/-- A coarsening into `A` is a degeneracy into `A†`. -/
def Coarsening.toDegDual (c : Coarsening E.undual A) : Degeneracy E A.dual where
  toFun := STower.flipMap c.toFun
  isDegeneracy := (STower.isDegeneracy_dual_iff_isCoarsening_undual' _ _ _).2 c.isCoarsening
  label := congrArg opLabel c.label

end Conversions

/-! ### Dualising and undualising are inverse -/

/-- `A` coarsens to `(A†)` read back over `B` by the canonical bijection. -/
def toDualUndual (A : LSTower B n C) : Coarsening A A.dual.undual where
  toFun := STower.flipMap OrderHom.id
  isCoarsening := (STower.isDegeneracy_dual_iff_isCoarsening_undual _ _ _).1
    (STower.IsDegeneracy.id A.tower.dual)
  label := rfl

/-- `(A†)` read back over `B` coarsens to `A` by the canonical bijection. -/
def ofDualUndual (A : LSTower B n C) : Coarsening A.dual.undual A where
  toFun := STower.unflipMap OrderHom.id
  isCoarsening := (STower.isDegeneracy_dual_iff_isCoarsening_undual' _ _ _).1
    (STower.IsDegeneracy.id A.tower.dual)
  label := rfl

/-- **`A` and `(A†)` read back over `B` are isomorphic.** -/
theorem toDualUndual_isIso (A : LSTower B n C) : A.toDualUndual.IsIso :=
  ⟨A.ofDualUndual, Coarsening.ext fun _ => rfl, Coarsening.ext fun _ => rfl⟩

/-- A tower over `Bᵒᵈ` coarsens to the dual of its reading over `B`. -/
def toUndualDual (E : LSTower (PartOrd.of Bᵒᵈ) n Cᵒᵖ) : Coarsening E E.undual.dual where
  toFun := STower.flipMap OrderHom.id
  isCoarsening := (STower.isCoarsening_dual_iff_isDegeneracy_undual' _ _ _).2
    (STower.IsDegeneracy.id E.tower.undual)
  label := rfl

/-- The dual of the reading over `B` coarsens back to the tower over `Bᵒᵈ`. -/
def ofUndualDual (E : LSTower (PartOrd.of Bᵒᵈ) n Cᵒᵖ) : Coarsening E.undual.dual E where
  toFun := STower.unflipMap OrderHom.id
  isCoarsening := (STower.isCoarsening_dual_iff_isDegeneracy_undual _ _ _).2
    (STower.IsDegeneracy.id E.tower.undual)
  label := rfl

/-- **A tower over `Bᵒᵈ` and the dual of its reading over `B` are isomorphic.** -/
theorem toUndualDual_isIso (E : LSTower (PartOrd.of Bᵒᵈ) n Cᵒᵖ) : E.toUndualDual.IsIso :=
  ⟨E.ofUndualDual, Coarsening.ext fun _ => rfl, Coarsening.ext fun _ => rfl⟩

/-! ### Degeneracy-normal towers and duality -/

/-- **A tower is degeneracy-normal iff its dual is normal.** -/
theorem isDNormal_iff_isNormal_dual (A : LSTower B n C) : A.IsDNormal ↔ A.dual.IsNormal := by
  constructor
  · intro hA R
    obtain ⟨k, hk⟩ := hA ⟨R.tgt.undual, R.map.undualDeg⟩
    refine ⟨k.toCrsDual, Coarsening.ext fun e => ?_⟩
    have := congrArg (fun m : Degeneracy A A => m.toFun (ofDual e)) hk
    exact congrArg toDual this
  · intro hA R
    obtain ⟨h, hh⟩ := hA ⟨R.tgt.dual, R.map.dual⟩
    refine ⟨Degeneracy.ofDualCrs h, Degeneracy.ext fun e => ?_⟩
    have := congrArg (fun m : Coarsening A.dual A.dual => m.toFun (toDual e)) hh
    exact congrArg ofDual this

/-- **A tower is normal iff its dual is degeneracy-normal.** -/
theorem isNormal_iff_isDNormal_dual (A : LSTower B n C) : A.IsNormal ↔ A.dual.IsDNormal := by
  constructor
  · intro hA R
    obtain ⟨k, hk⟩ := hA ⟨R.tgt.undual, R.map.undualCrs⟩
    refine ⟨k.toDegDual, Degeneracy.ext fun e => ?_⟩
    have := congrArg (fun m : Coarsening A A => m.toFun (ofDual e)) hk
    exact congrArg toDual this
  · intro hA R
    obtain ⟨h, hh⟩ := hA ⟨R.tgt.dual, R.map.dualDeg⟩
    refine ⟨Coarsening.ofDualDeg h, Coarsening.ext fun e => ?_⟩
    have := congrArg (fun m : Degeneracy A.dual A.dual => m.toFun (toDual e)) hh
    exact congrArg ofDual this

/-! ### The degeneracy normal form -/

/-- **Every labelled tower has a terminal outgoing degeneracy**: read the normal form of the
dual, `NF(A†)`, back over `B`. -/
theorem exists_isTopD (A : LSTower B n C) : ∃ R : DOut A, IsTop R := by
  refine ⟨⟨A.dual.nf.tgt.undual, A.dual.nf.map.undualDeg⟩, fun R' => ?_⟩
  obtain ⟨h, hh⟩ := A.dual.isTop_nf ⟨R'.tgt.dual, R'.map.dual⟩
  refine ⟨h.undualDeg, Degeneracy.ext fun e => ?_⟩
  have := congrArg (fun m : Coarsening A.dual A.dual.nf.tgt => m.toFun (toDual e)) hh
  exact congrArg toDual this

/-- **The degeneracy normal form**: a chosen terminal outgoing degeneracy. -/
noncomputable def dnf (A : LSTower B n C) : DOut A := (exists_isTopD A).choose

lemma isTopD_dnf (A : LSTower B n C) : IsTop A.dnf := (exists_isTopD A).choose_spec

/-- **The degeneracy normal form is degeneracy-normal.** -/
theorem isDNormal_tgt_of_isTopD {R : DOut A} (hR : IsTop R) : R.tgt.IsDNormal := fun R' => by
  obtain ⟨h, eh⟩ := hR ⟨R'.tgt, R.map.comp R'.map⟩
  refine ⟨h, R.map.cancel fun e => ?_⟩
  have := congrArg (fun k : Degeneracy A R.tgt => k.toFun e) eh
  simp only [Degeneracy.comp_toFun] at this
  simp only [DOut.refl]
  exact this

/-- **Terminal iff degeneracy-normal target.** -/
theorem isTopD_iff_isDNormal_tgt (R : DOut A) : IsTop R ↔ R.tgt.IsDNormal := by
  refine ⟨isDNormal_tgt_of_isTopD, fun hR => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isTopD A
  obtain ⟨h, eh⟩ := hQ R
  obtain ⟨k, hk⟩ := hR ⟨Q.tgt, h⟩
  have hQR : Q ≤ R := ⟨k, by
    rw [← eh]
    exact Degeneracy.ext fun e =>
      congrArg (fun m : Degeneracy R.tgt R.tgt => m.toFun (R.map.toFun e)) hk⟩
  exact fun R' => (hQ R').trans hQR

/-- **Degeneracy normal forms are unique up to unique compatible isomorphism.** -/
theorem existsUnique_isoD_of_isTopD {R R' : DOut A} (hR : IsTop R) (hR' : IsTop R') :
    ∃! h : Degeneracy R.tgt R'.tgt, R.map.comp h = R'.map ∧ h.IsIso := by
  obtain ⟨h, eh⟩ := hR' R
  obtain ⟨k, ek⟩ := hR R'
  have e1 : R.map.comp (h.comp k) = R.map :=
    calc R.map.comp (h.comp k) = (R.map.comp h).comp k := Degeneracy.ext fun _ => rfl
      _ = R.map := by rw [eh, ek]
  have hk : h.comp k = Degeneracy.id R.tgt :=
    DOut.factor_unique (R := R) (R' := R) e1 (Degeneracy.ext fun _ => rfl)
  refine ⟨h, ⟨eh, Degeneracy.isIso_of_comp_eq_id hk⟩, fun h' ⟨eh', _⟩ => ?_⟩
  exact DOut.factor_unique eh' eh

/-- **Uniqueness of the arrow**: two degeneracies into a degeneracy-normal tower are equal. -/
theorem Degeneracy.eq_of_isDNormal {D : LSTower B n C} (hD : D.IsDNormal)
    (c c' : Degeneracy A D) : c = c' := by
  have := Coarsening.eq_of_isNormal ((isDNormal_iff_isNormal_dual D).1 hD) c.dual c'.dual
  exact Degeneracy.ext fun e =>
    congrArg ofDual (DFunLike.congr_fun (congrArg Coarsening.toFun this) (toDual e))

/-! ### The corrected duality of normal forms -/

/-- **`DNF(A)†` is a normal form of `A†`.** -/
theorem isTop_dual_dnf (A : LSTower B n C) :
    IsTop (⟨A.dnf.tgt.dual, A.dnf.map.dual⟩ : Out A.dual) :=
  (isTop_iff_isNormal_tgt _).2
    ((isDNormal_iff_isNormal_dual _).1 (isDNormal_tgt_of_isTopD A.isTopD_dnf))

/-- **`NF(A†) ≅ DNF(A)†`**, by a unique isomorphism under `A†`: MD's `NF((T, g)†) = NF(T, g)†`
with the degeneracy normal form on the right. -/
theorem nf_dual_iso_dnf (A : LSTower B n C) :
    ∃! h : Coarsening A.dual.nf.tgt A.dnf.tgt.dual, A.dual.nf.map.comp h = A.dnf.map.dual ∧
      h.IsIso :=
  existsUnique_iso_of_isTop A.dual.isTop_nf (isTop_dual_dnf A)

/-- **`NF(A)†` is a degeneracy normal form of `A†`.** -/
theorem isTopD_dual_nf (A : LSTower B n C) :
    IsTop (⟨A.nf.tgt.dual, A.nf.map.dualDeg⟩ : DOut A.dual) :=
  (isTopD_iff_isDNormal_tgt _).2
    ((isNormal_iff_isDNormal_dual _).1 (isNormal_tgt_of_isTop A.isTop_nf))

/-- **`DNF(A†) ≅ NF(A)†`**, by a unique isomorphism under `A†`. -/
theorem dnf_dual_iso_nf (A : LSTower B n C) :
    ∃! h : Degeneracy A.dual.dnf.tgt A.nf.tgt.dual, A.dual.dnf.map.comp h = A.nf.map.dualDeg ∧
      h.IsIso :=
  existsUnique_isoD_of_isTopD A.dual.isTopD_dnf (isTopD_dual_nf A)

/-- For the counterexample `rsrConst` (no coarsening `NF(T†) → NF(T)†`,
`not_nf_dual_rsrConst`), the corrected comparison `NF(T†) → DNF(T)†` exists. -/
theorem nonempty_coarsening_nf_dual_dnf_rsrConst :
    Nonempty (Coarsening rsrConst.dual.nf.tgt rsrConst.dnf.tgt.dual) := by
  obtain ⟨h, -⟩ := nf_dual_iso_dnf rsrConst
  exact ⟨h⟩

end LSTower

end FCT.Truss
