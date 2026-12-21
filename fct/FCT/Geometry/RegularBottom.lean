module

public import FCT.Geometry.CMD

/-!
# Regular bottom levels below a top cell (towards Wei Prop 3.33)

In a local brace the apex is the top cell.  If its projection to a level is regular, that level
carries no information: every fibre is a single regular point.  This is the combinatorial core
of the splitting of a normalised local brace with transversal signature `(1^k, 0^(n−k))` into a
`k`-fold shift of a reduced brace (Wei `ReducedLocalBrace`, `Shift.labelled`, statements only).

* `Bundle.eq_of_le_of_le_of_dim_eq_one`: two elements of one fibre below a regular element are
  equal, and `Bundle.dim_eq_one_of_le`: they are regular.
* `Bundle.subsingleton_fibre_of_isTop`: below a regular top cell all fibres are single points, and
  then `Bundle.projOrderIso` identifies the total poset with the base.
* `STower.proj_cons`, `STower.dimSig_cons`: the bottom level is the first entry of the signature.
* **`STower.subsingleton_bottom_of_isTop`**: if a tower has a top cell `t` whose signature starts
  with a regular entry, every fibre of its bottom bundle is a single regular point.
* `LSTower.subsingleton_bottom_nf`: so if the transverse signature of `x` starts with a regular
  entry, the bottom bundle of the normal form of its local brace has single-point fibres (the
  apex is the top cell, `isTop_map_apex`).
-/

@[expose] public section

namespace FCT.Truss

universe u u₁ v₁

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- Everything below a regular element is regular. -/
lemma dim_eq_one_of_le {a t : E} (h : a ≤ t) (ht : p.dim t = 1) : p.dim a = 1 := by
  have := (p.arrow (p.proj.monotone h)).dim_le
    (a := (⟨a, rfl⟩ : {e : E // p.proj e = p.proj a}))
    (b := (⟨t, rfl⟩ : {e : E // p.proj e = p.proj t})) h
  have ht' : (p.fibre (p.proj t)).dim ⟨t, rfl⟩ = 1 := ht
  rw [ht'] at this
  exact le_antisymm (Fin.le_last _) this

/-- Two elements of one fibre below a regular element are equal. -/
lemma eq_of_le_of_le_of_dim_eq_one {a a' t : E} (hp : p.proj a = p.proj a') (h : a ≤ t)
    (h' : a' ≤ t) (ht : p.dim t = 1) : a = a' := by
  have hx : p.proj a ≤ p.proj t := p.proj.monotone h
  have := (p.arrow hx).reg_unique (⟨a, rfl⟩ : {e : E // p.proj e = p.proj a}) ⟨a', hp.symm⟩
    (⟨t, rfl⟩ : {e : E // p.proj e = p.proj t}) (p.dim_eq_one_of_le h ht)
    ((p.dim_val (x := p.proj a) ⟨a', hp.symm⟩).symm.trans (p.dim_eq_one_of_le h' ht)) h h' ht
  exact congrArg Subtype.val this

/-- **Below a regular top cell every fibre is a single regular point.** -/
theorem subsingleton_fibre_of_isTop {t : E} (htop : IsTop t) (ht : p.dim t = 1) (x : B) :
    Subsingleton {e : E // p.proj e = x} :=
  ⟨fun a b => Subtype.ext (p.eq_of_le_of_le_of_dim_eq_one (a.2.trans b.2.symm) (htop a.1)
    (htop b.1) ht)⟩

/-- A bundle with single-point fibres reflects the order: its projection is an order
isomorphism. -/
noncomputable def projOrderIso (h : ∀ x, Subsingleton {e : E // p.proj e = x}) : E ≃o B :=
  have hinj : Function.Injective p.proj := fun a b hab =>
    congrArg Subtype.val ((h _).elim (⟨a, hab⟩ : {e : E // p.proj e = p.proj b}) ⟨b, rfl⟩)
  have hsurj : Function.Surjective p.proj := fun x => by
    obtain ⟨⟨e, he⟩⟩ := (p.fibre x).nonempty
    exact ⟨e, he⟩
  { toEquiv := Equiv.ofBijective p.proj ⟨hinj, hsurj⟩
    map_rel_iff' := fun {a b} => by
      show p.proj a ≤ p.proj b ↔ a ≤ b
      refine ⟨fun hab => ?_, fun hab => p.proj.monotone hab⟩
      obtain ⟨c, hc⟩ := (p.arrow hab).exists_rel_left (⟨b, rfl⟩ : {e : E // p.proj e = p.proj b})
      have : c = ⟨a, rfl⟩ := (h _).elim _ _
      rw [this] at hc
      exact hc }

@[simp] lemma projOrderIso_apply (h : ∀ x, Subsingleton {e : E // p.proj e = x}) (a : E) :
    p.projOrderIso h a = p.proj a := rfl

end Bundle

namespace STower

variable {B : PartOrd.{u}}

@[simp] lemma proj_cons {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F) : (cons p T).proj = p.proj.comp T.proj := by
  induction T with
  | base => rfl
  | snoc T q ih => change (cons p T).proj.comp q.proj = _; rw [ih]; rfl

/-- **The bottom level is the first entry of the signature.** -/
lemma dimSig_cons {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F) (x : F) :
    (cons p T).dimSig x = Fin.cons (α := fun _ => Fin 2) (p.dim (T.proj x)) (T.dimSig x) := by
  induction T with
  | base =>
    funext i
    rcases i with ⟨_ | k, hk⟩
    · rfl
    · omega
  | snoc T q ih =>
    change Fin.snoc (α := fun _ => Fin 2) ((cons p T).dimSig (q.proj x)) (q.dim x) = _
    rw [ih, dimSig_snoc, proj_snoc]
    exact (Fin.cons_snoc_eq_snoc_cons (β := Fin 2) _ _ _).symm

/-- Projections of a top cell are top cells. -/
lemma isTop_proj {E : PartOrd.{u}} {n : ℕ} {F : PartOrd.{u}} (T : STower E n F) {t : F}
    (ht : IsTop t) : IsTop (T.proj t) := fun e => by
  obtain ⟨y, rfl⟩ := T.proj_surjective e
  exact T.proj.monotone (ht y)

/-- **Below a top cell with regular bottom entry, the bottom bundle has single-point fibres.** -/
theorem subsingleton_bottom_of_isTop {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) {t : F}
    (ht : IsTop t) (h0 : T.dimSig t 0 = 1) (x : B) :
    Subsingleton {e : T.uncons.1 // T.uncons.2.1.proj e = x} := by
  rw [← cons_uncons T, dimSig_cons] at h0
  exact T.uncons.2.1.subsingleton_fibre_of_isTop (isTop_proj _ ht) h0 x

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [CategoryTheory.Category.{v₁} C]

/-- The apex of a local brace is its top cell, and coarsenings keep top cells. -/
lemma isTop_map_apex (A : LSTower B n C) (x : A.top) {b : B} (hb : A.tower.proj x = b)
    (R : Out (A.localBraceOver x b hb)) : IsTop (R.map.toFun (A.apex x)) := fun e => by
  obtain ⟨a, rfl⟩ := R.map.surjective e
  exact R.map.toFun.monotone a.2

/-- **If the first transverse entry of `x` is regular, the normal form of its local brace has a
bottom bundle with single-point fibres.** -/
theorem subsingleton_bottom_nf (A : LSTower B (n + 1) C) (x : A.top) (h0 : A.tdimSig x 0 = 1)
    (y : Set.Iic (A.tower.proj x)) :
    Subsingleton {e : (A.localBraceOver x _ rfl).nf.tgt.tower.uncons.1 //
      (A.localBraceOver x _ rfl).nf.tgt.tower.uncons.2.1.proj e = y} :=
  STower.subsingleton_bottom_of_isTop _ (A.isTop_map_apex x rfl _) h0 y

end LSTower

end FCT.Truss
