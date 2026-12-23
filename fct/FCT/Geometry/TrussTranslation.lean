module

public import FCT.Geometry.CellTower
public import FCT.Geometry.Blocks
public import FCT.Geometry.IntervalCompletion

/-!
# The truss translation of a framed regular cell

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §3.2.  Truss translation
(Constr 3.30) turns the tower of projected cells (DD Term 3.21) of a combinatorially flat framed regular cell (the tower
of `FrCellComplex.IsCellTower`, DD Lemma 3.23) into a closed truss: each step `p : C.X → B.X`
becomes a 1-truss bundle whose fibre over `z` is `p⁻¹ z` with the face order, framed by the fibre
heights, an element being regular when it has a face in its own fibre.

* `FrCellComplex.FibReg`: regular elements of a fibre.
* **`FrCellComplex.injOn_or_spacer`**: every closed cell `Ici c` is a section cell (`p` is
  injective on it) or a spacer cell (the fibre of `c` has elements one step below and above), by
  DD Prop 3.12 for the restricted step.
* `FrCellComplex.fibreStr`: the closed 1-truss on a fibre (`fibreStr_isClosed`).
* **`FrCellComplex.cellBundle`**: a step of framed regular cells whose restrictions to closed
  cells are linear steps is a 1-truss bundle: the arrow fibres are bordisms.
* `FCT.Truss.Bundle.comapIso`: reindex a bundle along an order isomorphism of the base.
* **`FrCellComplex.exists_isBlock`** (Constr 3.30 on framed regular cells): every combinatorially flat
  framed regular cell with bottom is, up to order isomorphism, the total poset of a truss block
  over a point.
-/

@[expose] public section

noncomputable section

namespace FCT.Truss.Bundle

universe u v w

variable {B : Type w} [PartialOrder B] {B' : Type v} [PartialOrder B'] {E : Type u}
  [PartialOrder E]

/-- The fibre of the reindexed bundle over `x'` is the fibre of `q` over `e x'`. -/
def comapFibreIso (q : Bundle B E) (e : B' ≃o B) (x' : B') :
    {u : E // e.symm (q.proj u) = x'} ≃o {u : E // q.proj u = e x'} where
  toFun u := ⟨u.1, by have := congrArg e u.2; rwa [e.apply_symm_apply] at this⟩
  invFun u := ⟨u.1, by rw [u.2, e.symm_apply_apply]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

/-- **Reindex a bundle** along an order isomorphism of the base. -/
def comapIso (q : Bundle B E) (e : B' ≃o B) : Bundle B' E where
  proj := ⟨fun u => e.symm (q.proj u), fun _ _ h => e.symm.monotone (q.proj.monotone h)⟩
  fibre x' := (q.fibre (e x')).ofOrderIso (comapFibreIso q e x')
  arrow _ _ h :=
    ((q.arrow (e.monotone h)).comap (comapFibreIso q e _) (comapFibreIso q e _)).congr
      fun _ _ => Iff.rfl

lemma comapIso_fibre_isClosed (q : Bundle B E) (e : B' ≃o B) (x' : B') :
    ((q.comapIso e).fibre x').IsClosed ↔ (q.fibre (e x')).IsClosed :=
  OneTrussStr.isClosed_ofOrderIso _

end FCT.Truss.Bundle

namespace FCT.Geometry

universe u

open Set FCT.Truss

namespace FrCellComplex

variable {n : ℕ} {C : FrCellComplex.{u} (n + 1)} {B : FrCellComplex.{u} n} {p : C.X → B.X}
  {h : C.X → ℕ}

/-- An element is **regular in its fibre** if it has a face in its own fibre. -/
def FibReg (p : C.X → B.X) (c : C.X) : Prop := ∃ y, p y = p c ∧ c < y

section Step

variable (hL : IsLinearStep C.K B.K p h)
include hL

lemma pair_of_lt {a b : C.X} (hab : a < b) (e : p a = p b) : h b = h a + 1 ∨ h a = h b + 1 :=
  hL.pair ((C.isFace_iff _).2 ⟨insert_nonempty _ _, IsChain.pair hab.le⟩) (mem_insert _ _)
    (mem_insert_of_mem _ rfl) hab.ne e

/-- Fibres have no chains of length three: a face of an element in its fibre is not regular. -/
lemma not_fibReg_of_lt {a b : C.X} (hab : a < b) (e : p a = p b) : ¬ FibReg p b := by
  rintro ⟨y, hy, hby⟩
  have h₁ := pair_of_lt hL hab e
  have h₂ := pair_of_lt hL hby hy.symm
  have h₃ := pair_of_lt hL (hab.trans hby) (e.trans hy.symm)
  omega

/-- Two elements of a fibre are comparable exactly when their heights are one apart. -/
lemma lt_or_gt_iff_of_fibre {a b : C.X} (e : p a = p b) :
    (a < b ∨ b < a) ↔ (h b = h a + 1 ∨ h a = h b + 1) := by
  constructor
  · rintro (hab | hba)
    · exact pair_of_lt hL hab e
    · exact (pair_of_lt hL hba e.symm).symm
  · intro hh
    have hne : a ≠ b := fun hab => by subst hab; omega
    have hf : C.K.IsFace {a, b} := by
      rcases hh with hh | hh
      · exact C.K.isFace_pair ((hL.edge e).2 hh)
      · rw [pair_comm]; exact C.K.isFace_pair ((hL.edge e.symm).2 hh)
    rcases ((C.isFace_iff _).1 hf).2.total (mem_insert _ _) (mem_insert_of_mem _ rfl) with h' | h'
    · exact Or.inl (lt_of_le_of_ne h' hne)
    · exact Or.inr (lt_of_le_of_ne h' (Ne.symm hne))

lemma fibre_nonempty (z : B.X) : ∃ x, p x = z := by
  obtain ⟨x, -, hx⟩ := hL.lift (B.K.vertex z)
  exact ⟨x 0, congrFun hx 0⟩

variable (hmono : Monotone p)
include hmono

/-- Every element of a fibre over `y ≥ x` lies above an element of the fibre over `x`. -/
lemma exists_below {x y : B.X} (hxy : x ≤ y) {b : C.X} (hb : p b = y) : ∃ a, p a = x ∧ a ≤ b := by
  have hτ : B.K.IsFace {x, y} := (B.isFace_iff _).2 ⟨insert_nonempty _ _, IsChain.pair hxy⟩
  obtain ⟨σ, hbσ, hσ, hστ⟩ := hL.ext (σ := {b}) ⟨C.K.isFace_singleton b, injOn_singleton _ _⟩ hτ
    (by rw [image_singleton, singleton_subset_iff, hb]; exact mem_insert_of_mem _ rfl)
  obtain ⟨a, ha, hax⟩ : x ∈ p '' σ := hστ ▸ mem_insert _ _
  refine ⟨a, hax, ?_⟩
  have hb' : b ∈ σ := hbσ rfl
  rcases eq_or_ne a b with rfl | hne
  · exact le_rfl
  rcases ((C.isFace_iff σ).1 hσ.1).2.total ha hb' with h' | h'
  · exact h'
  · have h₁ : p b ≤ p a := hmono h'
    rw [hb, hax] at h₁
    exact absurd (hσ.2 ha hb' (hax.trans ((le_antisymm hxy h₁).trans hb.symm))) hne

variable (hres : ∀ c : C.X, IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
  ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
  (h ∘ Subtype.val))
include hres

omit hL in
/-- **Closed cells are section or spacer cells** (DD Prop 3.12 for the restricted step):
either `p` is injective on `Ici c`, or the fibre of `c` has elements one step below and one step
above `c`, both faces of `c`. -/
theorem injOn_or_spacer (c : C.X) :
    InjOn p (Ici c) ∨ ∃ a b, p a = p c ∧ p b = p c ∧ h c = h a + 1 ∧ h b = h c + 1 ∧
      c < a ∧ c < b := by
  obtain ⟨r, hr⟩ := (C.plCellular.Ici c).chainPseudomanifold (⟨c, le_rfl⟩ : Ici c)
  rcases (hres c).injective_or_spacer (isFace_induce_iff (fun σ => C.isFace_iff σ) _)
    (fun y : Ici c => y.2) hr with hi | ⟨a, b, ha, hb, hah, hbh⟩
  · left
    intro x hx y hy e
    exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext e))
  · right
    have hah' : h c = h a.1 + 1 := hah
    have hbh' : h b.1 = h c + 1 := hbh
    refine ⟨a.1, b.1, congrArg Subtype.val ha, congrArg Subtype.val hb, hah', hbh',
      lt_of_le_of_ne a.2 fun e => ?_, lt_of_le_of_ne b.2 fun e => ?_⟩
    · have := congrArg h e; omega
    · have := congrArg h e; omega

omit hL in
lemma injOn_of_not_fibReg {c : C.X} (hc : ¬ FibReg p c) : InjOn p (Ici c) :=
  (injOn_or_spacer hmono hres c).resolve_right fun ⟨_, b, _, hb, _, _, _, hcb⟩ =>
    hc ⟨b, hb, hcb⟩

omit hL in
lemma spacer_of_fibReg {c : C.X} (hc : FibReg p c) :
    ∃ a b, p a = p c ∧ p b = p c ∧ h c = h a + 1 ∧ h b = h c + 1 :=
  ((injOn_or_spacer hmono hres c).resolve_left fun hi => by
    obtain ⟨y, hy, hcy⟩ := hc
    exact hcy.ne (hi le_rfl hcy.le hy.symm)).imp fun _ ⟨b, h₁, h₂, h₃, h₄, _⟩ => ⟨b, h₁, h₂, h₃, h₄⟩

omit hL in
/-- Above a singular element of a fibre, every element is singular in its fibre. -/
lemma not_fibReg_of_le {a b : C.X} (ha : ¬ FibReg p a) (hab : a ≤ b) : ¬ FibReg p b := by
  rintro ⟨y, hy, hby⟩
  exact hby.ne (injOn_of_not_fibReg hmono hres ha hab (hab.trans hby.le) hy.symm)

end Step

/-! ### The fibre 1-trusses -/

section Fibre

variable (hL : IsLinearStep C.K B.K p h)

/-- The frame order of a fibre: by height. -/
@[instance_reducible]
def fibreFrame (z : B.X) : LinearOrder {x : C.X // p x = z} :=
  LinearOrder.lift' (fun x => h x.1) fun a b e => Subtype.ext (hL.inj (a.2.trans b.2.symm) e)

lemma covBy_fibreFrame_iff {z : B.X} (a b : {x : C.X // p x = z}) :
    @CovBy _ (fibreFrame hL z).toLT a b ↔ h b.1 = h a.1 + 1 := by
  constructor
  · rintro ⟨hab, hno⟩
    have hab' : h a.1 < h b.1 := hab
    obtain ⟨y, hy, hyh, -⟩ := hL.exists_succ (a.2.trans b.2.symm) hab'
    by_contra hne
    exact hno (c := ⟨y, hy.trans a.2⟩) (show h a.1 < h y by omega)
      (show h y < h b.1 by omega)
  · intro hh
    exact ⟨show h a.1 < h b.1 by omega, fun c (h₁ : h a.1 < h c.1) (h₂ : h c.1 < h b.1) => by
      omega⟩

open Classical in
/-- **The 1-truss on a fibre** of a linear step: the face order restricted to `p⁻¹ z`, framed by
height, an element being regular when it has a face in the fibre. -/
def fibreStr (z : B.X) : OneTrussStr {x : C.X // p x = z} where
  frame := fibreFrame hL z
  dim x := if FibReg p x.1 then 1 else 0
  finite := inferInstance
  nonempty := let ⟨x, hx⟩ := fibre_nonempty hL z; ⟨⟨x, hx⟩⟩
  dim_of_lt a b hab := by
    have e : p a.1 = p b.1 := a.2.trans b.2.symm
    have h₁ : FibReg p a.1 := ⟨b.1, e.symm, hab⟩
    have h₂ := not_fibReg_of_lt hL hab e
    constructor <;> split_ifs <;> trivial
  lt_or_gt_iff a b := by
    rw [covBy_fibreFrame_iff, covBy_fibreFrame_iff]
    exact lt_or_gt_iff_of_fibre hL (a.2.trans b.2.symm)

lemma fibreStr_dim_eq_one {z : B.X} {a : {x : C.X // p x = z}} :
    (fibreStr hL z).dim a = 1 ↔ FibReg p a.1 := by
  classical
  show (if FibReg p a.1 then 1 else 0) = 1 ↔ _
  split_ifs with ha
  · exact iff_of_true rfl ha
  · exact iff_of_false (by decide) ha

lemma fibreStr_dim_eq_zero {z : B.X} {a : {x : C.X // p x = z}} :
    (fibreStr hL z).dim a = 0 ↔ ¬ FibReg p a.1 := by
  classical
  show (if FibReg p a.1 then 1 else 0) = 0 ↔ _
  split_ifs with ha
  · exact iff_of_false (by decide) (not_not.2 ha)
  · exact iff_of_true rfl ha

lemma fibreStr_fLT {z : B.X} {a b : {x : C.X // p x = z}} :
    (fibreStr hL z).FLT a b ↔ h a.1 < h b.1 := Iff.rfl

variable (hmono : Monotone p)
  (hres : ∀ c : C.X, IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
    ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
    (h ∘ Subtype.val))

include hres in
/-- **The fibres are closed 1-trusses**: their regular elements are spacers, with a point on
either side. -/
theorem fibreStr_isClosed (z : B.X) : (fibreStr hL z).IsClosed := by
  intro a ha
  obtain ⟨b, c, hb, hc, hbh, hch⟩ := spacer_of_fibReg hmono hres ((fibreStr_dim_eq_one hL).1 ha)
  exact ⟨⟨⟨b, hb.trans a.2⟩, (fibreStr_fLT hL).2 (show h b < h a.1 by omega)⟩,
    ⟨⟨c, hc.trans a.2⟩, (fibreStr_fLT hL).2 (show h a.1 < h c by omega)⟩⟩

/-- The arrow fibre over an identity is the identity bordism. -/
theorem isBordism_fibreStr_self (z : B.X) :
    IsBordism (fibreStr hL z) (fibreStr hL z) (fun a b => a.1 ≤ b.1) where
  nonempty := let ⟨a⟩ := (fibreStr hL z).nonempty; ⟨a, a, le_rfl⟩
  mono a a' b b' ha hb r := (show a'.1 ≤ a.1 from ha).trans (r.trans hb)
  sing_exists a ha := ⟨a, ha, le_rfl⟩
  sing_unique a b b' _ _ r r' ha := by
    have key : ∀ {b : {x : C.X // p x = z}}, a.1 ≤ b.1 → a = b := fun {b} r => by
      rcases eq_or_lt_of_le r with e | hlt
      · exact Subtype.ext e
      · exact absurd ⟨b.1, b.2.trans a.2.symm, hlt⟩ ((fibreStr_dim_eq_zero hL).1 ha)
    exact (key r).symm.trans (key r')
  reg_exists b hb := ⟨b, hb, le_rfl⟩
  reg_unique a a' b _ _ r r' hb := by
    have key : ∀ {a : {x : C.X // p x = z}}, a.1 ≤ b.1 → a = b := fun {a} r => by
      rcases eq_or_lt_of_le r with e | hlt
      · exact Subtype.ext e
      · exact absurd ((fibreStr_dim_eq_one hL).1 hb)
          (not_fibReg_of_lt hL hlt (a.2.trans b.2.symm))
    exact (key r).trans (key r').symm
  bimono a a' b b' haa hbb r r' := by
    have haa' : h a.1 < h a'.1 := haa
    have hbb' : h b.1 < h b'.1 := hbb
    have e₁ : p a.1 = p b'.1 := a.2.trans b'.2.symm
    have e₂ : p a'.1 = p b.1 := a'.2.trans b.2.symm
    rcases eq_or_lt_of_le r with e | hlt₁ <;> rcases eq_or_lt_of_le r' with e' | hlt₂
    · have := congrArg h e; have := congrArg h e'; omega
    · have := pair_of_lt hL hlt₂ e₂; have := congrArg h e; omega
    · have := pair_of_lt hL hlt₁ e₁; have := congrArg h e'; omega
    · have h₁ := pair_of_lt hL hlt₁ e₁
      have h₂ := pair_of_lt hL hlt₂ e₂
      have hba : b.1 = a.1 := hL.inj (b.2.trans a.2.symm) (by omega)
      exact not_fibReg_of_lt hL (hba ▸ hlt₂) (hba ▸ e₂) ⟨b'.1, e₁.symm, hlt₁⟩

include hL hres in
/-- Regular elements of distinct fibres below a common regular element coincide. -/
lemma reg_unique_aux {x y : B.X} (hxy : x ≤ y) (hne : x ≠ y) {a a' b : C.X} (ha : FibReg p a)
    (hb : FibReg p b) (hpa : p a = x) (hpa' : p a' = x) (hpb : p b = y) (r : a ≤ b) (r' : a' ≤ b)
    (hlt : h a < h a') : False := by
  have hab : p a ≠ p b := hpa ▸ hpb ▸ hne
  have hab' : p a' ≠ p b := hpa' ▸ hpb ▸ hne
  have hsec : ∀ {u v : C.X}, u ≤ v → p u ≠ p v → IsSec C.K p {u, v} := fun {u v} huv hp =>
    ⟨(C.isFace_iff _).2 ⟨insert_nonempty _ _, IsChain.pair huv⟩, by
      intro s hs t ht e
      simp only [mem_insert_iff, mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · rfl
      · exact absurd e hp
      · exact absurd e.symm hp
      · rfl⟩
  have himg : p '' {a, b} = p '' {a', b} := by rw [image_pair, image_pair, hpa, hpa']
  have hle : SecLE p h {a, b} {a', b} := by
    intro s hs t ht e
    simp only [mem_insert_iff, mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact hlt.le
    · exact absurd e hab
    · exact absurd e.symm hab'
    · exact le_rfl
  have hσne : ({a, b} : Set C.X) ≠ {a', b} := by
    intro e
    have : a ∈ ({a', b} : Set C.X) := e ▸ mem_insert _ _
    rcases this with e' | e'
    · rw [e'] at hlt; omega
    · exact hab (congrArg p e')
  obtain ⟨u, hu, v, hpv, hhv, hface, hle'⟩ :=
    hL.step (hsec r hab) (hsec r' hab') himg hle hσne
  rcases hu with rfl | hu
  · have hc := ((C.isFace_iff _).1 hface).2
    have hva : u ≠ v := fun e => by rw [e] at hhv; omega
    have huv : u < v := by
      rcases hc.total (mem_insert_of_mem _ (mem_insert _ _)) (mem_insert _ _) with h' | h'
      · exact lt_of_le_of_ne h' hva
      · exact absurd ha (not_fibReg_of_lt hL (lt_of_le_of_ne h' (Ne.symm hva)) hpv)
    have hv := not_fibReg_of_lt hL huv hpv.symm
    have hvb : v ≤ b := by
      rcases hc.total (mem_insert _ _) (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)) with h' | h'
      · exact h'
      · exact absurd (le_antisymm hxy (hpb ▸ hpa ▸ hpv ▸ hmono h')) hne
    exact not_fibReg_of_le hmono hres hv hvb hb
  · obtain rfl : u = b := hu
    have := hle' v (mem_insert _ _) u (mem_insert_of_mem _ rfl) hpv
    omega

include hres in
/-- **The arrow fibres are bordisms** (DD Constr 3.30 (5)). -/
theorem isBordism_fibreStr (hcell : IsCellularMap p) {x y : B.X} (hxy : x ≤ y) :
    IsBordism (fibreStr hL x) (fibreStr hL y) (fun a b => a.1 ≤ b.1) := by
  rcases eq_or_ne x y with rfl | hne
  · exact isBordism_fibreStr_self hL x
  refine
    { nonempty := ?_
      mono := fun a a' b b' ha hb r => (show a'.1 ≤ a.1 from ha).trans (r.trans hb)
      sing_exists := ?_
      sing_unique := ?_
      reg_exists := ?_
      reg_unique := ?_
      bimono := ?_ }
  · obtain ⟨b⟩ := (fibreStr hL y).nonempty
    obtain ⟨a, ha, hab⟩ := exists_below hL hmono hxy b.2
    exact ⟨⟨a, ha⟩, b, hab⟩
  · intro a ha
    have hy : y ∈ p '' Ici a.1 := by rw [hcell.2, a.2]; exact hxy
    obtain ⟨b, hab, hb⟩ := hy
    exact ⟨⟨b, hb⟩, (fibreStr_dim_eq_zero hL).2
      (not_fibReg_of_le hmono hres ((fibreStr_dim_eq_zero hL).1 ha) hab), hab⟩
  · intro a b b' _ _ r r' ha
    exact Subtype.ext (injOn_of_not_fibReg hmono hres ((fibreStr_dim_eq_zero hL).1 ha) r r'
      (b.2.trans b'.2.symm))
  · intro b hb
    obtain ⟨a, ha, hab⟩ := exists_below hL hmono hxy b.2
    refine ⟨⟨a, ha⟩, (fibreStr_dim_eq_one hL).2 (by_contra fun ha' => ?_), hab⟩
    exact not_fibReg_of_le hmono hres ha' hab ((fibreStr_dim_eq_one hL).1 hb)
  · intro a a' b ha ha' r r' hb
    have ha := (fibreStr_dim_eq_one hL).1 ha
    have ha' := (fibreStr_dim_eq_one hL).1 ha'
    have hb := (fibreStr_dim_eq_one hL).1 hb
    rcases lt_trichotomy (h a.1) (h a'.1) with hlt | heq | hgt
    · exact (reg_unique_aux hL hmono hres hxy hne ha hb a.2 a'.2 b.2 r r' hlt).elim
    · exact Subtype.ext (hL.inj (a.2.trans a'.2.symm) heq)
    · exact (reg_unique_aux hL hmono hres hxy hne ha' hb a'.2 a.2 b.2 r' r hgt).elim
  · intro a a' b b' haa hbb r r'
    have haa' : h a.1 < h a'.1 := haa
    have hbb' : h b.1 < h b'.1 := hbb
    have hsec : ∀ {u v : C.X}, u ≤ v → p u = x → p v = y → IsSec C.K p {u, v} :=
      fun {u v} huv hu hv =>
        ⟨(C.isFace_iff _).2 ⟨insert_nonempty _ _, IsChain.pair huv⟩, by
          intro s hs t ht e
          simp only [mem_insert_iff, mem_singleton_iff] at hs ht
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · rfl
          · exact absurd (hu.symm.trans (e.trans hv)) hne
          · exact absurd (hu.symm.trans (e.symm.trans hv)) hne
          · rfl⟩
    have himg : p '' {a.1, b'.1} = p '' {a'.1, b.1} := by
      rw [image_pair, image_pair, a.2, a'.2, b.2, b'.2]
    rcases hL.total (hsec r a.2 b'.2) (hsec r' a'.2 b.2) himg with hle | hle
    · have := hle b'.1 (mem_insert_of_mem _ rfl) b.1 (mem_insert_of_mem _ rfl) (b'.2.trans b.2.symm)
      omega
    · have := hle a'.1 (mem_insert _ _) a.1 (mem_insert _ _) (a'.2.trans a.2.symm)
      omega

end Fibre

/-! ### The bundle of a step and the truss translation -/

/-- **The 1-truss bundle of a step of framed regular cells** (DD Constr 3.30 (1)–(5)): the
projection `p`, with the fibre 1-trusses `fibreStr`. -/
def cellBundle (hL : IsLinearStep C.K B.K p h) (hcell : IsCellularMap p)
    (hres : ∀ c : C.X, IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
      ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hcell.1 hx).restrict p _ _)
      (h ∘ Subtype.val)) :
    Bundle B.X C.X where
  proj := ⟨p, hcell.1⟩
  fibre := fibreStr hL
  arrow _ _ hxy := isBordism_fibreStr hL hcell.1 hres hcell hxy

lemma cellBundle_fibre_isClosed (hL : IsLinearStep C.K B.K p h) (hcell : IsCellularMap p)
    (hres : ∀ c : C.X, IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
      ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hcell.1 hx).restrict p _ _)
      (h ∘ Subtype.val)) (z : B.X) :
    ((cellBundle hL hcell hres).fibre z).IsClosed :=
  fibreStr_isClosed hL hcell.1 hres z

/-- **The truss translation of a tower of framed regular cells** (DD Constr 3.30): the top of a
tower of framed regular cells is, up to order isomorphism, the total poset of a fibrewise closed
truss over a point, whose bundles are the steps of the tower. -/
theorem IsCellTower.exists_truss : ∀ (n : ℕ) (C : FrCellComplex.{u} n), C.IsCellTower n →
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F), T.IsFibClosed ∧
      Nonempty (F ≃o C.X)
  | 0, C, ⟨hs, ⟨x₀⟩⟩ => ⟨_, .base, trivial, ⟨
      { toFun := fun _ => x₀
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subsingleton.elim _ _
        map_rel_iff' := by
          intro a b
          exact iff_of_true (le_of_eq (Subsingleton.elim _ _)) (le_of_eq (Subsingleton.elim _ _)) }⟩⟩
  | n + 1, C, ⟨B, p, h, hs, ⟨hmono, hres⟩, hB⟩ => by
    obtain ⟨F, T, hT, ⟨e⟩⟩ := exists_truss n B hB
    have hcell : IsCellularMap p := hs.2.2.2
    let q := Bundle.comapIso (cellBundle hs.1 hcell fun c => (hres c).1) e
    refine ⟨PartOrd.of C.X, .snoc T q, ⟨hT, fun x => ?_⟩, ⟨OrderIso.refl _⟩⟩
    exact (Bundle.comapIso_fibre_isClosed _ e x).2 (cellBundle_fibre_isClosed _ _ _ _)

/-- **Truss translation of framed regular cells** (DD Constr 3.30 on framed regular cells):
every combinatorially flat framed regular cell with bottom is, up to order isomorphism, the total poset of
a truss block over a point. -/
theorem exists_isBlock {n : ℕ} (C : FrCellComplex.{u} n) (hC : C.IsCombFlat)
    (hx₀ : ∃ x₀ : C.X, ∀ y, x₀ ≤ y) :
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F), T.IsBlock ∧
      Nonempty (F ≃o C.X) := by
  obtain ⟨F, T, hT, ⟨e⟩⟩ := IsCellTower.exists_truss n C (isCellTower n C hC ⟨hx₀.choose⟩)
  obtain ⟨x₀, hx₀⟩ := hx₀
  exact ⟨F, T, ⟨hT, e.symm x₀, fun y => by
    rw [← e.le_iff_le, e.apply_symm_apply]; exact hx₀ _⟩, ⟨e⟩⟩

end FrCellComplex

end FCT.Geometry
