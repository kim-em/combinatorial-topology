module

public import FCT.ManifoldDiagram.Basic

/-!
# The cone criterion in dimension one

For towers of height one over a point, the cone criterion of `FCT/ManifoldDiagram/Basic.lean`
(MD arXiv:2208.13758, Defn. 2.2.9, read through `LSTower.isCombConicalAt_iff`) is a condition on
labels alone.  The cells strictly below a cell `x` are its regular frame neighbours, and
`LSTower.LinkCrit A x` asks that they either all carry the label of `x` or all differ from it.

* `STower.dimSig_of_lt_one`: in a height-one tower over a subsingleton base, a strict face
  relation goes from a regular cell to a singular one.
* **`LSTower.coneCrit_iff_linkCrit`**: `ConeCrit x ↔ LinkCrit x`.  If the neighbours all differ
  from `x`, then `x` is its own stratum.  If they all agree, the local brace collapses onto its
  base.  If one agrees and one differs, a coarsening that keeps `x` alone in its label would have
  to merge `x` with the agreeing neighbour, which makes the image of `x` regular, and then the
  differing neighbour has to be merged too.
* **`LSTower.Coarsening.forall_linkCrit_iff`**: `LinkCrit` holds everywhere on the source of a
  coarsening iff it holds everywhere on the target.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁

namespace STower

variable {B : PartOrd.{u}}

/-- **In a height-one tower over a subsingleton base, `a < b` forces `a` regular and `b`
singular.** -/
theorem dimSig_of_lt_one [Subsingleton B] {F : PartOrd.{u}} (T : STower B 1 F) {a b : F}
    (h : a < b) : T.dimSig a 0 = 1 ∧ T.dimSig b 0 = 0 := by
  cases T with
  | snoc T p =>
    cases T
    have hab : p.proj a = p.proj b := Subsingleton.elim _ _
    have := (p.fibre (p.proj b)).dim_of_lt (a := ⟨a, hab⟩) (b := ⟨b, rfl⟩) h
    change p.dim a = 1 ∧ p.dim b = 0
    rw [Bundle.dim_val p (⟨a, hab⟩ : {e // p.proj e = p.proj b})]
    exact this

/-- Coarsenings keep regular cells regular, at the top level of a height-one tower. -/
lemma IsCoarsening.dimSig_eq_one {F F' : PartOrd.{u}} {T : STower B 1 F} {T' : STower B 1 F'}
    {f : F →o F'} (hf : T.IsCoarsening T' f) {e : F} (he : T.dimSig e 0 = 1) :
    T'.dimSig (f e) 0 = 1 := by
  have := hf.dimSig_le e 0
  rw [he] at this
  exact le_antisymm (Fin.le_last _) this

end STower

/-- Every signature of length one is transversal. -/
lemma isTransversal_fin_one (s : Fin 1 → Fin 2) : IsTransversal s := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases OneTrussStr.fin2_eq_zero_or_one (s 0) with h | h <;> simp [totalDim, h]

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P]

/-- **The one-dimensional link criterion** at `x`: the cells strictly below `x` either all carry
the label of `x`, or all carry other labels. -/
def LinkCrit (A : LSTower B n P) (x : A.top) : Prop :=
  ∀ y y', y < x → y' < x → (A.label.obj y = A.label.obj x ↔ A.label.obj y' = A.label.obj x)

/-- **The cone criterion in dimension one is the link criterion.** -/
theorem coneCrit_iff_linkCrit [Subsingleton B] (A : LSTower B 1 P) (x : A.top) :
    A.ConeCrit x ↔ A.LinkCrit x := by
  set L := A.localBraceOver x _ rfl
  by_cases hd : ∀ y, y < x → A.label.obj y ≠ A.label.obj x
  · -- every neighbour differs: `x` is its own stratum
    refine iff_of_true ⟨isTransversal_fin_one _, ?_⟩ fun y y' hy hy' =>
      iff_of_false (hd y hy) (hd y' hy')
    have ho : L.IsOwnStratum (A.apex x) := fun y hy => by
      rcases lt_or_eq_of_le y.2 with h | h
      · exact absurd hy (hd _ h)
      · exact Subtype.ext h
    exact ho.map L.nf.map
  by_cases ha : ∀ y, y < x → A.label.obj y = A.label.obj x
  · -- every neighbour agrees: the local brace collapses onto its base
    refine iff_of_true ?_ fun y y' hy hy' => iff_of_true (ha y hy) (ha y' hy')
    let K : PartOrd.of (Set.Iic (A.tower.proj x)) ⥤ P :=
      (OrderHom.const _ (A.label.obj x)).monotone.functor
    have hK : L.tower.proj.monotone.functor ⋙ K = L.label :=
      StratCoarsening.functor_ext fun s => by
        change A.label.obj x = A.label.obj s.1
        rcases lt_or_eq_of_le s.2 with h | h
        · exact (ha _ h).symm
        · rw [h]
    rw [coneCrit_iff_of_isTop A x (isTop_collapse L K hK)]
    exact ⟨isTransversal_fin_one _, fun y _ => Subsingleton.elim (α := Set.Iic _) _ _⟩
  -- one neighbour agrees and one differs
  push Not at hd ha
  obtain ⟨y, hy, hyl⟩ := hd
  obtain ⟨y', hy', hyl'⟩ := ha
  refine iff_of_false ?_ fun h => hyl' ((h y y' hy hy').1 hyl)
  rintro ⟨-, hown⟩
  set R := L.nf
  let ŷ : Set.Iic x := ⟨y, hy.le⟩
  let ŷ' : Set.Iic x := ⟨y', hy'.le⟩
  have e₁ := label_obj_eq R.map ŷ
  have e₂ := label_obj_eq R.map (A.apex x)
  have e₃ := label_obj_eq R.map ŷ'
  have hmerge : R.map.toFun ŷ = R.map.toFun (A.apex x) := hown _ (by
    rw [e₁, e₂]; exact hyl)
  -- the image of the apex is regular
  have hreg : R.tgt.tower.dimSig (R.map.toFun (A.apex x)) 0 = 1 := by
    rw [← hmerge]
    refine R.map.isCoarsening.dimSig_eq_one ?_
    change (A.tower.localBraceOver x _ rfl).dimSig ŷ 0 = 1
    rw [STower.dimSig_localBraceOver]
    exact (A.tower.dimSig_of_lt_one hy).1
  have hle : R.map.toFun ŷ' ≤ R.map.toFun (A.apex x) := R.map.toFun.monotone hy'.le
  rcases lt_or_eq_of_le hle with hlt | heq
  · have := (R.tgt.tower.dimSig_of_lt_one hlt).2
    rw [hreg] at this
    exact absurd this (by decide)
  · apply hyl'
    have := congrArg R.tgt.label.obj heq
    rw [e₃, e₂] at this
    exact this

namespace Coarsening

/-- **The link criterion holds everywhere on the source of a coarsening iff it holds everywhere
on its target** (height one, subsingleton base). -/
theorem forall_linkCrit_iff [Subsingleton B] {A D : LSTower B 1 P} (c : Coarsening A D) :
    (∀ x, A.LinkCrit x) ↔ ∀ y, D.LinkCrit y := by
  have hl := label_obj_eq c
  constructor
  · intro hA y w w' hw hw'
    obtain ⟨b, rfl⟩ := c.surjective y
    obtain ⟨a, hab, rfl⟩ := c.isCoarsening.exists_le_of_le_map hw.le
    obtain ⟨a', hab', rfl⟩ := c.isCoarsening.exists_le_of_le_map hw'.le
    have h₁ : a < b := lt_of_le_of_ne hab fun h => hw.ne (by rw [h])
    have h₂ : a' < b := lt_of_le_of_ne hab' fun h => hw'.ne (by rw [h])
    rw [hl, hl, hl]
    exact hA b a a' h₁ h₂
  · intro hD x a a' ha ha'
    -- if one neighbour is merged with `x`, the image of `x` is regular and absorbs the other
    have key : ∀ {u v : A.top}, u < x → v < x → c.toFun u = c.toFun x → c.toFun v = c.toFun x := by
      intro u v hu hv he
      have hreg : D.tower.dimSig (c.toFun x) 0 = 1 := by
        rw [← he]; exact c.isCoarsening.dimSig_eq_one (A.tower.dimSig_of_lt_one hu).1
      rcases lt_or_eq_of_le (c.toFun.monotone hv.le) with hlt | heq
      · have := (D.tower.dimSig_of_lt_one hlt).2
        rw [hreg] at this
        exact absurd this (by decide)
      · exact heq
    have hlab : ∀ {u : A.top}, c.toFun u = c.toFun x → A.label.obj u = A.label.obj x := by
      intro u h
      rw [← hl u, ← hl x, h]
    by_cases h₁ : c.toFun a = c.toFun x
    · exact iff_of_true (hlab h₁) (hlab (key ha ha' h₁))
    by_cases h₂ : c.toFun a' = c.toFun x
    · exact iff_of_true (hlab (key ha' ha h₂)) (hlab h₂)
    have := hD (c.toFun x) (c.toFun a) (c.toFun a')
      (lt_of_le_of_ne (c.toFun.monotone ha.le) h₁) (lt_of_le_of_ne (c.toFun.monotone ha'.le) h₂)
    rwa [hl, hl, hl] at this

end Coarsening

end LSTower

end FCT.Truss
