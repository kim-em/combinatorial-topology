module

public import FCT.Truss.StratifiedNormalForm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Finite.Sigma

/-!
# Termination of coarsening chains: DD Prop. 5.3.60, the termination clause

`docs/ReferenceResults.md` row CN8, PLAN §5.3 B5.  Dorn–Douglas (*Framed combinatorial topology*,
Prop. 5.3.60) state that every maximal chain of non-identity truss coarsenings of `T` ends in the
same normal form, which presupposes that such chains terminate (the text before the proposition says
so).  Natively, "non-identity" is "not an isomorphism" (normalization is up to isomorphism,
`LSTower.isNormal_iff_forall_isIso`).

Total cardinality is not a termination measure: the closed point `s` coarsens bijectively, and not
invertibly, to the open point `r` (`Tests.point_not_isNormal`).  The measure used here counts, at
every level, the elements *and* the singular elements:
`size (T, p) = size T + #F + #{e ∈ F | e singular}`.  A coarsening is surjective and regular, so it
does not increase either count at any level.  The key lemma is the converse.

## Main declarations

* `STower.size`, `STower.IsCoarsening.size_le`: the measure does not increase along coarsenings
  (over a finite base).
* **`STower.IsCoarsening.exists_inv_of_size_eq`**: a coarsening that does not decrease the measure
  has an inverse coarsening.  Equality of the measure makes every level bijective and
  dimension-preserving, and the inverse is monotone because total maps of coarsenings are open
  (`STower.IsCoarsening.exists_le_of_le_map`): no bordism argument is needed.
* `LSTower.Coarsening.isIso_iff_size_eq`, `LSTower.Coarsening.size_lt`: a labelled coarsening is
  an isomorphism iff it preserves the measure; otherwise the measure drops.
* **`LSTower.wellFounded_properCoarsening`**: chains of proper (non-invertible) coarsenings
  terminate; `LSTower.chain_length_le` bounds their length by the measure of the source.
* **`LSTower.exists_normal_of_finite`**: for any class of coarsenings containing identities and
  closed under composition, every tower over a finite base has a coarsening in the class whose
  target is normalized for the class.  For all coarsenings this is
  `LSTower.exists_isNormal_of_finite`, proved without CN6 (`LSTower.exists_isTop'`).
* **`LSTower.strat_confluence_fin`**: DD Prop. 5.3.60 for stratified towers over a finite base, with
  termination.  On fibrewise-open towers these are DD's coarsenings
  (`STower.IsCoarsening.isFibOpen`); for mixed and closed towers DD's coarsenings preserve
  endpoint types, which is `FCT.Truss.StratifiedEndPres`.

The finiteness of the base is necessary: over the discrete poset `ℕ`, the tower with fibre
`𝕋(3, 1)` everywhere has an infinite chain of proper coarsenings, deleting one singular element
at a time.  DD's trusses live over the point.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace OneTrussStr

variable {T : Type u} [PartialOrder T]

lemma fLT_of_not_fLE (X : OneTrussStr T) {a b : T} (h : ¬ X.FLE a b) : X.FLT b a :=
  (@not_le _ X.frame a b).1 h

end OneTrussStr

/-! ### Transport inside the fibres of a bundle -/

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F]

lemma dim_congr (p : Bundle E F) {x y : E} (h : x = y) {e : F} (hx : p.proj e = x) (hy : p.proj e = y) :
    (p.fibre x).dim ⟨e, hx⟩ = (p.fibre y).dim ⟨e, hy⟩ := by
  subst h; rfl

lemma dim_eq_fibre (p : Bundle E F) {x : E} (s : {e : F // p.proj e = x}) : (p.fibre x).dim s = p.dim s.1 :=
  p.dim_congr s.2.symm s.2 rfl

lemma fLE_congr (p : Bundle E F) {x y : E} (h : x = y) {e e' f f' : F} (he : e = f)
    (he' : e' = f') (hx : p.proj e = x) (hx' : p.proj e' = x) (hy : p.proj f = y)
    (hy' : p.proj f' = y) :
    (p.fibre x).FLE ⟨e, hx⟩ ⟨e', hx'⟩ ↔ (p.fibre y).FLE ⟨f, hy⟩ ⟨f', hy'⟩ := by
  subst h he he'; rfl

/-- A bundle over a finite poset has a finite total poset. -/
lemma finite_total (p : Bundle E F) [Finite E] : Finite F := by
  have : ∀ x, Finite {e : F // p.proj e = x} := fun x => (p.fibre x).finite
  exact Finite.of_surjective (fun s : Σ x : E, {e : F // p.proj e = x} => s.2.1)
    fun e => ⟨⟨p.proj e, e, rfl⟩, rfl⟩

namespace HomOver

variable {E' F' : Type u} [PartialOrder E'] [PartialOrder F'] {p} {p' : Bundle E' F'}
  {a : E →o E'}

/-- Coarsenings send regular elements to regular elements, read in the total posets. -/
lemma dim_map_eq_one {c : HomOver p p' a} (hc : c.IsCoarsening) {e : F} (he : p.dim e = 1) :
    p'.dim (c.toFun e) = 1 :=
  (p'.dim_congr (c.proj_toFun e) rfl _).trans ((hc (p.proj e)).1 ⟨e, rfl⟩ he)

lemma dim_eq_zero_of_map {c : HomOver p p' a} (hc : c.IsCoarsening) {e : F}
    (he : p'.dim (c.toFun e) = 0) : p.dim e = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim e) with h | h
  · exact h
  · rw [dim_map_eq_one hc h] at he; exact absurd he (by decide)

end HomOver

end Bundle

/-! ### The measure -/

namespace STower

variable {B : PartOrd.{u}}

/-- The **size** of a tower: the sum over its levels of the number of elements plus the number of
singular elements. -/
noncomputable def size : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → ℕ
  | _, _, base => 0
  | _, F, snoc T p => T.size + Nat.card F + Nat.card {e : F // p.dim e = 0}

@[simp] lemma size_base : (base : STower B 0 B).size = 0 := rfl

@[simp] lemma size_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) :
    (snoc T p).size = T.size + Nat.card F + Nat.card {e : F // p.dim e = 0} := rfl

/-- Towers over a finite base have finite total posets. -/
lemma finite_top [Finite B] {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) : Finite F := by
  induction T with
  | base => infer_instance
  | snoc T p ih => exact p.finite_total

variable [Finite B]

/-- A coarsening of bundles over a coarsening of finite towers does not increase the number of
singular elements. -/
lemma card_sing_le {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E} (p : Bundle E F)
    {p' : Bundle E' F'} {a : E →o E'} (c : Bundle.HomOver p p' a) (hc : c.IsCoarsening)
    (hs : Function.Surjective c.toFun) :
    Nat.card {e : F' // p'.dim e = 0} ≤ Nat.card {e : F // p.dim e = 0} := by
  have := (snoc T p).finite_top
  refine Nat.card_le_card_of_injective
    (fun y => ⟨Function.surjInv hs y.1, Bundle.HomOver.dim_eq_zero_of_map hc ?_⟩) ?_
  · rw [Function.surjInv_eq hs]; exact y.2
  · intro y y' h
    exact Subtype.ext (Function.injective_surjInv hs (congrArg Subtype.val h))

/-- **The size does not increase along coarsenings.** -/
theorem IsCoarsening.size_le {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsCoarsening T' f) : T'.size ≤ T.size := by
  induction T generalizing F' with
  | base => cases T'; exact le_rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    have hs := hc.surjective ha.surjective
    have := (snoc T p).finite_top
    have h1 := ih ha
    have h2 := Nat.card_le_card_of_surjective c.toFun hs
    have h3 := card_sing_le (T := T) p c hc hs
    simp only [size_snoc]
    omega

/-- **A coarsening that preserves the size is invertible**: it has an inverse coarsening.  Equal
size forces every level to be bijective and dimension-preserving; the inverse of the total map is
monotone because total maps of coarsenings are open. -/
theorem IsCoarsening.exists_inv_of_size_eq {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsCoarsening T' f) (he : T'.size = T.size) :
    ∃ g : F' →o F, T'.IsCoarsening T g ∧ (∀ e, g (f e) = e) ∧ ∀ e, f (g e) = e := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := h
    exact ⟨OrderHom.id, rfl, fun _ => rfl, fun _ => rfl⟩
  | @snoc n E F T p ih =>
    cases T' with | @snoc _ E' F' T' p' =>
    have hf := h
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    have hs := hc.surjective ha.surjective
    have := (snoc T p).finite_top
    have h1 := ha.size_le
    have h2 := Nat.card_le_card_of_surjective c.toFun hs
    have h3 := card_sing_le (T := T) p c hc hs
    simp only [size_snoc] at he
    obtain ⟨b, hb, hba, hab⟩ := ih ha (by omega)
    have hbij : Function.Bijective c.toFun := hs.bijective_of_nat_card_le (by omega)
    let eqv := Equiv.ofBijective _ hbij
    have hce : ∀ y, c.toFun (eqv.symm y) = y := eqv.apply_symm_apply
    have hec : ∀ e, eqv.symm (c.toFun e) = e := eqv.symm_apply_apply
    -- dimensions are preserved
    have hdim : ∀ e, p.dim e = 0 → p'.dim (c.toFun e) = 0 := by
      let φ : {y : F' // p'.dim y = 0} → {e : F // p.dim e = 0} := fun y =>
        ⟨eqv.symm y.1, Bundle.HomOver.dim_eq_zero_of_map hc (by rw [hce]; exact y.2)⟩
      have hφ : Function.Injective φ := fun y y' hy =>
        Subtype.ext (eqv.symm.injective (congrArg Subtype.val hy))
      have hφs := (hφ.bijective_of_nat_card_le (by omega)).2
      intro e he0
      obtain ⟨y, hy⟩ := hφs ⟨e, he0⟩
      have : eqv.symm y.1 = e := congrArg Subtype.val hy
      rw [← this, hce]; exact y.2
    -- the inverse total map is monotone
    let g : F' →o F := ⟨eqv.symm, fun y y' hyy => by
      obtain ⟨a₀, ha₀, hfa⟩ := hf.exists_le_of_le_map (b := eqv.symm y')
        (show y ≤ c.toFun (eqv.symm y') by rw [hce]; exact hyy)
      rw [← hfa, hec]; exact ha₀⟩
    have hcg : ∀ y, c.toFun (g y) = y := hce
    have hproj : ∀ y, p.proj (g y) = b (p'.proj y) := fun y => by
      conv_rhs => rw [← hce y]
      rw [c.proj_toFun, hba]
      rfl
    let d : Bundle.HomOver p' p b :=
      { toFun := g
        proj_toFun := hproj
        frame_mono := fun x s t hst => by
          by_contra hn
          have hlt := (p.fibre (b x)).fLT_of_not_fLE hn
          have h' := c.frame_mono (b x) ((p.fibre (b x)).fLE_of_fLT hlt)
          have hts : (p'.fibre x).FLE t s :=
            (p'.fLE_congr (hab x) (hcg t.1) (hcg s.1) _ _ t.2 s.2).1 h'
          obtain rfl := (p'.fibre x).fLE_antisymm hst hts
          exact (p.fibre (b x)).not_fLE_of_fLT hlt ((p.fibre (b x)).fLE_refl _) }
    have hd : d.IsCoarsening := fun x => by
      refine ⟨fun t ht => ?_, fun s => ?_⟩
      · change (p.fibre (b x)).dim ⟨g t.1, _⟩ = 1
        rw [Bundle.dim_eq_fibre]
        rw [Bundle.dim_eq_fibre] at ht
        rcases OneTrussStr.fin2_eq_zero_or_one (p.dim (g t.1)) with h0 | h0
        · have := hdim _ h0
          rw [hcg] at this
          rw [this] at ht; exact absurd ht (by decide)
        · exact h0
      · refine ⟨⟨c.toFun s.1, (c.proj_toFun s.1).trans ((congrArg a s.2).trans (hab x))⟩, ?_⟩
        exact Subtype.ext (hec s.1)
    exact ⟨g, ⟨b, hb, d, rfl, hd⟩, hec, hce⟩

end STower

/-! ### Labelled towers -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- The size of the underlying tower. -/
noncomputable abbrev size (A : LSTower B n C) : ℕ := A.tower.size

variable [Finite B] {A D : LSTower B n C}

theorem Coarsening.size_le (c : Coarsening A D) : D.size ≤ A.size := c.isCoarsening.size_le

/-- **A labelled coarsening preserving the size is an isomorphism.** -/
theorem Coarsening.isIso_of_size_eq (c : Coarsening A D) (h : D.size = A.size) : c.IsIso := by
  obtain ⟨g, hg, hgf, hfg⟩ := c.isCoarsening.exists_inv_of_size_eq h
  have hcg : c.toFun.comp g = OrderHom.id := OrderHom.ext _ _ (funext hfg)
  let d : Coarsening D A :=
    { toFun := g
      isCoarsening := hg
      label := by
        rw [← c.label, ← Functor.assoc, ← Coarsening.functor_comp, hcg]
        rfl }
  exact ⟨d, Coarsening.ext hgf, Coarsening.ext hfg⟩

/-- Isomorphisms preserve the size. -/
theorem Coarsening.size_eq_of_isIso {c : Coarsening A D} (h : c.IsIso) : D.size = A.size := by
  obtain ⟨d, -, -⟩ := h
  exact le_antisymm c.size_le d.size_le

theorem Coarsening.isIso_iff_size_eq (c : Coarsening A D) : c.IsIso ↔ D.size = A.size :=
  ⟨Coarsening.size_eq_of_isIso, c.isIso_of_size_eq⟩

/-- **A non-invertible coarsening strictly decreases the size.** -/
theorem Coarsening.size_lt (c : Coarsening A D) (h : ¬ c.IsIso) : D.size < A.size :=
  lt_of_le_of_ne c.size_le fun he => h (c.isIso_of_size_eq he)

variable (B n C) in
/-- `ProperCoarsening D A`: `D` is the target of a non-invertible coarsening out of `A`. -/
def ProperCoarsening (D A : LSTower B n C) : Prop := ∃ c : Coarsening A D, ¬ c.IsIso

/-- **Termination** (the termination clause of DD 5.3.60): over a finite base there is no
infinite chain of proper coarsenings. -/
theorem wellFounded_properCoarsening : WellFounded (ProperCoarsening B n C) :=
  Subrelation.wf (fun {_ _} ⟨c, hc⟩ => c.size_lt hc) (InvImage.wf size wellFounded_lt)

/-- **A bound on chains**: a chain of `m` proper coarsenings out of `A` has `m ≤ size A`. -/
theorem chain_length_le {m : ℕ} (s : ℕ → LSTower B n C)
    (hs : ∀ k < m, ProperCoarsening B n C (s (k + 1)) (s k)) : m ≤ (s 0).size := by
  have key : ∀ k ≤ m, (s k).size + k ≤ (s 0).size := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := hs k (by omega)
      have := c.size_lt hc
      have := ih (by omega)
      omega
  have := key m le_rfl
  omega

/-- **Normalized forms exist, by termination**, relative to any class `P` of coarsenings that
contains the identities and is closed under composition: every tower over a finite base has a
`P`-coarsening whose target is `P`-normalized (every outgoing `P`-coarsening is an isomorphism). -/
theorem exists_normal_of_finite (P : ∀ {A D : LSTower B n C}, Coarsening A D → Prop)
    (hid : ∀ A, P (Coarsening.id A))
    (hcomp : ∀ {A D W : LSTower B n C} (c : Coarsening A D) (d : Coarsening D W), P c → P d →
      P (c.comp d))
    (A : LSTower B n C) :
    ∃ R : Out A, P R.map ∧ ∀ R' : Out R.tgt, P R'.map → R'.map.IsIso := by
  induction hA : A.size using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hN : ∀ R' : Out A, P R'.map → R'.map.IsIso
    · exact ⟨Out.refl A, hid A, hN⟩
    · push Not at hN
      obtain ⟨R, hP, hR⟩ := hN
      obtain ⟨R', hP', hN'⟩ := ih _ (hA ▸ R.map.size_lt hR) R.tgt rfl
      exact ⟨⟨R'.tgt, R.map.comp R'.map⟩, hcomp _ _ hP hP', hN'⟩

/-- **Normalized forms exist over a finite base**, without the construction of CN6. -/
theorem exists_isNormal_of_finite (A : LSTower B n C) : ∃ R : Out A, R.tgt.IsNormal := by
  obtain ⟨R, -, hR⟩ := exists_normal_of_finite (fun _ => True) (fun _ => trivial)
    (fun _ _ _ _ => trivial) A
  exact ⟨R, isNormal_iff_forall_isIso.2 fun R' => hR R' trivial⟩

variable {P : Type u₁} [PartialOrder P]

/-- **DD Prop. 5.3.60 for stratified towers over a finite base**: chains of proper coarsenings
terminate, and `strat_confluence`: a normalized stratified coarsening `A → N`, which every
coarsening with normalized target reaches by a unique compatible isomorphism, and which is the
only coarsening `A → N`. -/
theorem strat_confluence_fin (A : LSTower B n P) (hA : A.IsStrat) :
    WellFounded (ProperCoarsening B n P) ∧
    ∃ R : Out A, R.tgt.IsStrat ∧ R.tgt.IsNormal ∧
      (∀ R' : Out A, R'.tgt.IsNormal →
        ∃! h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map ∧ h.IsIso) ∧
      ∀ c : Coarsening A R.tgt, c = R.map :=
  ⟨wellFounded_properCoarsening, strat_confluence A hA⟩

end LSTower

/-! ### Checks -/

namespace Tests

open LSTower

/-- The closed point `s` has a proper coarsening although it has one element: the size also
counts its singular element. -/
example : ∃ D, ProperCoarsening _ 1 _ D s0 := by
  by_contra h
  push Not at h
  exact point_not_isNormal (isNormal_iff_forall_isIso.2 fun R => by
    by_contra hR
    exact h R.tgt ⟨R.map, hR⟩)

end Tests

end FCT.Truss
