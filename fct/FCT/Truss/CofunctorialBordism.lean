module

public import FCT.Truss.Coarsening
public import FCT.Truss.Determination
public import FCT.Truss.BundleMapMismatch
public import FCT.Truss.ZigzagHRV
public import FCT.Truss.LabelledComposition
public import FCT.Truss.BundleCoarsening

/-!
# Concordances versus bundle maps on the right subcategory (PLAN B1, row BU5)

`FCT.Truss.BundleMapMismatch` shows that, over a point, concordances (bordisms; DD's 1-truss
bundle bordisms) and DD's 1-truss bundle maps (DD Def. 2.1.87: diposet maps over a base map; over
a point, 1-truss maps of fibres, DD Def. 2.1.16) do not correspond on all maps.  This file
identifies the subcategories on which they do correspond, and shows that the candidate guessed
there ("contravariant, endpoint-preserving regular maps of open fibres") is correct only on one
side: it gives a proper subcategory of concordances.

The comparison is DD's own notion of a *corepresentable* Boolean profunctor (DD Term. 2.1.42:
`R` is corepresentable if `R = Hom_X(-, F -)` for a functor `F : Y → X`; here called
*cofunctorial*, the book's earlier name).  For a 1-truss map
`F : Y → X`, put `R_F a b :↔ a ⊴ F b`.

## Main results (any 1-trusses, not only open or coordinate ones)

* `Hom.IsSingBij F`: every singular element of the target has exactly one preimage.
* `Hom.isBordism_cof`: if `F : Y → X` is regular and `IsSingBij`, then `R_F : X ⇸ Y` is a
  bordism (`Hom.cof`).  Its regular function is `F` itself (`Hom.cof_reg`), and its singular
  function is the inverse of `F` over singular elements (`Hom.cof_sing`).
* `Bordism.IsCof B`: `B` is cofunctorial.  `Bordism.isCof_iff_injective_sing`: **a bordism is
  cofunctorial iff its singular function is injective.**  The proof uses frame-convexity of the
  columns of a bordism (`IsBordism.rel_of_fLT_of_fLT'`).
* **`Hom.cofEquiv`**: regular, singular-bijective maps `Y → X` are in bijection with
  bordisms `X ⇸ Y` whose singular function is injective.  The bijection is contravariantly
  functorial: `Hom.cof_id`, `Hom.cof_comp` (`cof (G ≫ F) = cof F ≫ cof G`).
* Open coordinate fibres (`Coord.isSingBij_iff_endpoints`): a regular map `Open l → Open k` is
  singular-bijective iff it preserves both endpoints.  So endpoint-preserving regular maps of
  open fibres correspond contravariantly to the bordisms with injective singular function (HRV:
  injective `fˢ`, equivalently surjective `fʳ = regDual fˢ`,
  `Diagram.Theory.Normalize.Relative.regDual_surj`).

## Over a base

* `Bundle.Hom.IsCofMap c`: a base-preserving bundle map `c : q → p` (DD Def. 2.1.87, `G = id`;
  `Bundle.Hom`) whose fibre restrictions are regular and singular-bijective.
* `Bundle.Hom.exists_lift`: if `a ⊴ c b'` across an arrow `x ≤ y`, then `a ⊴ c b` for some
  `b ⊴ b'` over `x`.  This is the naturality of the fibrewise cofunctorial bordisms.
* `Bundle.Hom.cofTrans`: the natural transformation `p.toFunctor ⟶ q.toFunctor` (a concordance
  `p ⇒ q`, by `TrsConc₁.equivalence`) with components `cof (c.fib x)`; `cofTrans_id`,
  `cofTrans_comp` (contravariant).
* **`Bundle.cofMapEquiv`**: cofunctorial bundle maps `q → p` correspond to natural
  transformations `p.toFunctor ⟶ q.toFunctor` with fibrewise injective singular functions.  The
  inverse `Bundle.ofTrans` assembles the fibre maps; monotonicity across fibres is naturality.

## Where the candidate fails

* `Coord.merge`, the bordism `Open 2 ⇸ Open 1` of the constant map `Fin 2 → Fin 1` (two singular
  points merging), is a concordance with non-injective singular function, so it is not
  cofunctorial (`Coord.not_isCof_merge`).  There is no regular singular-bijective map
  `Open 1 → Open 2` at all (`Coord.not_isSingBij_open_one_two`).
* `pickReg i : Open 0 → Open 1` is regular but not singular-bijective and does not preserve both
  endpoints (`Coord.pickReg_not_isSingBij`); it has no concordance.

So concordances strictly contain (the opposite of) endpoint-preserving regular maps.  Every
concordance of open fibres is the cofunctorial bordism of such a map exactly when no two
singular points merge.  The remaining bordisms (non-injective `fˢ`) are *functorial* on the
singular side but are not given by any 1-truss map in either direction (see
`BundleMapMismatch.lean`).

Erratum noted on the way: an earlier version of the book claimed that any regular map of open
trusses is balanced, omitting injectivity; that observation was removed from the current version
of the book, and the correct injective form is DD Obs. 2.3.63 (open embeddings are balanced, with
Terminology 2.3.62).  `collapseOpen : Open 1 → Open 0` is regular and not singular
(`Interval.lean`, Checks); injective regular maps out of open 1-trusses are balanced
(`Hom.IsRegular.isBalanced_of_injective`).  Here `collapseOpen` is singular-bijective (vacuously), and `cof
collapseOpen` is the bordism `Open 0 ⇸ Open 1` in which a singular point is born.
-/

@[expose] public section

namespace FCT.Truss

universe u v w

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U]

namespace OneTrussStr

variable {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-! ### Frame position of face-related elements -/

/-- If `c ⊴ z` then `c` lies frame-weakly above everything frame-below `z`. -/
lemma fLE_of_le_of_fLT {c z w : T} (h : c ≤ z) (hw : X.FLT w z) : X.FLE w c := by
  rcases X.le_iff.1 h with rfl | ⟨hadj, -⟩
  · exact le_of_lt (α := X.Fr) hw
  · rcases hadj with hc | hc
    · exact CovBy.le_of_lt (α := X.Fr) hc hw
    · exact le_of_lt (α := X.Fr) (lt_trans (α := X.Fr) hw (CovBy.lt (α := X.Fr) hc))

/-- An element frame-adjacent to a regular element is singular. -/
lemma dim_eq_zero_of_fAdj {a c : T} (h : X.FAdj a c) (ha : X.dim a = 1) : X.dim c = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one (X.dim c) with hc | hc
  · exact hc
  · exact absurd (ha.trans hc.symm) (X.dim_ne_of_fAdj h)

/-! ### Singular-bijective maps -/

namespace Hom

/-- A 1-truss map is *singular-bijective* if every singular element of the target has exactly
one preimage. -/
def IsSingBij (F : Hom X Y) : Prop := ∀ b, Y.dim b = 0 → ∃! a, F.toFun a = b

lemma IsRegular.dim_eq_zero {F : Hom X Y} (hF : F.IsRegular) {a : T}
    (ha : Y.dim (F.toFun a) = 0) : X.dim a = 0 := by
  by_contra h
  have := hF a (dim_eq_one_of_ne_zero h)
  rw [ha] at this
  exact absurd this (by decide)

/-- **Injective regular maps out of open 1-trusses are balanced** (DD Obs. 2.3.63, there with open
target too; the injectivity-free claim of an earlier version of the book, since removed, is refuted
by `collapseOpen`). -/
theorem IsRegular.isBalanced_of_injective {F : Hom X Y} (hX : X.IsOpen) (hF : F.IsRegular)
    (hinj : Function.Injective F.toFun) : F.IsBalanced := by
  refine ⟨fun a ha => ?_, hF⟩
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := hX a ha
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' hb
  obtain ⟨c', hc', -⟩ := X.exists_fCov_of_fLT hb'
  have hca : c < a := lt_of_fAdj_of_dim_eq_zero (Or.inl hc) ha
  have hc'a : c' < a := lt_of_fAdj_of_dim_eq_zero (Or.inr hc') ha
  by_contra h
  have h1 : Y.dim (F.toFun a) = 1 := dim_eq_one_of_ne_zero h
  have e := hinj ((Y.eq_of_le_of_dim_eq_one (F.face_mono hca.le) h1).trans
    (Y.eq_of_le_of_dim_eq_one (F.face_mono hc'a.le) h1).symm)
  subst e
  exact lt_asymm (α := X.Fr) (X.fLT_of_fCov hc) (X.fLT_of_fCov hc')

lemma id_isRegular : (Hom.id X).IsRegular := fun _ h => h

lemma id_isSingBij : (Hom.id X).IsSingBij := fun b _ => ⟨b, rfl, fun _ h => h⟩

lemma IsRegular.comp {F : Hom X Y} {G : Hom Y Z} (hF : F.IsRegular) (hG : G.IsRegular) :
    (F.comp G).IsRegular := fun a ha => hG _ (hF a ha)

lemma IsSingBij.comp {F : Hom X Y} {G : Hom Y Z} (hG : G.IsRegular) (hF' : F.IsSingBij)
    (hG' : G.IsSingBij) : (F.comp G).IsSingBij := by
  intro c hc
  obtain ⟨b, hb, hbu⟩ := hG' c hc
  obtain ⟨a, ha, hau⟩ := hF' b (hG.dim_eq_zero (hb ▸ hc))
  refine ⟨a, ?_, fun a' h' => hau a' (hbu _ h')⟩
  show G.toFun (F.toFun a) = c
  rw [ha, hb]

/-! ### The cofunctorial bordism of a map -/

/-- **The cofunctorial profunctor `a ⊴ F b` of a regular, singular-bijective map `F : Y → X` is
a bordism `X ⇸ Y`.** -/
theorem isBordism_cof (F : Hom Y X) (hF : F.IsRegular) (hF' : F.IsSingBij) :
    IsBordism X Y (fun a b => a ≤ F.toFun b) where
  nonempty := let ⟨b⟩ := Y.nonempty; ⟨_, b, le_rfl⟩
  mono := fun _ _ _ _ ha hb h => ha.trans (h.trans (F.face_mono hb))
  sing_exists := fun a ha => by
    obtain ⟨b, hb, -⟩ := hF' a ha
    exact ⟨b, hF.dim_eq_zero (hb ▸ ha), hb.ge⟩
  sing_unique := fun a b b' _ _ h h' ha => by
    obtain ⟨c, -, hc⟩ := hF' a ha
    rw [hc b (X.eq_of_le_of_dim_eq_zero h ha).symm, hc b' (X.eq_of_le_of_dim_eq_zero h' ha).symm]
  reg_exists := fun b hb => ⟨F.toFun b, hF b hb, le_rfl⟩
  reg_unique := fun a a' b _ _ h h' hb => by
    rw [X.eq_of_le_of_dim_eq_one h (hF b hb), X.eq_of_le_of_dim_eq_one h' (hF b hb)]
  bimono := by
    intro a a' b b' haa hbb h1 h2
    have hfr : X.FLE (F.toFun b) (F.toFun b') := F.frame_mono (le_of_lt (α := Y.Fr) hbb)
    rcases eq_or_ne (F.toFun b) (F.toFun b') with he | hne
    · -- `F b = F b'` is singular, so `b = b'`.
      have hz : X.dim (F.toFun b) = 0 := by
        by_cases ha : a = F.toFun b
        · have hne : a' ≠ F.toFun b := fun e => (ne_of_lt (α := X.Fr) haa) (ha.trans e.symm)
          exact (X.dim_of_lt (lt_of_le_of_ne h2 hne)).2
        · exact (X.dim_of_lt (lt_of_le_of_ne (h1.trans he.symm.le) ha)).2
      obtain ⟨c, -, hc⟩ := hF' _ hz
      exact (ne_of_lt (α := Y.Fr) hbb) ((hc b rfl).trans (hc b' he.symm).symm)
    · -- `F b ≺ F b'`: then `a = F b ⋖ a'`, two adjacent regular elements.
      have hlt : X.FLT (F.toFun b) (F.toFun b') := lt_of_le_of_ne (α := X.Fr) hfr hne
      have h3 : X.FLE (F.toFun b) a := fLE_of_le_of_fLT h1 hlt
      have hne' : a' ≠ F.toFun b := fun e =>
        (not_le_of_gt (α := X.Fr) haa) (by rw [e]; exact h3)
      obtain ⟨hadj, ha'⟩ := X.lt_iff.1 (lt_of_le_of_ne h2 hne')
      have hcov : X.FCov (F.toFun b) a' := hadj.resolve_left fun h =>
        (not_le_of_gt (α := X.Fr) haa)
          (le_trans (α := X.Fr) (le_of_lt (α := X.Fr) (CovBy.lt (α := X.Fr) h)) h3)
      have hfa : a = F.toFun b :=
        le_antisymm (α := X.Fr) (CovBy.le_of_lt (α := X.Fr) hcov haa) h3
      have ha1 : X.dim a = 1 := (X.dim_of_lt (lt_of_le_of_ne h1 (hfa.trans_ne hne))).1
      exact X.dim_ne_of_fAdj (Or.inl (by rw [hfa]; exact hcov)) (ha1.trans ha'.symm)

/-- The cofunctorial bordism `X ⇸ Y` of a regular, singular-bijective map `F : Y → X`. -/
noncomputable def cof (F : Hom Y X) (hF : F.IsRegular) (hF' : F.IsSingBij) : Bordism X Y :=
  Bordism.ofIsBordism (isBordism_cof F hF hF')

variable (F : Hom Y X) (hF : F.IsRegular) (hF' : F.IsSingBij)

@[simp] lemma cof_rel (a : T) (b : S) : (cof F hF hF').rel a b ↔ a ≤ F.toFun b := Iff.rfl

/-- The regular function of `cof F` is `F`. -/
lemma cof_reg (b : {b // Y.dim b = 1}) : ((cof F hF hF').reg b).1 = F.toFun b.1 :=
  (cof F hF hF').reg_eq b.2 (hF b.1 b.2) le_rfl

/-- The singular function of `cof F` is the inverse of `F` over singular elements. -/
lemma cof_sing (a : {a // X.dim a = 0}) : F.toFun ((cof F hF hF').sing a).1 = a.1 :=
  (X.eq_of_le_of_dim_eq_zero ((cof F hF hF').rel_sing a) a.2).symm

/-- `cof` of the identity is the identity bordism. -/
theorem cof_id : cof (Hom.id X) id_isRegular id_isSingBij = Bordism.id X :=
  Bordism.ext rfl

/-- **Contravariant functoriality**: `cof (G ≫ F) = cof F ≫ cof G`. -/
theorem cof_comp (G : Hom Z Y) (hG : G.IsRegular) (hG' : G.IsSingBij) :
    cof (G.comp F) (hG.comp hF) (IsSingBij.comp hF hG' hF') =
      (cof F hF hF').comp (cof G hG hG') :=
  Bordism.ext <| funext fun _ => funext fun c => propext
    ⟨fun h => ⟨G.toFun c, h, le_rfl⟩, fun ⟨_, h₁, h₂⟩ => h₁.trans (F.face_mono h₂)⟩

/-- `cof` is injective on maps. -/
theorem cof_injective {F F' : Hom Y X} {hF : F.IsRegular} {hF' : F.IsSingBij}
    {hG : F'.IsRegular} {hG' : F'.IsSingBij} (h : cof F hF hF' = cof F' hG hG') : F = F' := by
  refine Hom.ext fun b => le_antisymm ?_ ?_
  · have : (cof F hF hF').rel (F.toFun b) b := le_rfl
    rw [h] at this
    exact this
  · have : (cof F' hG hG').rel (F'.toFun b) b := le_rfl
    rw [← h] at this
    exact this

end Hom

end OneTrussStr

open OneTrussStr

/-! ### Cofunctorial bordisms -/

namespace Bordism

variable {X : OneTrussStr T} {Y : OneTrussStr S}

/-- A bordism is *cofunctorial* (DD's *corepresentable*, Term. 2.1.42) if it is `Hom_X(-, G -)` for
a function
`G`. -/
def IsCof (B : Bordism X Y) : Prop := ∃ G : S → T, ∀ a b, B.rel a b ↔ a ≤ G b

omit [PartialOrder S] in
lemma IsCof.eq {G G' : S → T} (h : ∀ a b, a ≤ G b ↔ a ≤ G' b) : G = G' :=
  funext fun _ => le_antisymm ((h _ _).1 le_rfl) ((h _ _).2 le_rfl)

/-- A cofunctorial bordism has an injective singular function. -/
theorem IsCof.injective_sing {B : Bordism X Y} (h : IsCof B) : Function.Injective B.sing := by
  obtain ⟨G, hG⟩ := h
  intro s s' he
  apply Subtype.ext
  have h1 := (hG _ _).1 (B.rel_sing s)
  have h2 := (hG _ _).1 (B.rel_sing s')
  rw [← he] at h2
  exact (X.eq_of_le_of_dim_eq_zero h1 s.2).trans (X.eq_of_le_of_dim_eq_zero h2 s'.2).symm

/-- A bordism with injective singular function is cofunctorial: each column `{a | R a b}` is a
principal down-set. -/
theorem isCof_of_injective_sing (B : Bordism X Y) (hinj : Function.Injective B.sing) :
    IsCof B := by
  have hsing : ∀ {b} s s', X.dim s = 0 → X.dim s' = 0 → B.rel s b → B.rel s' b → s = s' := by
    intro b s s' hs hs' h h'
    have hb : Y.dim b = 0 := B.isBordism.dim_eq_zero_of_rel hs h
    exact congrArg Subtype.val (hinj (a₁ := ⟨s, hs⟩) (a₂ := ⟨s', hs'⟩)
      (Subtype.ext ((B.sing_eq hs hb h).trans (B.sing_eq hs' hb h').symm)))
  have key : ∀ b, ∃ g, ∀ a, B.rel a b ↔ a ≤ g := by
    intro b
    by_cases hs : ∃ s, X.dim s = 0 ∧ B.rel s b
    · obtain ⟨s, hs0, hsb⟩ := hs
      refine ⟨s, fun a => ⟨fun ha => ?_, fun ha => B.isBordism.mono ha le_rfl hsb⟩⟩
      by_cases ha0 : X.dim a = 0
      · exact (hsing a s ha0 hs0 ha hsb).le
      have ha1 := dim_eq_one_of_ne_zero ha0
      have hne : a ≠ s := (ne_of_dim_eq_zero_of_dim_eq_one hs0 ha1).symm
      refine X.le_iff.2 (Or.inr ⟨?_, ha1⟩)
      rcases X.fLT_or_fLT_of_ne hne with hlt | hlt
      · obtain ⟨c, hc, hcs⟩ := X.exists_fCov_of_fLT hlt
        rcases eq_or_ne c s with rfl | hcs'
        · exact Or.inl hc
        exfalso
        have hcb := B.isBordism.rel_of_fLT_of_fLT' ha hsb (X.fLT_of_fCov hc)
          (X.fLT_of_fLE_of_ne hcs hcs')
        exact hcs' (hsing c s (dim_eq_zero_of_fAdj (Or.inl hc) ha1) hs0 hcb hsb)
      · obtain ⟨c, hc, hsc⟩ := X.exists_fCov_of_fLT' hlt
        rcases eq_or_ne s c with rfl | hsc'
        · exact Or.inr hc
        exfalso
        have hcb := B.isBordism.rel_of_fLT_of_fLT' hsb ha (X.fLT_of_fLE_of_ne hsc hsc')
          (X.fLT_of_fCov hc)
        exact hsc' (hsing s c hs0 (dim_eq_zero_of_fAdj (Or.inr hc) ha1) hsb hcb)
    · push Not at hs
      obtain ⟨a₀, ha₀⟩ := B.isBordism.exists_rel_left b
      have h1 : ∀ a, B.rel a b → X.dim a = 1 := fun a h =>
        dim_eq_one_of_ne_zero fun h0 => hs a h0 h
      refine ⟨a₀, fun a => ⟨fun ha => le_of_eq ?_, fun ha => ?_⟩⟩
      · by_contra hne
        rcases X.fLT_or_fLT_of_ne hne with hlt | hlt
        · obtain ⟨c, hc, hca⟩ := X.exists_fCov_of_fLT hlt
          have hc0 := dim_eq_zero_of_fAdj (Or.inl hc) (h1 a ha)
          have hca' : c ≠ a₀ := ne_of_dim_eq_zero_of_dim_eq_one hc0 (h1 a₀ ha₀)
          have hcb := B.isBordism.rel_of_fLT_of_fLT' ha ha₀ (X.fLT_of_fCov hc)
            (X.fLT_of_fLE_of_ne hca hca')
          exact absurd (hc0.symm.trans (h1 c hcb)) (by decide)
        · obtain ⟨c, hc, hca⟩ := X.exists_fCov_of_fLT' hlt
          have hc0 := dim_eq_zero_of_fAdj (Or.inr hc) (h1 a ha)
          have hca' : a₀ ≠ c := (ne_of_dim_eq_zero_of_dim_eq_one hc0 (h1 a₀ ha₀)).symm
          have hcb := B.isBordism.rel_of_fLT_of_fLT' ha₀ ha (X.fLT_of_fLE_of_ne hca hca')
            (X.fLT_of_fCov hc)
          exact absurd (hc0.symm.trans (h1 c hcb)) (by decide)
      · rw [X.eq_of_le_of_dim_eq_one ha (h1 a₀ ha₀)]
        exact ha₀
  choose G hG using key
  exact ⟨G, fun a b => hG b a⟩

/-- **A bordism is cofunctorial iff its singular function is injective.** -/
theorem isCof_iff_injective_sing (B : Bordism X Y) : IsCof B ↔ Function.Injective B.sing :=
  ⟨IsCof.injective_sing, B.isCof_of_injective_sing⟩

/-- The map `Y → X` of a cofunctorial bordism `X ⇸ Y`. -/
noncomputable def IsCof.hom {B : Bordism X Y} (h : IsCof B) : Hom Y X where
  toFun := h.choose
  face_mono := fun b b' hbb => by
    have hG := h.choose_spec
    exact (hG _ _).1 (B.isBordism.mono le_rfl hbb ((hG _ _).2 le_rfl))
  frame_mono := fun b b' hbb => by
    have hG := h.choose_spec
    by_contra hlt
    have hlt : X.FLT (h.choose b') (h.choose b) := (not_le (α := X.Fr)).1 hlt
    rcases eq_or_ne b b' with rfl | hne
    · exact (lt_irrefl (α := X.Fr) _) hlt
    exact B.isBordism.bimono hlt (Y.fLT_of_fLE_of_ne hbb hne) ((hG _ _).2 le_rfl)
      ((hG _ _).2 le_rfl)

lemma IsCof.rel_iff {B : Bordism X Y} (h : IsCof B) (a : T) (b : S) :
    B.rel a b ↔ a ≤ h.hom.toFun b :=
  h.choose_spec a b

lemma IsCof.hom_isRegular {B : Bordism X Y} (h : IsCof B) : h.hom.IsRegular := fun _ hb =>
  B.isBordism.dim_eq_one_of_rel hb ((h.rel_iff _ _).2 le_rfl)

lemma IsCof.hom_isSingBij {B : Bordism X Y} (h : IsCof B) : h.hom.IsSingBij := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := B.isBordism.sing_exists a ha
  refine ⟨b, (X.eq_of_le_of_dim_eq_zero ((h.rel_iff _ _).1 hab) ha).symm, fun b' hb' => ?_⟩
  have hab' : B.rel a b' := (h.rel_iff _ _).2 hb'.ge
  exact B.isBordism.sing_unique a b' b (B.isBordism.dim_eq_zero_of_rel ha hab') hb hab' hab ha

lemma IsCof.cof_hom {B : Bordism X Y} (h : IsCof B) :
    Hom.cof h.hom h.hom_isRegular h.hom_isSingBij = B :=
  Bordism.ext <| funext fun a => funext fun b => propext (h.rel_iff a b).symm

end Bordism

namespace OneTrussStr.Hom

variable {X : OneTrussStr T} {Y : OneTrussStr S}

lemma isCof_cof (F : Hom Y X) (hF : F.IsRegular) (hF' : F.IsSingBij) :
    (cof F hF hF').IsCof :=
  ⟨F.toFun, fun _ _ => Iff.rfl⟩

/-- **Regular, singular-bijective maps `Y → X` are the cofunctorial bordisms `X ⇸ Y`**. -/
noncomputable def cofEquiv :
    {F : Hom Y X // F.IsRegular ∧ F.IsSingBij} ≃ {B : Bordism X Y // B.IsCof} where
  toFun F := ⟨cof F.1 F.2.1 F.2.2, isCof_cof _ _ _⟩
  invFun B := ⟨B.2.hom, B.2.hom_isRegular, B.2.hom_isSingBij⟩
  left_inv F := Subtype.ext <| Hom.ext fun b => congrFun
    (Bordism.IsCof.eq fun a b => ((isCof_cof F.1 F.2.1 F.2.2).rel_iff a b).symm) b
  right_inv B := Subtype.ext B.2.cof_hom

/-- **Comparison of concordances with bundle maps over a point.**  Regular, singular-bijective
1-truss maps `Y → X` correspond to the bordisms `X ⇸ Y` with injective singular function, by
`F ↦ (a ⊴ F b)`; contravariantly functorial by `cof_id` and `cof_comp`. -/
noncomputable def regEquiv :
    {F : Hom Y X // F.IsRegular ∧ F.IsSingBij} ≃
      {B : Bordism X Y // Function.Injective B.sing} :=
  cofEquiv.trans (Equiv.subtypeEquivRight fun B => B.isCof_iff_injective_sing)

end OneTrussStr.Hom

/-! ### Open coordinate fibres: singular-bijective means endpoint-preserving -/

namespace Coord

open OneTrussStr

variable {k l : ℕ}

lemma Open.dim_eq_one_iff' (a : Open k) : (str (2 * k + 1) 1).dim a = 1 ↔ a.idx.val % 2 = 0 := by
  rw [str_dim, dim_eq_one_iff]; unfold IsReg; simp only [Fin.val_one]; omega

lemma Open.dim_eq_zero_iff' (a : Open k) :
    (str (2 * k + 1) 1).dim a = 0 ↔ a.idx.val % 2 = 1 := by
  rw [str_dim, dim_eq_zero_iff]; simp only [Fin.val_one]; omega

variable (F : Hom (str (2 * l + 1) 1) (str (2 * k + 1) 1))

/-- A 1-truss map moves consecutive positions at most one step apart. -/
lemma Open.hom_step (n : ℕ) (hn : n + 1 < 2 * l + 1) :
    (F.toFun ⟨⟨n + 1, hn⟩⟩).idx.val ≤ (F.toFun ⟨⟨n, by omega⟩⟩).idx.val + 1 := by
  have hle : (⟨⟨n, by omega⟩⟩ : Open l) ≤ ⟨⟨n + 1, hn⟩⟩ ∨
      (⟨⟨n + 1, hn⟩⟩ : Open l) ≤ ⟨⟨n, by omega⟩⟩ := by
    rw [Open.le_iff, Open.le_iff]; dsimp only; omega
  rcases hle with h | h
  · have := F.face_mono h; rw [Open.le_iff] at this; omega
  · have := F.face_mono h; rw [Open.le_iff] at this; omega

lemma Open.hom_fLE {a b : Open l} (h : a.idx.val ≤ b.idx.val) :
    (F.toFun a).idx.val ≤ (F.toFun b).idx.val :=
  str_fLE.1 (F.frame_mono (str_fLE.2 h))

/-- **On open coordinate fibres, a regular map is singular-bijective iff it preserves both
endpoints.** -/
theorem isSingBij_iff_endpoints (hF : F.IsRegular) :
    F.IsSingBij ↔ F.toFun (Open.reg 0) = Open.reg 0 ∧
      F.toFun (Open.reg (Fin.last l)) = Open.reg (Fin.last k) := by
  have hreg : ∀ i, (F.toFun (Open.reg i)).idx.val % 2 = 0 := fun i =>
    (Open.dim_eq_one_iff' _).1 (hF _ (Open.reg_dim i))
  constructor
  · intro hb
    constructor
    · rw [Open.ext_iff']
      simp only [Open.reg_val, Fin.val_zero, mul_zero]
      by_contra h0
      have := hreg 0
      have hk : 1 < 2 * k + 1 := by have := (F.toFun (Open.reg 0)).idx.isLt; omega
      obtain ⟨b, hb1, -⟩ := hb ⟨⟨1, hk⟩⟩ ((Open.dim_eq_zero_iff' _).2 rfl)
      have := Open.hom_fLE F (a := Open.reg 0) (b := b) (by simp)
      rw [hb1] at this
      dsimp only at this
      omega
    · rw [Open.ext_iff']
      simp only [Open.reg_val, Fin.val_last]
      have hlt := (F.toFun (Open.reg (Fin.last l))).idx.isLt
      by_contra h0
      have := hreg (Fin.last l)
      obtain ⟨b, hb1, -⟩ := hb ⟨⟨2 * k - 1, by omega⟩⟩ ((Open.dim_eq_zero_iff' _).2 (by
        dsimp only; omega))
      have := Open.hom_fLE F (a := b) (b := Open.reg (Fin.last l))
        (by have := b.idx.isLt; simp only [Open.reg_val, Fin.val_last]; omega)
      rw [hb1] at this
      dsimp only at this
      omega
  · rintro ⟨h0, h1⟩ b hb
    have hbo : b.idx.val % 2 = 1 := (Open.dim_eq_zero_iff' b).1 hb
    have hbl := b.idx.isLt
    have hsing : ∀ a, F.toFun a = b → a.idx.val % 2 = 1 := fun a ha =>
      (Open.dim_eq_zero_iff' a).1 (hF.dim_eq_zero (by rw [ha]; exact hb))
    -- Uniqueness: a regular position between two preimages would map to `b`.
    have huniq : ∀ a a' : Open l, F.toFun a = b → F.toFun a' = b → ¬ a.idx.val < a'.idx.val := by
      intro a a' ha ha' hlt
      have hao := hsing a ha
      have ha'o := hsing a' ha'
      have hc : a.idx.val + 1 < 2 * l + 1 := by have := a'.idx.isLt; omega
      have e1 := Open.hom_fLE F (a := a) (b := ⟨⟨a.idx.val + 1, hc⟩⟩) (by dsimp only; omega)
      have e2 := Open.hom_fLE F (a := ⟨⟨a.idx.val + 1, hc⟩⟩) (b := a') (by dsimp only; omega)
      rw [ha] at e1
      rw [ha'] at e2
      have := (Open.dim_eq_one_iff' _).1 (hF ⟨⟨a.idx.val + 1, hc⟩⟩
        ((Open.dim_eq_one_iff' _).2 (by dsimp only; omega)))
      omega
    -- Existence: a discrete intermediate value argument.
    let φ : ℕ → ℕ := fun n => if h : n < 2 * l + 1 then (F.toFun ⟨⟨n, h⟩⟩).idx.val else 2 * k
    have hφ0 : φ 0 = 0 := by
      have := congrArg (fun a : Open k => a.idx.val) h0
      simpa [φ, Open.reg] using this
    have hφl : φ (2 * l) = 2 * k := by
      have := congrArg (fun a : Open k => a.idx.val) h1
      simpa [φ, Open.reg] using this
    have hex : ∃ n, b.idx.val ≤ φ n := ⟨2 * l, by rw [hφl]; omega⟩
    have hn₀ := Nat.find_spec hex
    have hle : Nat.find hex ≤ 2 * l := Nat.find_min' hex (by rw [hφl]; omega)
    have hpos : Nat.find hex ≠ 0 := fun h => by rw [h, hφ0] at hn₀; omega
    have hprev := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hstep : φ (Nat.find hex - 1 + 1) ≤ φ (Nat.find hex - 1) + 1 := by
      have h₁ : Nat.find hex - 1 + 1 < 2 * l + 1 := by omega
      have h₂ : Nat.find hex - 1 < 2 * l + 1 := by omega
      rw [show φ (Nat.find hex - 1 + 1) = _ from dite_eq_left h₁,
        show φ (Nat.find hex - 1) = _ from dite_eq_left h₂]
      exact Open.hom_step F _ _
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hstep
    have hval : φ (Nat.find hex) = b.idx.val := by omega
    have hlt : Nat.find hex < 2 * l + 1 := by omega
    rw [show φ (Nat.find hex) = (F.toFun ⟨⟨Nat.find hex, hlt⟩⟩).idx.val from
      dite_eq_left hlt] at hval
    have ha : F.toFun ⟨⟨Nat.find hex, hlt⟩⟩ = b := Open.ext_iff'.2 hval
    refine ⟨⟨⟨Nat.find hex, hlt⟩⟩, ha, fun a' ha' => ?_⟩
    rw [Open.ext_iff']
    have := huniq _ _ ha ha'
    have := huniq _ _ ha' ha
    dsimp only at *
    omega

/-! ### Where the candidate comparison fails -/

/-- The concordance `Open 2 ⇸ Open 1` in which the two singular points merge. -/
noncomputable def merge : Bordism (str (2 * 2 + 1) 1) (str (2 * 1 + 1) 1) :=
  openBordism (OrderHom.const (Fin 2) (0 : Fin 1))

/-- **`merge` is not cofunctorial**: its singular function is not injective. -/
theorem not_isCof_merge : ¬ merge.IsCof := by
  intro h
  have e : ∀ b : {b : Open 1 // (str (2 * 1 + 1) 1).dim b = 0}, b.1 = Open.sing 0 := fun b => by
    have := (Open.dim_eq_zero_iff' b.1).1 b.2
    have := b.1.idx.isLt
    exact Open.ext_iff'.2 (by simp only [Open.sing_val, Fin.val_zero]; omega)
  have := h.injective_sing (a₁ := ⟨Open.sing 0, Open.sing_dim 0⟩)
    (a₂ := ⟨Open.sing 1, Open.sing_dim 1⟩) (Subtype.ext (by rw [e, e]))
  exact absurd (congrArg (fun a => a.1.idx.val) this) (by simp)

/-- **No regular, singular-bijective map `Open 1 → Open 2` exists**, although there are
concordances `Open 2 ⇸ Open 1` (`merge`). -/
theorem not_isSingBij_open_one_two (F : Hom (str (2 * 1 + 1) 1) (str (2 * 2 + 1) 1))
    (hF : F.IsRegular) : ¬ F.IsSingBij := by
  intro h
  obtain ⟨a, ha, -⟩ := h (Open.sing 0) (Open.sing_dim 0)
  obtain ⟨a', ha', -⟩ := h (Open.sing 1) (Open.sing_dim 1)
  have h1 := (Open.dim_eq_zero_iff' a).1 (hF.dim_eq_zero (by rw [ha]; exact Open.sing_dim 0))
  have h2 := (Open.dim_eq_zero_iff' a').1 (hF.dim_eq_zero (by rw [ha']; exact Open.sing_dim 1))
  have : a = a' := Open.ext_iff'.2 (by have := a.idx.isLt; have := a'.idx.isLt; omega)
  rw [this, ha'] at ha
  exact absurd (congrArg (fun x : Open 2 => x.idx.val) ha) (by simp)

/-- The regular maps `pickReg i : Open 0 → Open 1` are not singular-bijective, so they have no
cofunctorial concordance. -/
theorem pickReg_not_isSingBij (i : Fin 2) : ¬ (pickReg i).IsSingBij := by
  intro h
  obtain ⟨a, ha, -⟩ := h ⟨⟨1, by omega⟩⟩ (by decide)
  have := congrArg (fun x : Coord 3 1 => x.idx.val) ha
  simp only [pickReg] at this
  omega

/-- `collapseOpen : Open 1 → Open 0` is (vacuously) singular-bijective; its cofunctorial
bordism `Open 0 ⇸ Open 1` is the birth of a singular point. -/
theorem collapseOpen_isSingBij : collapseOpen.IsSingBij := fun b hb => by
  have := (dim_eq_zero_iff b).1 hb
  have := b.idx.isLt
  simp only [Fin.val_one] at *
  omega

end Coord

/-! ### Over a base: bundle maps and concordances -/

namespace Bundle

open CategoryTheory OneTrussStr

universe u'

variable {B : Type u'} [PartialOrder B] {E E' : Type u'} [PartialOrder E] [PartialOrder E']
  {p : Bundle B E} {q : Bundle B E'}

/-- A base-preserving bundle map is a *cofunctorial map* if each fibre restriction is regular and
singular-bijective. -/
def Hom.IsCofMap (c : Hom q p) : Prop := ∀ x, (c.fib x).IsRegular ∧ (c.fib x).IsSingBij

/-- **Lifting along an arrow fibre.**  If `a ⊴ c b'` over `x ≤ y`, then `a ⊴ c b` for some `b`
over `x` with `b ⊴ b'`. -/
theorem Hom.exists_lift (c : Hom q p) (hc : c.IsCofMap) {x y : B} (hxy : x ≤ y)
    (a : {e : E // p.proj e = x}) (b' : {e : E' // q.proj e = y}) (h : a.1 ≤ c.toFun b'.1) :
    ∃ b : {e : E' // q.proj e = x}, b.1 ≤ b'.1 ∧ a.1 ≤ c.toFun b.1 := by
  have hR := p.arrow hxy
  have hQ := q.arrow hxy
  set z : {e : E // p.proj e = y} := c.fibreMap y b' with hzdef
  by_cases hf : ∃ f : {e : E // p.proj e = x}, (p.fibre x).dim f = 0 ∧ a ≤ f ∧ f.1 ≤ z.1
  · -- A singular `f ⊵ a` over `x` related to `z` is `c b₀` with `b₀ ⊴ b'`.
    obtain ⟨f, hf0, haf, hfz⟩ := hf
    obtain ⟨b₀, hb₀, -⟩ := (hc x).2 f hf0
    have hb₀0 : (q.fibre x).dim b₀ = 0 := (hc x).1.dim_eq_zero (hb₀ ▸ hf0)
    obtain ⟨b₁, hb₁0, hb₀₁⟩ := hQ.sing_exists b₀ hb₀0
    have hfb₁ : f.1 ≤ c.toFun b₁.1 := by
      have := c.toFun.monotone hb₀₁
      rw [← hb₀]
      exact this
    have hz : c.fibreMap y b₁ = z := hR.sing_unique f _ _ (hR.dim_eq_zero_of_rel hf0 hfb₁)
      (hR.dim_eq_zero_of_rel hf0 hfz) hfb₁ hfz hf0
    obtain ⟨_, -, hu⟩ := (hc y).2 z (hR.dim_eq_zero_of_rel hf0 hfz)
    have hb₁b' : b₁ = b' := (hu b₁ hz).trans (hu b' rfl).symm
    refine ⟨b₀, hb₁b' ▸ hb₀₁, ?_⟩
    have : a.1 ≤ f.1 := haf
    rw [← hb₀] at this
    exact this
  · -- Otherwise the column of `z` over `x` is `{a}`.
    push Not at hf
    have ha1 : (p.fibre x).dim a = 1 := dim_eq_one_of_ne_zero fun h0 => hf a h0 le_rfl h
    have hcol : ∀ w : {e // p.proj e = x}, w.1 ≤ z.1 → w = a := by
      intro w hw
      by_contra hne
      rcases (p.fibre x).fLT_or_fLT_of_ne (Ne.symm hne) with hlt | hlt
      · obtain ⟨d, hd, hdw⟩ := (p.fibre x).exists_fCov_of_fLT hlt
        have hdz : d.1 ≤ z.1 := by
          rcases eq_or_ne d w with rfl | hdw'
          · exact hw
          · exact hR.rel_of_fLT_of_fLT' h hw ((p.fibre x).fLT_of_fCov hd)
              ((p.fibre x).fLT_of_fLE_of_ne hdw hdw')
        exact hf d (dim_eq_zero_of_fAdj (Or.inl hd) ha1)
          (lt_of_fAdj_of_dim_eq_one (Or.inl hd) ha1).le hdz
      · obtain ⟨d, hd, hwd⟩ := (p.fibre x).exists_fCov_of_fLT' hlt
        have hdz : d.1 ≤ z.1 := by
          rcases eq_or_ne w d with rfl | hwd'
          · exact hw
          · exact hR.rel_of_fLT_of_fLT' hw h ((p.fibre x).fLT_of_fLE_of_ne hwd hwd')
              ((p.fibre x).fLT_of_fCov hd)
        exact hf d (dim_eq_zero_of_fAdj (Or.inr hd) ha1)
          (lt_of_fAdj_of_dim_eq_one (Or.inr hd) ha1).le hdz
    obtain ⟨b, hb⟩ := hQ.exists_rel_left b'
    refine ⟨b, hb, ?_⟩
    have := hcol (c.fibreMap x b) (c.toFun.monotone hb)
    rw [← this]
    exact le_rfl

/-- **The concordance of a cofunctorial bundle map**, as a natural transformation of
classifying functors `p ⟶ q` (contravariant in the map): components `Hom.cof (c.fib x)`. -/
noncomputable def Hom.cofTrans (c : Hom q p) (hc : c.IsCofMap) : p.toFunctor ⟶ q.toFunctor where
  app x := OneTrussStr.Hom.cof (c.fib x) (hc x).1 (hc x).2
  naturality x y f := by
    apply Bordism.ext
    funext a b'
    apply propext
    change (∃ a', a.1 ≤ a'.1 ∧ a' ≤ (c.fib y).toFun b') ↔
      ∃ b, a ≤ (c.fib x).toFun b ∧ b.1 ≤ b'.1
    constructor
    · rintro ⟨a', h1, h2⟩
      obtain ⟨b, hb, hab⟩ := c.exists_lift hc (leOfHom f) a b' (h1.trans h2)
      exact ⟨b, hab, hb⟩
    · rintro ⟨b, h1, h2⟩
      exact ⟨c.fibreMap y b', (show a.1 ≤ c.toFun b.1 from h1).trans (c.toFun.monotone h2),
        le_rfl⟩

lemma Hom.cofTrans_app_rel (c : Hom q p) (hc : c.IsCofMap) (x : B) (a : {e : E // p.proj e = x})
    (b : {e : E' // q.proj e = x}) :
    ((c.cofTrans hc).app x).rel a b ↔ a.1 ≤ c.toFun b.1 := Iff.rfl

lemma Hom.isCofMap_id : (Hom.id p).IsCofMap := fun x => by
  rw [fib_id]
  exact ⟨OneTrussStr.Hom.id_isRegular, OneTrussStr.Hom.id_isSingBij⟩

lemma Hom.IsCofMap.comp {E'' : Type u'} [PartialOrder E''] {r : Bundle B E''} {c : Hom r q}
    {d : Hom q p} (hc : c.IsCofMap) (hd : d.IsCofMap) : (c.comp d).IsCofMap := fun x => by
  rw [fib_comp]
  exact ⟨(hc x).1.comp (hd x).1, OneTrussStr.Hom.IsSingBij.comp (hd x).1 (hc x).2 (hd x).2⟩

/-- `cofTrans` of the identity is the identity concordance. -/
theorem Hom.cofTrans_id : (Hom.id p).cofTrans isCofMap_id = 𝟙 p.toFunctor := by
  ext x : 2
  apply Bordism.ext
  funext a b
  rfl

/-- **Contravariant functoriality over the base**: `cofTrans (c ≫ d) = cofTrans d ≫ cofTrans c`. -/
theorem Hom.cofTrans_comp {E'' : Type u'} [PartialOrder E''] {r : Bundle B E''} (c : Hom r q)
    (d : Hom q p) (hc : c.IsCofMap) (hd : d.IsCofMap) :
    (c.comp d).cofTrans (hc.comp hd) = d.cofTrans hd ≫ c.cofTrans hc := by
  ext x : 2
  apply Bordism.ext
  funext a b
  apply propext
  change a.1 ≤ d.toFun (c.toFun b.1) ↔
    ∃ m : {e : E' // q.proj e = x}, a.1 ≤ d.toFun m.1 ∧ m.1 ≤ c.toFun b.1
  exact ⟨fun h => ⟨c.fibreMap x b, h, le_rfl⟩, fun ⟨_, h₁, h₂⟩ => h₁.trans (d.toFun.monotone h₂)⟩

/-- The fibre maps of a natural transformation with injective singular functions. -/
noncomputable def transFib (α : p.toFunctor ⟶ q.toFunctor)
    (hα : ∀ x, Function.Injective (α.app x).sing) (x : B) :
    OneTrussStr.Hom (q.fibre x) (p.fibre x) :=
  ((α.app x).isCof_of_injective_sing (hα x)).hom

lemma transFib_rel (α : p.toFunctor ⟶ q.toFunctor) (hα : ∀ x, Function.Injective (α.app x).sing)
    (x : B) (a : {e : E // p.proj e = x}) (b : {e : E' // q.proj e = x}) :
    (α.app x).rel a b ↔ a ≤ (transFib α hα x).toFun b :=
  Bordism.IsCof.rel_iff _ a b

lemma transFib_congr (α : p.toFunctor ⟶ q.toFunctor) (hα : ∀ x, Function.Injective (α.app x).sing)
    {e : E'} {x : B} (h : q.proj e = x) :
    ((transFib α hα x).toFun ⟨e, h⟩).1 = ((transFib α hα (q.proj e)).toFun ⟨e, rfl⟩).1 := by
  subst h
  rfl

/-- **The bundle map of a concordance with injective singular functions.** -/
noncomputable def ofTrans (α : p.toFunctor ⟶ q.toFunctor)
    (hα : ∀ x, Function.Injective (α.app x).sing) : Hom q p where
  toFun := ⟨fun e => ((transFib α hα (q.proj e)).toFun ⟨e, rfl⟩).1, by
    intro e e' hee'
    have hxy : q.proj e ≤ q.proj e' := q.proj.monotone hee'
    have hnat := congrArg Bordism.rel (α.naturality (homOfLE hxy))
    have := (congrFun (congrFun hnat ((transFib α hα (q.proj e)).toFun ⟨e, rfl⟩)) ⟨e', rfl⟩).ge
    obtain ⟨a', h1, h2⟩ := this ⟨⟨e, rfl⟩, (transFib_rel α hα _ _ _).2 le_rfl, hee'⟩
    exact h1.trans ((transFib_rel α hα _ _ _).1 h2)⟩
  proj_toFun e := ((transFib α hα (q.proj e)).toFun ⟨e, rfl⟩).2
  frame_mono x a b h := by
    have e : ∀ c : {e : E' // q.proj e = x},
        (⟨((transFib α hα (q.proj c.1)).toFun ⟨c.1, rfl⟩).1,
          (((transFib α hα (q.proj c.1)).toFun ⟨c.1, rfl⟩).2).trans c.2⟩ :
          {e : E // p.proj e = x}) = (transFib α hα x).toFun c := fun c =>
      Subtype.ext (transFib_congr α hα c.2).symm
    simp only [OrderHom.coe_mk]
    rw [e a, e b]
    exact (transFib α hα x).frame_mono h

lemma fib_ofTrans (α : p.toFunctor ⟶ q.toFunctor) (hα : ∀ x, Function.Injective (α.app x).sing)
    (x : B) : (ofTrans α hα).fib x = transFib α hα x :=
  OneTrussStr.Hom.ext fun c => Subtype.ext <| by
    show ((transFib α hα (q.proj c.1)).toFun ⟨c.1, rfl⟩).1 = _
    exact (transFib_congr α hα c.2).symm

lemma ofTrans_isCofMap (α : p.toFunctor ⟶ q.toFunctor)
    (hα : ∀ x, Function.Injective (α.app x).sing) : (ofTrans α hα).IsCofMap := fun x => by
  rw [fib_ofTrans]
  exact ⟨Bordism.IsCof.hom_isRegular _, Bordism.IsCof.hom_isSingBij _⟩

/-- **Concordances versus bundle maps over a base.**  Base-preserving bundle maps `q → p` that
are fibrewise regular and singular-bijective correspond to the natural transformations
`p.toFunctor ⟶ q.toFunctor` (concordances `p ⇒ q`, `TrsConc₁.equivalence`) whose components have
injective singular functions. -/
lemma Hom.cofTrans_injective (c : Hom q p) (hc : c.IsCofMap) (x : B) :
    Function.Injective ((c.cofTrans hc).app x).sing :=
  (OneTrussStr.Hom.isCof_cof (c.fib x) (hc x).1 (hc x).2).injective_sing

/-- **Concordances versus bundle maps over a base.**  Base-preserving bundle maps `q → p` (DD
Def. 2.1.87 with `G = id`) that are fibrewise regular and singular-bijective correspond to the
natural transformations `p.toFunctor ⟶ q.toFunctor` whose components have injective singular
functions.  Natural transformations of classifying functors are the concordances `p ⇒ q` up to
invertible concordance (`TrsConc₁.equivalence`, `TrsConc.homEquiv`). -/
noncomputable def cofMapEquiv :
    {c : Hom q p // c.IsCofMap} ≃
      {α : p.toFunctor ⟶ q.toFunctor // ∀ x, Function.Injective (α.app x).sing} where
  toFun c := ⟨c.1.cofTrans c.2, c.1.cofTrans_injective c.2⟩
  invFun t := ⟨ofTrans t.1 t.2, ofTrans_isCofMap t.1 t.2⟩
  left_inv c := by
    refine Subtype.ext (Hom.ext fun e => ?_)
    have h := Bordism.IsCof.eq
      (G := (transFib (c.1.cofTrans c.2) (c.1.cofTrans_injective c.2) (q.proj e)).toFun)
      (G' := (c.1.fib (q.proj e)).toFun) fun a b =>
        (transFib_rel (c.1.cofTrans c.2) (c.1.cofTrans_injective c.2) _ a b).symm
    exact congrArg Subtype.val (congrFun h ⟨e, rfl⟩)
  right_inv t := by
    obtain ⟨t, ht⟩ := t
    apply Subtype.ext
    ext x : 2
    apply Bordism.ext
    funext a b
    apply propext
    change a ≤ ((ofTrans t ht).fib x).toFun b ↔ _
    rw [fib_ofTrans, transFib_rel t ht x a b]
    rfl

end Bundle

end FCT.Truss
