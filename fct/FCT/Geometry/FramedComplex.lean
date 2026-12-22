module

public import FCT.Geometry.FrameRestrict
public import Mathlib.Order.WellFounded

/-!
# Framed simplicial complexes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), §1.2.  A framing of a simplicial
complex (Def 1.2.7) is an ordering of the complex together with a compatible choice of embedded
frames on its ordered simplices (Obs 1.2.8, Def 1.2.9).  This file sets up:

* `OrdComplex V`: an **ordered simplicial complex** on the vertex type `V`, given by its ordered
  simplices `Fin (m + 1) → V`: injective, closed under faces, containing every vertex, with exactly
  one ordering of each simplex (`OrdComplex.ordered`).  A simplex whose vertices lie in a simplex
  `z` is a face of `z` (`OrdComplex.exists_face_of_range_subset`).
* `OrdComplex.IsMap`: order-preserving simplicial maps, sending each simplex through a degeneracy
  onto a simplex; the factorization is unique (`OrdComplex.factor_unique`).
* `Framing K n`: an **`n`-framing** of an ordered complex (Def 1.2.9), one embedded frame per
  simplex, compatible with restriction to faces (Constr 1.1.57).  The label of a vector of a
  simplex is the label of the `1`-simplex it spans (`Framing.label_eq_lab`, Term 1.2.11); a framing
  is determined by these labels (`Framing.ext_lab`).
* `Framing.IsMap`: **framed maps** (Def 1.2.16), framed on every simplex, and the category
  `FrComplex n` of `n`-framed simplicial complexes (Notn 1.2.17).
* `OrdComplex.nerve`: the nerve of a partial order, with the ordering of each chain.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u v w

open Finset

/-! ### Ordered simplicial complexes -/

/-- An **ordered simplicial complex** on the vertex type `V`: its ordered simplices
`x : Fin (m + 1) → V`, which are injective, closed under faces and contain every vertex, with
exactly one ordering of each simplex. -/
structure OrdComplex (V : Type u) where
  /-- The ordered `m`-simplices. -/
  IsSimplex : ∀ {m : ℕ}, (Fin (m + 1) → V) → Prop
  injective : ∀ {m : ℕ} {x : Fin (m + 1) → V}, IsSimplex x → Function.Injective x
  face : ∀ {m j : ℕ} {x : Fin (m + 1) → V}, IsSimplex x → ∀ f : Fin (j + 1) ↪o Fin (m + 1),
    IsSimplex (x ∘ f)
  vertex : ∀ v : V, IsSimplex (m := 0) fun _ => v
  ordered : ∀ {m : ℕ} {x y : Fin (m + 1) → V}, IsSimplex x → IsSimplex y →
    Set.range x = Set.range y → x = y

namespace OrdComplex

variable {V : Type u} {W : Type v} {X : Type w} (K : OrdComplex V)

lemma card_range {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) :
    Nat.card (Set.range x) = m + 1 := by
  rw [Nat.card_range_of_injective (K.injective hx), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Simplices with the same vertices have the same dimension. -/
lemma dim_eq {m l : ℕ} {x : Fin (m + 1) → V} {y : Fin (l + 1) → V} (hx : K.IsSimplex x)
    (hy : K.IsSimplex y) (h : Set.range x = Set.range y) : m = l := by
  have := K.card_range hx
  rw [h, K.card_range hy] at this
  omega

/-- **A simplex whose vertices lie in a simplex `z` is a face of `z`.** -/
theorem exists_face_of_range_subset {m p : ℕ} {x : Fin (m + 1) → V} {z : Fin (p + 1) → V}
    (hx : K.IsSimplex x) (hz : K.IsSimplex z) (h : Set.range x ⊆ Set.range z) :
    ∃ f : Fin (m + 1) ↪o Fin (p + 1), x = z ∘ f := by
  classical
  let S : Finset (Fin (p + 1)) := univ.filter fun i => z i ∈ Set.range x
  have himg : (S.image z : Set V) = Set.range x := by
    ext v
    simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv
      obtain ⟨i, hi⟩ := h hv
      exact ⟨i, hi ▸ hv, hi⟩
  have hcard : S.card = m + 1 := by
    have e : S.image z = univ.image x := coe_injective (by
      rw [himg, coe_image, coe_univ, Set.image_univ])
    have := congrArg Finset.card e
    rwa [card_image_of_injective _ (K.injective hz), card_image_of_injective _ (K.injective hx),
      card_univ, Fintype.card_fin] at this
  let f := S.orderEmbOfFin hcard
  refine ⟨f, K.ordered hx (K.face hz f) ?_⟩
  rw [← himg, Set.range_comp]
  simp only [f, Finset.range_orderEmbOfFin, coe_image]

/-- Two factorizations of a map through degeneracies onto simplices agree. -/
lemma factor_unique {m l : ℕ} {y y' : Fin (l + 1) → V} {s s' : Fin (m + 1) → Fin (l + 1)}
    (hy : K.IsSimplex y) (hy' : K.IsSimplex y') (hs : Function.Surjective s)
    (hs' : Function.Surjective s') (h : y ∘ s = y' ∘ s') : y = y' ∧ s = s' := by
  have hr : Set.range y = Set.range y' := by
    rw [← hs.range_comp, ← hs'.range_comp, h]
  obtain rfl := K.ordered hy hy' hr
  exact ⟨rfl, funext fun a => K.injective hy (congrFun h a)⟩

/-- The dimension of a factorization through a degeneracy onto a simplex is determined. -/
lemma factor_dim_eq {m l l' : ℕ} {y : Fin (l + 1) → V} {y' : Fin (l' + 1) → V}
    {s : Fin (m + 1) → Fin (l + 1)} {s' : Fin (m + 1) → Fin (l' + 1)}
    (hy : K.IsSimplex y) (hy' : K.IsSimplex y') (hs : Function.Surjective s)
    (hs' : Function.Surjective s') (h : y ∘ s = y' ∘ s') : l = l' :=
  K.dim_eq hy hy' (by rw [← hs.range_comp, ← hs'.range_comp, h])

/-- An **order-preserving simplicial map** of ordered complexes: each simplex is sent through a
degeneracy onto a simplex. -/
def IsMap (L : OrdComplex W) (g : V → W) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃x : Fin (m + 1) → V⦄, K.IsSimplex x → ∃ (l : ℕ) (y : Fin (l + 1) → W)
    (s : Fin (m + 1) →o Fin (l + 1)), L.IsSimplex y ∧ Function.Surjective s ∧ g ∘ x = y ∘ s

lemma isMap_id : K.IsMap K id := fun _ x hx =>
  ⟨_, x, OrderHom.id, hx, Function.surjective_id, rfl⟩

lemma IsMap.comp {L : OrdComplex W} {M : OrdComplex X} {g : V → W} {h : W → X}
    (hg : K.IsMap L g) (hh : L.IsMap M h) : K.IsMap M (h ∘ g) := by
  intro m x hx
  obtain ⟨l, y, s, hy, hs, e⟩ := hg hx
  obtain ⟨k, z, t, hz, ht, e'⟩ := hh hy
  refine ⟨k, z, t.comp s, hz, ht.comp hs, ?_⟩
  change h ∘ (g ∘ x) = (z ∘ t) ∘ s
  rw [e, ← e']
  rfl

/-- The **`1`-simplex spanned by a vector** `a → b` of a simplex. -/
def edge {m : ℕ} {a b : Fin (m + 1)} (h : a < b) : Fin 2 ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono ![a, b] fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h

lemma comp_edge {m : ℕ} (x : Fin (m + 1) → V) {a b : Fin (m + 1)} (h : a < b) :
    x ∘ edge h = ![x a, x b] := by
  funext i
  fin_cases i <;> rfl

lemma isSimplex_pair {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) {a b : Fin (m + 1)}
    (h : a < b) : K.IsSimplex ![x a, x b] :=
  comp_edge x h ▸ K.face hx (edge h)

lemma ne_of_isSimplex_pair {u w : V} (h : K.IsSimplex ![u, w]) : u ≠ w := fun e =>
  absurd (K.injective h (a₁ := 0) (a₂ := 1) (by simpa using e)) (by decide)

/-- In a simplex containing the ends of a `1`-simplex `u → w`, `u` comes before `w`. -/
lemma lt_of_isSimplex_pair {m : ℕ} {z : Fin (m + 1) → V} (hz : K.IsSimplex z) {i j : Fin (m + 1)}
    (he : K.IsSimplex ![z i, z j]) (hij : i ≠ j) : i < j := by
  by_contra hlt
  have hji : j < i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij)
  have e := K.ordered he (K.isSimplex_pair hz hji) (by
    ext v
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff]
    tauto)
  exact hij (K.injective hz (congrFun e 0))

/-- The **nerve** of a partial order: its ordered simplices are the strictly monotone maps
(DD's order complex, with the ordering of each chain). -/
def nerve (P : Type u) [PartialOrder P] : OrdComplex P where
  IsSimplex x := StrictMono x
  injective hx := hx.injective
  face hx f := hx.comp f.strictMono
  vertex _ := fun a b h => absurd h (by rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]; exact lt_irrefl _)
  ordered hx hy h := (hx.range_inj_of_wellFoundedLT hy).1 h

@[simp] lemma nerve_isSimplex {P : Type u} [PartialOrder P] {m : ℕ} (x : Fin (m + 1) → P) :
    (nerve P).IsSimplex x ↔ StrictMono x := Iff.rfl

end OrdComplex

/-! ### Framings -/

/-- An **`n`-framing** of an ordered simplicial complex: an `n`-embedded frame of each simplex,
compatible with restriction to faces. -/
structure Framing {V : Type u} (K : OrdComplex V) (n : ℕ) where
  /-- The frame of each simplex. -/
  fr : ∀ {m : ℕ} (x : Fin (m + 1) → V), K.IsSimplex x → EmbFrame n m
  restrict : ∀ {m j : ℕ} (x : Fin (m + 1) → V) (hx : K.IsSimplex x)
    (f : Fin (j + 1) ↪o Fin (m + 1)), fr (x ∘ f) (K.face hx f) = (fr x hx).restrict f

namespace Framing

variable {V : Type u} {W : Type v} {X : Type w} {K : OrdComplex V} {n : ℕ} (F : Framing K n)

lemma ext' {G : Framing K n}
    (h : ∀ {m : ℕ} (x : Fin (m + 1) → V) (hx : K.IsSimplex x), F.fr x hx = G.fr x hx) : F = G := by
  cases F; cases G
  congr
  funext m x hx
  exact h x hx

lemma fr_congr {m : ℕ} {x y : Fin (m + 1) → V} (hx : K.IsSimplex x) (e : x = y) :
    F.fr x hx = F.fr y (e ▸ hx) := by
  subst e; rfl

/-- The **frame label of a `1`-simplex** `u → w`. -/
def lab {u w : V} (h : K.IsSimplex ![u, w]) : Fin n := F.fr _ h 0

lemma lab_congr {u w u' w' : V} (h : K.IsSimplex ![u, w]) (hu : u = u') (hw : w = w') :
    F.lab h = F.lab (hu ▸ hw ▸ h) := by
  subst hu hw; rfl

/-- **The label of a vector of a simplex is the label of the `1`-simplex it spans.** -/
theorem label_eq_lab {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) {a b : Fin (m + 1)}
    (h : a < b) : (F.fr x hx).label h = F.lab (K.isSimplex_pair hx h) := by
  have e := F.restrict x hx (OrdComplex.edge h)
  rw [F.fr_congr _ (OrdComplex.comp_edge x h)] at e
  rw [lab, e, EmbFrame.restrict_apply]
  rfl

/-- **Labels compose by the minimum** along a simplex. -/
lemma lab_trans {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) {a b c : Fin (m + 1)}
    (hab : a < b) (hbc : b < c) : F.lab (K.isSimplex_pair hx (hab.trans hbc)) =
      min (F.lab (K.isSimplex_pair hx hab)) (F.lab (K.isSimplex_pair hx hbc)) := by
  rw [← F.label_eq_lab hx, ← F.label_eq_lab hx, ← F.label_eq_lab hx]
  exact EmbFrame.label_trans _ hab hbc

/-- **A framing is determined by its labels.** -/
theorem ext_lab {G : Framing K n}
    (h : ∀ ⦃u w : V⦄ (he : K.IsSimplex ![u, w]), F.lab he = G.lab he) : F = G :=
  F.ext' fun x hx => EmbFrame.ext_label fun _ _ hab => by rw [label_eq_lab, label_eq_lab, h]

/-! ### Framed maps -/

variable {L : OrdComplex W} {M : OrdComplex X}

/-- A **framed map** of framed simplicial complexes (Def 1.2.16): a simplicial map which, on every
simplex, is a framed map to the frame of its image simplex. -/
def IsMap (G : Framing L n) (g : V → W) : Prop :=
  K.IsMap L g ∧ ∀ ⦃m l : ℕ⦄ ⦃x : Fin (m + 1) → V⦄ (hx : K.IsSimplex x) ⦃y : Fin (l + 1) → W⦄
    (hy : L.IsSimplex y) (s : Fin (m + 1) →o Fin (l + 1)), Function.Surjective s →
    g ∘ x = y ∘ s → IsFramedMap (F.fr x hx) (G.fr y hy) s

lemma isMap_id : F.IsMap F id := by
  refine ⟨K.isMap_id, fun m l x hx y hy s hs e => ?_⟩
  obtain rfl := K.factor_dim_eq hx hy (s := id) Function.surjective_id hs e
  obtain ⟨rfl, e'⟩ := K.factor_unique hx hy (s := id) Function.surjective_id hs e
  have : s = OrderHom.id := OrderHom.ext _ _ e'.symm
  subst this
  exact IsFramedMap.id _

lemma IsMap.comp {G : Framing L n} {H : Framing M n} {g : V → W} {h : W → X} (hg : F.IsMap G g)
    (hh : G.IsMap H h) : F.IsMap H (h ∘ g) := by
  refine ⟨OrdComplex.IsMap.comp K hg.1 hh.1, fun m k x hx z hz t ht e => ?_⟩
  obtain ⟨l, y, s, hy, hs, e₁⟩ := hg.1 hx
  obtain ⟨k', z', t', hz', ht', e₂⟩ := hh.1 hy
  have e₃ : z' ∘ (t' ∘ s) = z ∘ t := by
    rw [← e, ← Function.comp_assoc, ← e₂, Function.comp_assoc, ← e₁]; rfl
  obtain rfl := M.factor_dim_eq hz' hz (ht'.comp hs) ht e₃
  obtain ⟨rfl, e₄⟩ := M.factor_unique hz' hz (ht'.comp hs) ht e₃
  have : t = t'.comp s := OrderHom.ext _ _ e₄.symm
  subst this
  exact (hg.2 hx hy s hs e₁).comp (hh.2 hy hz' t' ht' e₂)

end Framing

/-! ### The category of framed simplicial complexes -/

open CategoryTheory

/-- An **`n`-framed simplicial complex**. -/
structure FrComplex (n : ℕ) : Type (u + 1) where
  /-- The vertices. -/
  V : Type u
  /-- The ordered simplicial complex. -/
  K : OrdComplex V
  /-- The framing. -/
  F : Framing K n

/-- **The category of `n`-framed simplicial complexes** and framed maps (DD Notn 1.2.17). -/
instance (n : ℕ) : Category (FrComplex.{u} n) where
  Hom X Y := {g : X.V → Y.V // X.F.IsMap Y.F g}
  id X := ⟨id, X.F.isMap_id⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.comp _ g.2⟩

end FCT.Geometry
