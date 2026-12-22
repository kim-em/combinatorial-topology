module

public import FCT.Truss.SnocClassifier

/-!
# Lower embeddings of snoc towers

A **lower embedding** of bundles over a base map (`Bundle.HomOver.IsLowerEmb`) is a map of total
posets that reflects the order, has a lower set as range and keeps dimensions.  A lower embedding
of snoc towers over a base map `β` (`STower.IsLowerEmbOver`) is one at every level, starting from
an order embedding `β` of the bases onto a lower set.  These are the inclusions of the pieces of a
glued tower (Wei `MaximalBraces.OpenEmbedding`, together with the lower ranges of
`GluingTangles.glueTower_cover_atHeight`).  The top map of a lower embedding is again an order
embedding onto a lower set (`STower.IsLowerEmbOver.le_iff`, `isLowerSet_range`) and lies over `β`
(`proj_apply`).

Reconstruction from the snoc classifier is natural along lower embeddings of the base
(`LSTower.exists_isLowerEmbOver_totS`): the tower of `ι ⋙ L` embeds into the tower of `L`, over
`ι`, compatibly with the labels.

## Main declarations

* `Bundle.HomOver.IsLowerEmb`, `STower.IsLowerEmbOver`, `STower.IsLowerEmbOver.le_iff`,
  `isLowerSet_range`, `proj_apply`, `STower.IsLowerEmbOver.snoc`.
* `Bundle.ofLFunctorHomOver` with `isLowerEmb_ofLFunctorHomOver` and
  `ofLFunctorHomOver_label`.
* **`LSTower.exists_isLowerEmbOver_totS`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe w u

namespace Bundle

namespace HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- A **lower embedding** of bundles over a base map: the total map reflects the order, has a
lower set as range and keeps dimensions. -/
structure IsLowerEmb (c : HomOver p p' a) : Prop where
  le_of_le : ∀ s t, c.toFun s ≤ c.toFun t → s ≤ t
  isLowerSet : IsLowerSet (Set.range c.toFun)
  dim_eq : ∀ s, p'.dim (c.toFun s) = p.dim s

end HomOver

end Bundle

namespace STower

variable {B B' : PartOrd.{u}}

/-- **A lower embedding of snoc towers over a base map `β`**: `β` is an order embedding onto a
lower set, and every level is a lower embedding of bundles over the level below. -/
def IsLowerEmbOver : {n : ℕ} → {F F' : PartOrd.{u}} → STower B n F → STower B' n F' →
    (B →o B') → (F →o F') → Prop
  | 0, _, _, base, base, β, f =>
      f = β ∧ (∀ x y, β x ≤ β y → x ≤ y) ∧ IsLowerSet (Set.range β)
  | _ + 1, _, _, snoc T p, snoc T' p', β, f =>
      ∃ a, IsLowerEmbOver T T' β a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsLowerEmb

lemma IsLowerEmbOver.snoc {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower B n E}
    {T' : STower B' n E'} {β : B →o B'} {a : E →o E'} (ha : T.IsLowerEmbOver T' β a)
    {p : Bundle E F} {p' : Bundle E' F'} (c : Bundle.HomOver p p' a) (hc : c.IsLowerEmb) :
    (STower.snoc T p).IsLowerEmbOver (STower.snoc T' p') β c.toFun :=
  ⟨a, ha, c, rfl, hc⟩

/-- **The identity is a lower embedding.** -/
theorem IsLowerEmbOver.refl : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F),
    T.IsLowerEmbOver T OrderHom.id OrderHom.id
  | 0, _, base => ⟨rfl, fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩⟩
  | _ + 1, _, .snoc T p => ⟨OrderHom.id, IsLowerEmbOver.refl T, Bundle.HomOver.id p, rfl,
      ⟨fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩, fun _ => rfl⟩⟩

/-- **The top map of a lower embedding is an order embedding.** -/
theorem IsLowerEmbOver.le_iff {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B' n F'} {β : B →o B'} {f : F →o F'} (hf : T.IsLowerEmbOver T' β f) (x y : F) :
    f x ≤ f y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => f.monotone h⟩
  induction T generalizing F' with
  | base =>
    cases T'
    obtain ⟨rfl, hβ, -⟩ := hf
    exact hβ x y h
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, -, c, rfl, hc⟩ := hf
    exact hc.le_of_le x y h

/-- **The top map of a lower embedding has a lower set as range.** -/
theorem IsLowerEmbOver.isLowerSet_range {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B' n F'} {β : B →o B'} {f : F →o F'} (hf : T.IsLowerEmbOver T' β f) :
    IsLowerSet (Set.range f) := by
  cases T with
  | base =>
    cases T'
    obtain ⟨rfl, -, hβ⟩ := hf
    exact hβ
  | snoc T p =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, -, c, rfl, hc⟩ := hf
    exact hc.isLowerSet

/-- **Lower embeddings lie over the base map.** -/
theorem IsLowerEmbOver.proj_apply {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B' n F'} {β : B →o B'} {f : F →o F'} (hf : T.IsLowerEmbOver T' β f) (x : F) :
    T'.proj (f x) = β (T.proj x) := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain ⟨rfl, -, -⟩ := hf
    rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, -⟩ := hf
    change T'.proj (p'.proj (c.toFun x)) = β (T.proj (p.proj x))
    rw [c.proj_toFun, ih ha]

end STower

/-! ### Naturality of reconstruction along lower embeddings of the base -/

namespace Bundle

variable {X X' : Type u} [PartialOrder X] [PartialOrder X'] {C : Type*} [Category C]

/-- The map of total posets of `g ⋙ M` into those of `M`, over `g`. -/
def ofLFunctorHomOver (g : X' →o X) (M : X ⥤ LTBord.{u} C) :
    HomOver (ofLFunctor (g.monotone.functor ⋙ M)) (ofLFunctor M) g where
  toFun := ⟨fun e => ⟨g e.base, e.pt⟩, fun _ _ ⟨h, r⟩ => ⟨g.monotone h, r⟩⟩
  proj_toFun _ := rfl
  frame_mono := by
    intro x s t h
    obtain ⟨⟨e, a⟩, hs⟩ := s
    obtain ⟨⟨e', b⟩, ht⟩ := t
    change e = x at hs
    change e' = x at ht
    subst hs ht
    exact h

lemma isLowerEmb_ofLFunctorHomOver (g : X' →o X) (hg : ∀ a b, g a ≤ g b → a ≤ b)
    (hl : IsLowerSet (Set.range g)) (M : X ⥤ LTBord.{u} C) :
    (ofLFunctorHomOver g M).IsLowerEmb where
  le_of_le := by
    rintro ⟨e, a⟩ ⟨e', b⟩ ⟨h, r⟩
    exact ⟨hg e e' h, r⟩
  isLowerSet := by
    intro s s' hs hmem
    obtain ⟨⟨e, a⟩, he⟩ := hmem
    rw [← he] at hs
    obtain ⟨d', t'⟩ := s'
    obtain ⟨e', he'⟩ := hl hs.1 ⟨e, rfl⟩
    change g e' = d' at he'
    subst he'
    exact ⟨⟨e', t'⟩, rfl⟩
  dim_eq := by
    rintro ⟨e, a⟩
    rfl

lemma ofLFunctorHomOver_label (g : X' →o X) (M : X ⥤ LTBord.{u} C) :
    (ofLFunctorHomOver g M).toFun.monotone.functor ⋙ ofLFunctorLabel M =
      ofLFunctorLabel (g.monotone.functor ⋙ M) :=
  rfl

end Bundle

namespace STower

variable {B B' : PartOrd.{u}} {C : Type*} [Category C]

/-- **Adding the bundles of `f ⋙ M` and of `M` on top of a lower embedding `f`** gives a lower
embedding, compatible with the labels. -/
lemma exists_snoc_ofLFunctor {n : ℕ} {E E' : PartOrd.{u}} {T' : STower B' n E'} {T : STower B n E}
    {ι : B' →o B} {f : E' →o E} (hf : T'.IsLowerEmbOver T ι f)
    (hcart : ∀ v, T.proj v ∈ Set.range ι → v ∈ Set.range f) (M : E ⥤ LTBord.{u} C)
    (M' : E' ⥤ LTBord.{u} C) (hM : f.monotone.functor ⋙ M = M') :
    ∃ f' : PartOrd.of (Bundle.Total (M' ⋙ LTBord.forget)) →o
        PartOrd.of (Bundle.Total (M ⋙ LTBord.forget)),
      (snoc T' (Bundle.ofLFunctor M')).IsLowerEmbOver (snoc T (Bundle.ofLFunctor M)) ι f' ∧
        f'.monotone.functor ⋙ Bundle.ofLFunctorLabel M = Bundle.ofLFunctorLabel M' ∧
        ∀ w, (snoc T (Bundle.ofLFunctor M)).proj w ∈ Set.range ι → w ∈ Set.range f' := by
  subst hM
  refine ⟨_, hf.snoc _ (Bundle.isLowerEmb_ofLFunctorHomOver f (fun a b => (hf.le_iff a b).1)
    hf.isLowerSet_range M), Bundle.ofLFunctorHomOver_label f M, ?_⟩
  rintro ⟨v, pt⟩ hv
  obtain ⟨v', rfl⟩ := hcart v hv
  exact ⟨⟨v', pt⟩, rfl⟩

end STower

namespace LSTower

variable {B B' : PartOrd.{0}}

/-- **Reconstruction is natural along lower embeddings of the base**: for an order embedding
`ι` onto a lower set, the tower of `ι ⋙ L` is a lower embedding into the tower of `L` over `ι`,
compatibly with the labels, and every cell over the range of `ι` is in its range. -/
theorem exists_isLowerEmbOver_totS {C : Type w} [Category.{w} C] (ι : B' →o B)
    (hι : ∀ a b, ι a ≤ ι b → a ≤ b) (hl : IsLowerSet (Set.range ι)) :
    ∀ (n : ℕ) (L : B ⥤ ZIter' n C), ∃ f : (totS n (ι.monotone.functor ⋙ L)).top →o (totS n L).top,
      (totS n (ι.monotone.functor ⋙ L)).tower.IsLowerEmbOver (totS n L).tower ι f ∧
        f.monotone.functor ⋙ (totS n L).label = (totS n (ι.monotone.functor ⋙ L)).label ∧
        ∀ w, (totS n L).tower.proj w ∈ Set.range ι → w ∈ Set.range f
  | 0, _ => ⟨ι, ⟨rfl, hι, hl⟩, rfl, fun _ h => h⟩
  | n + 1, L => by
    obtain ⟨f, hf, hfl, hcart⟩ := exists_isLowerEmbOver_totS (C := Zig C) ι hι hl n L
    let M := (totS (C := Zig C) n L).label ⋙ Zig.incl
    have hM : f.monotone.functor ⋙ M =
        (totS (C := Zig C) n (ι.monotone.functor ⋙ L)).label ⋙ Zig.incl := by
      rw [← hfl]; rfl
    exact STower.exists_snoc_ofLFunctor hf hcart M _ hM

end LSTower

end FCT.Truss
