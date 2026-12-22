module

public import FCT.Tangle.GlueCover
public import FCT.Tangle.ZigCut
public import FCT.Tangle.Recognition

/-!
# Slabs and binary reassembly (Wei's thesis Def 4.5, Def 4.11, Prop 4.9)

**Binary reassembly** (`LSTower.reassembly`, Wei Prop 4.9, TT `OrderedBracePasting.reassembly`): every
fibrewise-open labelled snoc tower over a point, with any category of labels, is derived from its
leaves by binary gluing alone (`LSTower.Pasted`).  The leaves (`LSTower.LeafOf`, Wei `LeafOf`)
are the principal braces at maximal cells: towers with a labelled lower embedding whose range is
the set of cells below a maximal cell.  They are the rectangular unions with one centre
(`LSTower.IsRectUnion`, Wei Def 4.11).  The gluing is the snoc-form `LSTower.glueS`.

The proof follows the ordered cut tree of Wei (TT `OrderedSlabs`, `OrderedSlabCuts`,
`OrderedSlabTree`, `OrderedBracePasting`; statements only), read on classifiers.  Its invariant is
an appended classifier `appendCl S F` over a fibrewise-open lower tower `S` whose top total poset
has a greatest element `b`, together with a lower embedding into the original tower that keeps
maximal cells (`LSTower.MaxEmb`).
* **Slabs** (`LSTower.pasted_of_slabs`, Wei Def 4.5, `apexPrefix`): by `Zig.exists_concatFunctor_eq`,
  `F` is the concatenation of the family with one singular height over `b` and the rest, so
  `appendCl S F` is a gluing `glueS`.  Both pieces keep maximal cells
  (`LSTower.exists_glueLeft_isMax`, `exists_glueRight_isMax`), because the maximal cells of a piece
  lie over singular cells of the fibre over `b` (`LSTower.eq_sing_of_isMax`).
* **Next level** (Wei `compile_principal`): a slab has a greatest cell at the seam level
  (`LSTower.exists_isTop_clTotal`), and its upper levels are again an appended classifier, on
  the nose (`LSTower.exists_appendCl_eq`).  At the top level a slab has a greatest cell, so it is
  a leaf (`LSTower.leafOf_of_isTop`).

Lower embeddings compose (`LSTower.LowerEmb.comp`), and labelled isomorphisms are lower
embeddings (`LSTower.LowerEmb.ofIsIso`).  Wei's derivations are equalities of strict coordinate
towers; natively `Pasted` is closed under labelled isomorphism and the reading of heights.

## Main declarations

* `Bundle.HomOver.IsLowerEmb.comp`, `STower.IsLowerEmbOver.trans`,
  `STower.IsCoarsening.isLowerEmbOver`, `LSTower.LowerEmb.comp`, `LowerEmb.ofIsIso`.
* `LSTower.exists_appendCl_eq`, `STower.exists_le_proj_eq`.
* `LSTower.exists_isTop_clTotal`, `LSTower.eq_sing_of_isMax`, `exists_lowerEmb_append'`,
  `exists_glueLeft_isMax`, `exists_glueRight_isMax`.
* `LSTower.Pasted`, `LeafOf`, `MaxEmb`, `IsRectUnion`, `leafOf_iff_isRectUnion`.
* `LSTower.pasted_of_slabs`, `pasted_appendCl`, **`LSTower.reassembly`**, `reassembly_point`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Set

universe u w

/-! ### Lower embeddings compose, and isomorphisms are lower embeddings -/

namespace Bundle.HomOver

variable {E E' E'' F F' F'' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder E'']
  [PartialOrder F] [PartialOrder F'] [PartialOrder F''] {p : Bundle E F} {p' : Bundle E' F'}
  {p'' : Bundle E'' F''} {a : E →o E'} {a' : E' →o E''}

lemma IsLowerEmb.comp {c : HomOver p p' a} {c' : HomOver p' p'' a'} (hc : c.IsLowerEmb)
    (hc' : c'.IsLowerEmb) : (c.comp c').IsLowerEmb where
  le_of_le s t h := hc.le_of_le s t (hc'.le_of_le _ _ h)
  isLowerSet := by
    rintro _ y hy ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hc'.isLowerSet hy ⟨_, rfl⟩
    obtain ⟨w, rfl⟩ := hc.isLowerSet (hc'.le_of_le _ _ hy) ⟨_, rfl⟩
    exact ⟨w, rfl⟩
  dim_eq s := (hc'.dim_eq _).trans (hc.dim_eq s)

/-- A bundle map with an inverse bundle map, both coarsenings, is a lower embedding. -/
lemma isLowerEmb_of_inverse {b : E' →o E} {c : HomOver p p' a} {d : HomOver p' p b} (hc : c.IsCoarsening)
    (hd : d.IsCoarsening) (hdc : ∀ s, d.toFun (c.toFun s) = s)
    (hcd : ∀ t, c.toFun (d.toFun t) = t) : c.IsLowerEmb where
  le_of_le s t h := by rw [← hdc s, ← hdc t]; exact d.toFun.monotone h
  isLowerSet _ _ _ _ := ⟨d.toFun _, hcd _⟩
  dim_eq s := by
    have reg : ∀ {E F E' F' : Type u} [PartialOrder E] [PartialOrder F] [PartialOrder E']
        [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}
        {c : HomOver p p' a}, c.IsCoarsening → ∀ s, p.dim s = 1 → p'.dim (c.toFun s) = 1 :=
      fun {E F E' F' _ _ _ _ p p' a c} hc s h => by
        have := (hc (p.proj s)).1 ⟨s, rfl⟩ h
        rw [← Bundle.dim_val] at this
        exact this
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim s) with h | h
    · rw [h]
      rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim (c.toFun s)) with h' | h'
      · exact h'
      · have := reg hd _ h'
        rw [hdc] at this
        rw [h] at this
        exact absurd this (by decide)
    · rw [h]; exact reg hc s h

end Bundle.HomOver

namespace STower

variable {B B' B'' : PartOrd.{u}}

lemma isLowerSet_range_comp {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z] {f : X →o Y}
    {g : Y →o Z} (hg : ∀ x y, g x ≤ g y → x ≤ y) (hf : IsLowerSet (range f))
    (hg' : IsLowerSet (range g)) : IsLowerSet (range (g.comp f)) := by
  rintro _ y hy ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := hg' hy ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hf (hg _ _ hy) ⟨_, rfl⟩
  exact ⟨w, rfl⟩

/-- **Lower embeddings compose.** -/
theorem IsLowerEmbOver.trans : ∀ {n : ℕ} {F F' F'' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B' n F'} {T'' : STower B'' n F''} {β : B →o B'} {β' : B' →o B''} {f : F →o F'}
    {f' : F' →o F''}, T.IsLowerEmbOver T' β f → T'.IsLowerEmbOver T'' β' f' →
    T.IsLowerEmbOver T'' (β'.comp β) (f'.comp f)
  | 0, _, _, _, .base, .base, .base, _, _, _, _, h, h' => by
    obtain ⟨rfl, h₁, h₂⟩ := h
    obtain ⟨rfl, h₁', h₂'⟩ := h'
    exact ⟨rfl, fun x y h => h₁ x y (h₁' _ _ h), isLowerSet_range_comp h₁' h₂ h₂'⟩
  | _ + 1, _, _, _, .snoc _ _, .snoc _ _, .snoc _ _, _, _, _, _, h, h' => by
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    obtain ⟨a', ha', c', rfl, hc'⟩ := h'
    exact ⟨a'.comp a, ha.trans ha', c.comp c', rfl, hc.comp hc'⟩

/-- **Mutually inverse coarsenings are lower embeddings.** -/
theorem IsCoarsening.isLowerEmbOver : ∀ {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} {g : F' →o F}, T.IsCoarsening T' f →
    T'.IsCoarsening T g → (∀ x, g (f x) = x) → (∀ y, f (g y) = y) →
    T.IsLowerEmbOver T' OrderHom.id f
  | 0, _, _, .base, .base, _, _, hf, _, _, _ => by
    obtain rfl : _ = OrderHom.id := hf
    exact ⟨rfl, fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩⟩
  | _ + 1, _, _, .snoc T p, .snoc T' p', _, _, hf, hg, hgf, hfg => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨a', ha', d, rfl, hd⟩ := hg
    have hinv : ∀ x, a' (a x) = x := fun x => by
      obtain ⟨e, rfl⟩ := p.proj_surjective x
      rw [← c.proj_toFun, ← d.proj_toFun, hgf]
    have hinv' : ∀ y, a (a' y) = y := fun y => by
      obtain ⟨e, rfl⟩ := p'.proj_surjective y
      rw [← d.proj_toFun, ← c.proj_toFun, hfg]
    exact ⟨a, IsCoarsening.isLowerEmbOver ha ha' hinv hinv', c, rfl,
      Bundle.HomOver.isLowerEmb_of_inverse hc hd hgf hfg⟩

end STower

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {C : Type*} [Category C]

/-- **Lower embeddings compose.** -/
def LowerEmb.comp {A A' A'' : LSTower B n C} (q : LowerEmb A A') (q' : LowerEmb A' A'') :
    LowerEmb A A'' where
  toFun := q'.toFun.comp q.toFun
  isLowerEmb := q.isLowerEmb.trans q'.isLowerEmb
  label := by rw [← q.label, ← q'.label]; rfl

/-- The identity lower embedding. -/
def LowerEmb.id (A : LSTower B n C) : LowerEmb A A :=
  ⟨OrderHom.id, STower.IsLowerEmbOver.refl _, rfl⟩

/-- **An isomorphism is a lower embedding.** -/
def LowerEmb.ofIsIso {A A' : LSTower B n C} {c : Coarsening A A'} (hc : c.IsIso) : LowerEmb A A' where
  toFun := c.toFun
  isLowerEmb := by
    obtain ⟨d, hcd, hdc⟩ := hc
    exact c.isCoarsening.isLowerEmbOver d.isCoarsening
      (fun x => DFunLike.congr_fun (congrArg Coarsening.toFun hcd) x)
      (fun y => DFunLike.congr_fun (congrArg Coarsening.toFun hdc) y)
  label := c.label

lemma LowerEmb.surjective_ofIsIso {A A' : LSTower B n C} {c : Coarsening A A'} (hc : c.IsIso) :
    Function.Surjective (LowerEmb.ofIsIso hc).toFun := by
  obtain ⟨d, -, hdc⟩ := hc
  exact fun y => ⟨d.toFun y, DFunLike.congr_fun (congrArg Coarsening.toFun hdc) y⟩

/-! ### Reading the bottom bundle of a reconstruction as an appended classifier -/

/-- **The bottom layer of a reconstruction is an appended classifier**: the reconstruction of
`L : X ⥤ ZIter' (j + 1) C` above `S` is, on the nose, the classifier `L` (read in
`Zig (ZIter' j C)`) appended to `S`. -/
theorem exists_appendCl_eq {d : ℕ} {X : PartOrd.{0}} (S : STower B d X) :
    ∀ (j : ℕ) {C : Type*} [Category C] (L : X ⥤ ZIter' (j + 1) C),
      ∃ G : X ⥤ Zig (ZIter' j C), (⟨_, S.append (totS (j + 1) L).tower, (totS (j + 1) L).label⟩ :
        LSTower B (d + (j + 1)) C) = castHeight (by omega) (appendCl S G)
  | 0, _, _, L => ⟨L, rfl⟩
  | j + 1, C, _, L => by
    obtain ⟨G, hG⟩ := exists_appendCl_eq S j (C := Zig C) L
    refine ⟨G, ?_⟩
    have := congrArg unLast hG
    rw [← castHeight_unLast] at this
    exact this

end LSTower

/-! ### Lifting along the projection of a tower -/

namespace STower

variable {B : PartOrd.{u}}

/-- **Cells lift along arrows of the base**: above `x` and over any `y ≥ proj x` there is a cell
above `x`. -/
theorem exists_le_proj_eq : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) {y : B},
    T.proj x ≤ y → ∃ x', x ≤ x' ∧ T.proj x' = y
  | 0, _, .base, x, y, h => ⟨y, h, rfl⟩
  | _ + 1, _, .snoc T p, x, y, h => by
    obtain ⟨z, hz, rfl⟩ := exists_le_proj_eq T (p.proj x) h
    obtain ⟨⟨x', hx'⟩, hxx'⟩ := (p.arrow hz).exists_rel_right ⟨x, rfl⟩
    exact ⟨x', hxx', by change T.proj (p.proj x') = _; rw [hx']⟩

end STower

/-! ### Greatest and maximal cells of the bundle of a family of zigzags -/

namespace LSTower

open Coord

variable {E : PartOrd.{0}} {D : Type*} [Category D]

lemma Open.exists_le_sing {k : ℕ} (hk : 1 ≤ k) (c : Open k) : ∃ j : Fin k, c ≤ Open.sing j := by
  have hc := c.idx.isLt
  by_cases hodd : c.idx.val % 2 = 1
  · refine ⟨⟨c.idx.val / 2, by omega⟩, le_of_eq (Open.ext_iff'.2 ?_)⟩
    simp only [Open.sing_val]; omega
  · by_cases hlt : c.idx.val / 2 < k
    · refine ⟨⟨c.idx.val / 2, hlt⟩, Open.le_iff.2 ?_⟩
      simp only [Open.sing_val]; omega
    · refine ⟨⟨k - 1, by omega⟩, Open.le_iff.2 ?_⟩
      simp only [Open.sing_val]; omega

lemma clTotal_le_iff (F : E ⥤ Zig D) {e e' : E} (c : Open (F.obj e).len) (d : Open (F.obj e').len) :
    (Bundle.Total.mk e c : clTotal F) ≤ Bundle.Total.mk e' d ↔
      ∃ h : e ≤ e', (Zig.Hom.bord (F.map (homOfLE h))).rel c d := Iff.rfl

lemma clTotal_mk_le_mk (F : E ⥤ Zig D) {e : E} {c d : Open (F.obj e).len} :
    (Bundle.Total.mk e c : clTotal F) ≤ Bundle.Total.mk e d ↔ c ≤ d :=
  ⟨fun ⟨h, r⟩ => (Bundle.map_rel_refl ((F ⋙ Zig.incl) ⋙ LTBord.forget) e h c d).1 r,
    fun r => ⟨le_rfl, (Bundle.map_rel_refl ((F ⋙ Zig.incl) ⋙ LTBord.forget) e le_rfl c d).2 r⟩⟩

/-- **A family of zigzags with at most one singular height over a greatest element has a greatest
cell.** -/
theorem exists_isTop_clTotal (F : E ⥤ Zig D) {b : E} (hb : ∀ e, e ≤ b)
    (hlen : (F.obj b).len ≤ 1) : ∃ t : clTotal F, ∀ x, x ≤ t := by
  rcases Nat.lt_or_ge (F.obj b).len 1 with h0 | h1
  · refine ⟨⟨b, Open.reg 0⟩, fun ⟨e, c⟩ => ⟨hb e, ?_⟩⟩
    obtain ⟨d, hd⟩ := (Zig.Hom.bord (F.map (homOfLE (hb e)))).isBordism.exists_rel_right c
    obtain rfl : d = Open.reg 0 := Open.ext_iff'.2 (by
      have := d.idx.isLt; change d.idx.val = 2 * 0; omega)
    exact hd
  · refine ⟨⟨b, Open.sing ⟨0, by omega⟩⟩, fun ⟨e, c⟩ => ⟨hb e, ?_⟩⟩
    refine (Zig.Hom.rel_iff (F.map (homOfLE (hb e))) c (Open.sing ⟨0, by omega⟩)).2 ?_
    have hg : ∀ j, extMap (Zig.Hom.fs (F.map (homOfLE (hb e)))) j = 0 := fun j => by
      unfold extMap; split_ifs
      · have := (Zig.Hom.fs (F.map (homOfLE (hb e))) ⟨j, ‹_›⟩).isLt; omega
      · rfl
    change lo _ c.idx.val ≤ (Open.sing _).idx.val ∧ (Open.sing _).idx.val ≤ hi _ c.idx.val
    simp only [lo, hi, hg, Open.sing_val]
    split_ifs <;> omega

/-- The maximal cells of the bundle of a family over a greatest element `b` lie over `b`, and are
singular when `F b` has a singular height. -/
theorem eq_sing_of_isMax (F : E ⥤ Zig D) {b : E} (hb : ∀ e, e ≤ b) (hlen : 1 ≤ (F.obj b).len)
    {u : clTotal F} (hu : ∀ u', u ≤ u' → u = u') :
    ∃ (h : u.base = b) (j : Fin (F.obj b).len), (h ▸ u.pt : Open (F.obj b).len) = Open.sing j := by
  obtain ⟨e, c⟩ := u
  obtain ⟨d, hd⟩ := (Zig.Hom.bord (F.map (homOfLE (hb e)))).isBordism.exists_rel_right c
  have := hu ⟨b, d⟩ ⟨hb e, hd⟩
  obtain rfl : e = b := congrArg Bundle.Total.base this
  obtain ⟨j, hj⟩ := Open.exists_le_sing hlen c
  have := hu ⟨e, Open.sing j⟩ ((clTotal_mk_le_mk F).2 hj)
  exact ⟨rfl, j, eq_of_heq (Bundle.Total.mk.inj this).2⟩

/-! ### The pieces of a cut keep maximal cells -/

variable {B : PartOrd.{0}} {k j : ℕ} {C : Type w} [Category.{w} C]

/-- `exists_lowerEmb_append`, with the projection to the seam level. -/
theorem exists_lowerEmb_append' (S : STower B k E) {X Z : PartOrd.{0}} {pX : Bundle E X}
    {pZ : Bundle E Z} (c : Bundle.HomOver pX pZ OrderHom.id) (hc : c.IsLowerEmb)
    (L : Z ⥤ ZIter' j C) (L' : X ⥤ ZIter' j C) (hL : c.toFun.monotone.functor ⋙ L = L') :
    ∃ q : LowerEmb (⟨_, (S.snoc pX).append (totS j L').tower, (totS j L').label⟩ :
        LSTower B (k + 1 + j) C) ⟨_, (S.snoc pZ).append (totS j L).tower, (totS j L).label⟩,
      (∀ w, (totS j L).tower.proj w ∈ range c.toFun → w ∈ range q.toFun) ∧
      ∀ x, (totS j L).tower.proj (q.toFun x) = c.toFun ((totS j L').tower.proj x) := by
  subst hL
  obtain ⟨f, hf, hfl, hcart⟩ :=
    exists_isLowerEmbOver_totS c.toFun (fun a b => hc.le_of_le a b) hc.isLowerSet j L
  exact ⟨⟨f, ((STower.IsLowerEmbOver.refl S).snoc c hc).append hf, hfl⟩, hcart, hf.proj_apply⟩

lemma proj_eq_of_isMax {P : PartOrd.{0}} {n : ℕ} {Y : PartOrd.{0}} (U : STower P n Y) {x : Y}
    (hx : IsMax x) {u' : P} (h : U.proj x ≤ u') : U.proj x = u' := by
  obtain ⟨x', hxx', rfl⟩ := STower.exists_le_proj_eq U x h
  rw [le_antisymm hxx' (hx hxx')]

variable (S : STower B k E) (F G : E ⥤ Zig (ZIter' j C)) (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd)
  {b : E} (hb : ∀ e, e ≤ b)
include hb

/-- **The left piece of a cut keeps maximal cells**, when both pieces have a singular height over
the greatest element. -/
theorem exists_glueLeft_isMax (h1 : 1 ≤ (F.obj b).len) :
    ∃ q : LowerEmb (appendCl S F) (glueS S F G agree), ∀ x, IsMax x → IsMax (q.toFun x) := by
  obtain ⟨q, hcart, hproj⟩ := exists_lowerEmb_append' (X := clTotal F)
    (Z := clTotal (Zig.concatFunctor F G agree)) S _
    (Bundle.isLowerEmb_concatLeftHom F G agree) _ _ (Bundle.concatLeftHom_label F G agree)
  refine ⟨q, fun x hx z hz => ?_⟩
  have hu := fun u' => proj_eq_of_isMax (totS (B := clTotal F) j
    (Bundle.ofLFunctorLabel (F ⋙ Zig.incl))).tower hx (u' := u')
  have hpz := (totS (B := clTotal (Zig.concatFunctor F G agree)) j
    (Bundle.ofLFunctorLabel (Zig.concatFunctor F G agree ⋙ Zig.incl))).tower.proj.monotone hz
  replace hpz := (le_of_eq (hproj x).symm).trans hpz
  revert hpz hu
  generalize (totS (B := clTotal F) j (Bundle.ofLFunctorLabel (F ⋙ Zig.incl))).tower.proj x = u
  intro hu hpz
  obtain ⟨hbase, j₀, hj₀⟩ := eq_sing_of_isMax F hb h1 hu
  obtain ⟨e, c⟩ := u
  obtain rfl : e = b := hbase
  obtain rfl : c = Open.sing j₀ := hj₀
  have hmem : (totS (B := clTotal (Zig.concatFunctor F G agree)) j
      (Bundle.ofLFunctorLabel (Zig.concatFunctor F G agree ⋙ Zig.incl))).tower.proj z ∈
      range (Bundle.concatLeftHom F G agree).toFun := by
    revert hpz
    generalize (totS (B := clTotal (Zig.concatFunctor F G agree)) j
      (Bundle.ofLFunctorLabel (Zig.concatFunctor F G agree ⋙ Zig.incl))).tower.proj z = w
    obtain ⟨e', d⟩ := w
    rintro hw
    obtain rfl : e = e' := (le_antisymm (hb e') hw.1).symm
    have hd := (clTotal_mk_le_mk _).1 hw
    have : d = Zig.leftIncl _ _ (Open.sing j₀) := by
      have hs : Zig.leftIncl (F.obj e).len (G.obj e).len (Open.sing j₀) = Open.sing ⟨j₀.val, by omega⟩ :=
        Open.ext_iff'.2 rfl
      rw [hs] at hd ⊢
      exact Open.eq_of_sing_le hd
    exact ⟨⟨e, Open.sing j₀⟩, by rw [this]; rfl⟩
  obtain ⟨y, rfl⟩ := hcart z hmem
  exact (q.le_iff _ _).2 (hx ((q.le_iff _ _).1 hz))

/-- **The right piece of a cut keeps maximal cells**, when both pieces have a singular height over
the greatest element. -/
theorem exists_glueRight_isMax (h1 : 1 ≤ (G.obj b).len) :
    ∃ q : LowerEmb (appendCl S G) (glueS S F G agree), ∀ x, IsMax x → IsMax (q.toFun x) := by
  obtain ⟨q, hcart, hproj⟩ := exists_lowerEmb_append' (X := clTotal G)
    (Z := clTotal (Zig.concatFunctor F G agree)) S _
    (Bundle.isLowerEmb_concatRightHom F G agree) _ _ (Bundle.concatRightHom_label F G agree)
  refine ⟨q, fun x hx z hz => ?_⟩
  have hu := fun u' => proj_eq_of_isMax (totS (B := clTotal G) j
    (Bundle.ofLFunctorLabel (G ⋙ Zig.incl))).tower hx (u' := u')
  have hpz := (totS (B := clTotal (Zig.concatFunctor F G agree)) j
    (Bundle.ofLFunctorLabel (Zig.concatFunctor F G agree ⋙ Zig.incl))).tower.proj.monotone hz
  replace hpz := (le_of_eq (hproj x).symm).trans hpz
  revert hpz hu
  generalize (totS (B := clTotal G) j (Bundle.ofLFunctorLabel (G ⋙ Zig.incl))).tower.proj x = u
  intro hu hpz
  obtain ⟨hbase, j₀, hj₀⟩ := eq_sing_of_isMax G hb h1 hu
  obtain ⟨e, c⟩ := u
  obtain rfl : e = b := hbase
  obtain rfl : c = Open.sing j₀ := hj₀
  have hmem : (totS (B := clTotal (Zig.concatFunctor F G agree)) j
      (Bundle.ofLFunctorLabel (Zig.concatFunctor F G agree ⋙ Zig.incl))).tower.proj z ∈
      range (Bundle.concatRightHom F G agree).toFun := by
    revert hpz
    generalize (totS (B := clTotal (Zig.concatFunctor F G agree)) j
      (Bundle.ofLFunctorLabel (Zig.concatFunctor F G agree ⋙ Zig.incl))).tower.proj z = w
    obtain ⟨e', d⟩ := w
    rintro hw
    obtain rfl : e = e' := (le_antisymm (hb e') hw.1).symm
    have hd := (clTotal_mk_le_mk _).1 hw
    have : d = Zig.rightIncl _ _ (Open.sing j₀) := by
      have hs : Zig.rightIncl (F.obj e).len (G.obj e).len (Open.sing j₀) =
          Open.sing ⟨j₀.val + (F.obj e).len, by omega⟩ :=
        Open.ext_iff'.2 (by change 2 * j₀.val + 1 + 2 * _ = 2 * (j₀.val + _) + 1; ring)
      rw [hs] at hd ⊢
      exact Open.eq_of_sing_le hd
    exact ⟨⟨e, Open.sing j₀⟩, by rw [this]; rfl⟩
  obtain ⟨y, rfl⟩ := hcart z hmem
  exact (q.le_iff _ _).2 (hx ((q.le_iff _ _).1 hz))

omit hb in
/-- The bottom bundle of a family of zigzags is fibrewise open. -/
lemma isFibOpen_snoc_ofLFunctor {S : STower B k E} (hS : S.IsFibOpen) {D : Type w}
    [Category.{w} D] (F : E ⥤ Zig D) :
    (STower.snoc (F := clTotal F) S (Bundle.ofLFunctor (F ⋙ Zig.incl))).IsFibOpen :=
  ⟨hS, fun x => (Zig.isOpen_toLT _).of_iso (Bundle.fibreTrussIso _ x)⟩

end LSTower

/-! ### Binary reassembly -/

namespace LSTower

variable {B : PartOrd.{0}} {C : Type w} [Category.{w} C]

/-- **Binary gluing derivations** (Wei `BracePasting.Pasted`): the towers obtained from the seeds
by gluing two appended classifiers with agreeing ends over a common fibrewise-open lower tower
(`LSTower.glueS`), up to labelled isomorphism and the reading of heights. -/
inductive Pasted (seeds : ∀ {n : ℕ}, LSTower B n C → Prop) : ∀ {n : ℕ}, LSTower B n C → Prop
  | leaf {n : ℕ} {A : LSTower B n C} : seeds A → Pasted seeds A
  | glue {k j : ℕ} {E : PartOrd.{0}} (S : STower B k E) (hS : S.IsFibOpen)
      (F G : E ⥤ Zig (ZIter' j C)) (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) :
      Pasted seeds (appendCl S F) → Pasted seeds (appendCl S G) →
        Pasted seeds (glueS S F G agree)
  | isom {n : ℕ} {A A' : LSTower B n C} : Isom A A' → Pasted seeds A → Pasted seeds A'
  | cast {n m : ℕ} (h : n = m) {A : LSTower B n C} : Pasted seeds A → Pasted seeds (A.castHeight h)

/-- More seeds give more derivations. -/
theorem Pasted.mono {seeds seeds' : ∀ {n : ℕ}, LSTower B n C → Prop}
    (h : ∀ {n : ℕ} (A : LSTower B n C), seeds A → seeds' A) {n : ℕ} {A : LSTower B n C}
    (hA : Pasted seeds A) : Pasted seeds' A := by
  induction hA with
  | leaf hs => exact .leaf (h _ hs)
  | glue S hS F G agree _ _ ihF ihG => exact .glue S hS F G agree ihF ihG
  | isom hi _ ih => exact .isom hi ih
  | cast e _ ih => exact .cast e ih

/-- **The leaves of a tower** (Wei `BracePasting.LeafOf`): its principal braces at maximal cells,
that is, the towers with a labelled lower embedding onto the cells below a maximal cell. -/
def LeafOf {n : ℕ} (A : LSTower B n C) {m : ℕ} (V : LSTower B m C) : Prop :=
  ∃ (h : n = m) (q : LowerEmb V (A.castHeight h)) (x : (A.castHeight h).top), IsMax x ∧
    ∀ y, y ∈ range q.toFun ↔ y ≤ x

/-- An embedding keeping maximal cells, read at another height. -/
def MaxEmb {n : ℕ} (V A : LSTower B n C) : Prop :=
  ∃ q : LowerEmb V A, ∀ x, IsMax x → IsMax (q.toFun x)

lemma MaxEmb.trans {n : ℕ} {V W A : LSTower B n C} : MaxEmb V W → MaxEmb W A → MaxEmb V A :=
  fun ⟨q, hq⟩ ⟨q', hq'⟩ => ⟨q.comp q', fun x hx => hq' _ (hq x hx)⟩

lemma MaxEmb.of_isom {n : ℕ} {V A : LSTower B n C} (h : Isom V A) : MaxEmb V A := by
  obtain ⟨c, hc⟩ := h
  refine ⟨LowerEmb.ofIsIso hc, fun x hx y hy => ?_⟩
  obtain ⟨y, rfl⟩ := LowerEmb.surjective_ofIsIso hc y
  exact ((LowerEmb.ofIsIso hc).le_iff _ _).2 (hx (((LowerEmb.ofIsIso hc).le_iff _ _).1 hy))

lemma MaxEmb.uncast {N M : ℕ} (e : N = M) {V A : LSTower B N C}
    (h : MaxEmb (V.castHeight e) (A.castHeight e)) : MaxEmb V A := by
  subst e; exact h

lemma MaxEmb.cast {N M : ℕ} (e : N = M) {V A : LSTower B N C}
    (h : MaxEmb V A) : MaxEmb (V.castHeight e) (A.castHeight e) := by
  subst e; exact h

/-- **A tower with a greatest cell, embedded keeping maximal cells, is a leaf.** -/
theorem leafOf_of_isTop {n m : ℕ} (A : LSTower B n C) (V : LSTower B m C) (h : n = m)
    (hq : MaxEmb V (A.castHeight h)) (t : V.top) (ht : ∀ x, x ≤ t) : LeafOf A V := by
  obtain ⟨q, hq⟩ := hq
  refine ⟨h, q, q.toFun t, hq t fun y _ => ht y, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨y, rfl⟩; exact q.toFun.monotone (ht y)
  · exact q.isLowerSet_range hy ⟨t, rfl⟩

/-- **The window step** (Wei `apexPrefix`, `apexDomain`): over a lower tower whose top total
poset has a greatest element `b`, an appended classifier is derived by binary gluing from its
slabs, the appended classifiers with at most one singular height over `b`. -/
theorem pasted_of_slabs {n : ℕ} (A : LSTower B n C) {j d : ℕ} {E : PartOrd.{0}} (S : STower B d E)
    (hS : S.IsFibOpen) {b : E} (hb : ∀ e, e ≤ b)
    (hslab : ∀ (F : E ⥤ Zig (ZIter' j C)) (h : n = d + 1 + j), (F.obj b).len ≤ 1 →
      MaxEmb (appendCl S F) (A.castHeight h) → Pasted (LeafOf A) (appendCl S F)) :
    ∀ (N : ℕ) (F : E ⥤ Zig (ZIter' j C)) (h : n = d + 1 + j), (F.obj b).len = N →
      MaxEmb (appendCl S F) (A.castHeight h) → Pasted (LeafOf A) (appendCl S F) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F h hN hq
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · exact hslab F h (by omega) hq
  obtain ⟨F₁, F₂, agree, rfl, h₁, h₂⟩ := Zig.exists_concatFunctor_eq F hb 1 (by omega)
  obtain ⟨qL, hqL⟩ := exists_glueLeft_isMax S F₁ F₂ agree hb (by omega)
  obtain ⟨qR, hqR⟩ := exists_glueRight_isMax S F₁ F₂ agree hb (by omega)
  exact .glue S hS F₁ F₂ agree (ih 1 (by omega) F₁ h h₁ (MaxEmb.trans ⟨qL, hqL⟩ hq))
    (ih (N - 1) (by omega) F₂ h (by omega) (MaxEmb.trans ⟨qR, hqR⟩ hq))

/-- **Every appended classifier over a lower tower with a greatest cell is derived from the
leaves** (Wei `compile_principal`), by induction on the number of levels above the seam. -/
theorem pasted_appendCl {n : ℕ} (A : LSTower B n C) : ∀ (j : ℕ) {d : ℕ} {E : PartOrd.{0}}
    (S : STower B d E) (_ : S.IsFibOpen) {b : E} (_ : ∀ e, e ≤ b)
    (F : E ⥤ Zig (ZIter' j C)) (h : n = d + 1 + j),
    MaxEmb (appendCl S F) (A.castHeight h) → Pasted (LeafOf A) (appendCl S F) := by
  intro j
  induction j with
  | zero =>
    intro d E S hS b hb F h hq
    refine pasted_of_slabs A S hS hb (fun F' h' hlen hq' => ?_) _ F h rfl hq
    obtain ⟨t, ht⟩ := exists_isTop_clTotal F' hb hlen
    exact .leaf (leafOf_of_isTop A _ h' hq' t ht)
  | succ j ih =>
    intro d E S hS b hb F h hq
    refine pasted_of_slabs A S hS hb (fun F' h' hlen hq' => ?_) _ F h rfl hq
    obtain ⟨t, ht⟩ := exists_isTop_clTotal F' hb hlen
    obtain ⟨G, hG⟩ := exists_appendCl_eq (X := clTotal F')
      (STower.snoc (F := clTotal F') S (Bundle.ofLFunctor (F' ⋙ Zig.incl))) j
      (Bundle.ofLFunctorLabel (F' ⋙ Zig.incl))
    have e : d + 1 + 1 + j = d + 1 + (j + 1) := by omega
    change Pasted _ (⟨_, _, _⟩ : LSTower B (d + 1 + (j + 1)) C)
    rw [hG]
    refine .cast e (ih _ (isFibOpen_snoc_ofLFunctor hS F') ht G (h'.trans e.symm) ?_)
    refine MaxEmb.uncast e ?_
    rw [← hG, castHeight_castHeight]
    exact hq'

lemma _root_.FCT.Truss.STower.base_append_heq : ∀ {m : ℕ} {F : PartOrd.{0}} (T : STower B m F),
    (STower.base : STower B 0 B).append T ≍ T
  | 0, _, .base => HEq.rfl
  | m + 1, _, .snoc U p => by
    have key : ∀ {a a' : ℕ} (e : a = a') {U : STower B a _} {U' : STower B a' _}, U ≍ U' →
        STower.snoc U p ≍ STower.snoc U' p := by
      intro a a' e U U' h; subst e; obtain rfl := eq_of_heq h; rfl
    exact key (Nat.zero_add m) (STower.base_append_heq U)

lemma castHeight_base_append {m : ℕ} (T : LSTower B m C) :
    (⟨T.top, (STower.base : STower B 0 B).append T.tower, T.label⟩ :
      LSTower B (0 + m) C).castHeight (Nat.zero_add m) = T := by
  obtain ⟨F, T, L⟩ := T
  have key : ∀ {N M : ℕ} (h : N = M) (U : STower B N F) (U' : STower B M F), U ≍ U' →
      (⟨F, U, L⟩ : LSTower B N C).castHeight h = ⟨F, U', L⟩ := by
    intro N M h U U' hU; subst h; obtain rfl := eq_of_heq hU; rfl
  exact key _ _ _ (STower.base_append_heq T)

/-- **Binary reassembly** (Wei Prop 4.9, TT `OrderedBracePasting.reassembly`): a fibrewise-open labelled
tower over a base with a greatest element, with any category of labels, is derived by binary
gluing from its principal braces at maximal cells. -/
theorem reassembly {n : ℕ} (A : LSTower B n C) (hA : A.tower.IsFibOpen) {b : B}
    (hb : ∀ e, e ≤ b) : Pasted (LeafOf A) A := by
  cases n with
  | zero =>
    obtain ⟨F, T, L⟩ := A
    cases T
    exact .leaf (leafOf_of_isTop _ _ rfl ⟨LowerEmb.id _, fun _ hx => hx⟩ b hb)
  | succ j =>
    obtain ⟨c, hc⟩ := exists_isIso_totS_clS (j + 1) A hA
    have hT : Isom (totS (j + 1) (clS (j + 1) A hA)) A := Isom.symm ⟨c, hc⟩
    obtain ⟨G, hG⟩ := exists_appendCl_eq (STower.base : STower B 0 B) j (clS (j + 1) A hA)
    have e₁ := castHeight_base_append (totS (j + 1) (clS (j + 1) A hA))
    rw [hG, castHeight_castHeight] at e₁
    have hP := pasted_appendCl A j (STower.base : STower B 0 B) trivial hb G (by omega)
      (MaxEmb.uncast (show 0 + 1 + j = j + 1 by omega) (by
        rw [castHeight_castHeight, e₁]
        exact MaxEmb.of_isom hT))
    exact .isom hT (e₁ ▸ Pasted.cast _ hP)

/-- **Binary reassembly over a point** (Wei Prop 4.9). -/
theorem reassembly_point [Subsingleton B] [Nonempty B] {n : ℕ} (A : LSTower B n C)
    (hA : A.tower.IsFibOpen) : Pasted (LeafOf A) A :=
  reassembly A hA (b := Classical.arbitrary B) fun e => (Subsingleton.elim e _).le

/-- **Rectangular unions** (Wei Def 4.11, TT `MaximalBraces.RectangularUnion`): a labelled lower
embedding whose range is the union of the cells below a set of maximal cells (its centres). -/
def IsRectUnion {n : ℕ} {V A : LSTower B n C} (q : LowerEmb V A) (centres : Set A.top) : Prop :=
  (∀ x ∈ centres, IsMax x) ∧ range q.toFun = ⋃ x ∈ centres, Iic x

/-- The leaves are the rectangular unions with one centre. -/
theorem leafOf_iff_isRectUnion {n m : ℕ} (A : LSTower B n C) (V : LSTower B m C) :
    LeafOf A V ↔ ∃ (h : n = m) (q : LowerEmb V (A.castHeight h)) (x : (A.castHeight h).top),
      IsRectUnion q {x} := by
  refine ⟨fun ⟨h, q, x, hx, hr⟩ => ⟨h, q, x, fun y hy => hy ▸ hx, ?_⟩,
    fun ⟨h, q, x, hx, hr⟩ => ⟨h, q, x, hx x rfl, fun y => ?_⟩⟩
  · ext y; simp [hr]
  · rw [hr]; simp

/-! ### Checks -/

section Checks

/-- A single zigzag over a point is cut at any regular height. -/
example (D : Type w) [Category.{w} D] (X : Zig D) (i : ℕ) (hi : i ≤ X.len) :
    ∃ (F₁ F₂ : pointPoset.{0} ⥤ Zig D) (agree : F₁ ⋙ Zig.topEnd = F₂ ⋙ Zig.botEnd),
      Zig.concatFunctor F₁ F₂ agree = (Functor.const _).obj X ∧
        (F₁.obj PUnit.unit).len = i ∧ (F₂.obj PUnit.unit).len = X.len - i :=
  Zig.exists_concatFunctor_eq _ (b := PUnit.unit) (fun _ => le_rfl) i hi

/-- Every fibrewise-open Boolean tower over a point is a binary gluing of its leaves. -/
example {n : ℕ} (A : LSTower pointPoset.{0} n Bool) (hA : A.tower.IsFibOpen) :
    Pasted (LeafOf A) A :=
  reassembly_point A hA

end Checks

end LSTower

end FCT.Truss
