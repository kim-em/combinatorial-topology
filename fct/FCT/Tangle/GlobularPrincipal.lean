module

public import FCT.Tangle.GlobularLocal

/-!
# Local braces of globular towers are globular (Wei's thesis Thm 4.31)

The local brace of a cell is a lower sub-tower of the tower: its inclusion is a lower embedding
over the inclusion of the principal down-set of the base (`STower.isLowerEmbOver_localBraceOver`).
Raw globularity passes to lower sub-towers with a greatest cell (TT `GlobularPrincipalRaw`,
statements only).  Over a regular arrow of the sub-tower, the pulled-back upper part lower-embeds
into the pulled-back upper part of the tower over the image arrow, which is a constant family.  The
greatest cell makes the embedding saturated: every cell over `0` lies below a cell over `1`
(`STower.exists_between`, TT `project_factor` iterated).  A saturated lower subfamily of a constant
family is constant (TT `constant_of_saturated_embedding`): its range is that of the constant family
on its fibre over `0`, and lower embeddings with equal ranges have isomorphic sources (TT
`iso_of_equal_ranges`).  With the normal form, local braces of globular fibrewise-open towers are
globular.

The arrow map `arrowMap h` does not reflect the order, so the pullback of a lower embedding along
it is built from **relative lower embeddings** (`STower.IsRelEmbOver`), which reflect the order only
between cells over comparable base points.  Pullback projections are relative lower embeddings,
relative lower embeddings compose and lift through pullbacks, and over a lower embedding of bases
they are lower embeddings.

## Main declarations

* `Bundle.restrictIncl`, `Bundle.isLowerEmb_restrictIncl`, **`STower.isLowerEmbOver_localBraceOver`**.
* `Bundle.HomOver.IsRelEmb`, `STower.IsRelEmbOver` with `isRelEmbOver_pullMap`, `comp`, `lift`
  and `isLowerEmbOver`.
* `STower.pull_ext`, `exists_pull`, `pull_le_iff`: cells of pullbacks.
* `STower.IsLowerEmbOver.exists_split`, `dim_top`, `exists_factor`, `isCoarsening`;
  `STower.exists_between`.
* `LSTower.LowerEmb.ofRel`, **`LowerEmb.exists_isIso_of_range_eq`**, `exists_lowerEmb_pull`.
* **`LSTower.isConst_of_lowerEmb`**.
* **`LSTower.rawAt_of_lowerEmbOver`**, `rawGlobular_of_lowerEmbOver`,
  **`RawGlobular.localBraceOver`**, **`Globular.localBraceOver`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F] (p : Bundle E F) (x : F)

/-- **The inclusion of the restriction** of a bundle to a principal down-set. -/
def restrictIncl : HomOver (p.restrict x) p (OrderHom.iicVal (p.proj x)) :=
  ⟨OrderHom.iicVal x, fun _ => rfl, fun _ _ _ h => h⟩

/-- The inclusion of the restriction is a lower embedding. -/
theorem isLowerEmb_restrictIncl : (p.restrictIncl x).IsLowerEmb where
  le_of_le _ _ h := h
  isLowerSet := by
    rintro _ b hb ⟨a, rfl⟩
    exact ⟨⟨b, hb.trans a.2⟩, rfl⟩
  dim_eq _ := rfl

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **Local braces are lower sub-towers**: the inclusion of the local brace of `x` is a lower
embedding over the inclusion of the principal down-set of the base. -/
theorem isLowerEmbOver_localBraceOver : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F)
    (b : B) (hb : T.proj x = b),
    (T.localBraceOver x b hb).IsLowerEmbOver T (OrderHom.iicVal b) (OrderHom.iicVal x)
  | 0, _, base, x, _, rfl => by
    refine ⟨rfl, fun _ _ h => h, ?_⟩
    rintro _ c hc ⟨a, rfl⟩
    exact ⟨⟨c, hc.trans a.2⟩, rfl⟩
  | _ + 1, _, snoc T p, x, b, hb =>
    ⟨OrderHom.iicVal (p.proj x), isLowerEmbOver_localBraceOver T (p.proj x) b hb,
      p.restrictIncl x, rfl, p.isLowerEmb_restrictIncl x⟩

end STower

/-! ### Relative lower embeddings -/

namespace Bundle.HomOver

variable {E E' E'' F F' F'' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder E'']
  [PartialOrder F] [PartialOrder F'] [PartialOrder F''] {p : Bundle E F} {p' : Bundle E' F'}
  {p'' : Bundle E'' F''} {a : E →o E'} {b : E' →o E''}

/-- A **relative lower embedding** of bundles over a base map: reflects the order between cells
over comparable base points, lifts the cells below an image cell over every base point below, and
keeps dimensions.  Unlike `IsLowerEmb`, the base map need not be injective. -/
structure IsRelEmb (c : HomOver p p' a) : Prop where
  le_of_le : ∀ s t, p.proj s ≤ p.proj t → c.toFun s ≤ c.toFun t → s ≤ t
  lift : ∀ s e, e ≤ c.toFun s → ∀ y, y ≤ p.proj s → a y = p'.proj e →
    ∃ e', p.proj e' = y ∧ c.toFun e' = e
  dim_eq : ∀ s, p'.dim (c.toFun s) = p.dim s

lemma IsLowerEmb.isRelEmb {c : HomOver p p' a} (hc : c.IsLowerEmb) (ha : Function.Injective a) :
    c.IsRelEmb where
  le_of_le s t _ h := hc.le_of_le s t h
  lift s e he y _ hy := by
    obtain ⟨e', rfl⟩ := hc.isLowerSet he ⟨s, rfl⟩
    exact ⟨e', ha ((c.proj_toFun e').symm.trans hy.symm), rfl⟩
  dim_eq := hc.dim_eq

lemma IsRelEmb.isLowerEmb {c : HomOver p p' a} (hc : c.IsRelEmb)
    (ha : ∀ x y, a x ≤ a y → x ≤ y) (hl : IsLowerSet (Set.range a)) : c.IsLowerEmb where
  le_of_le s t h := hc.le_of_le s t (ha _ _ (by
    rw [← c.proj_toFun, ← c.proj_toFun]; exact p'.proj.monotone h)) h
  isLowerSet := by
    rintro _ e' he ⟨s, rfl⟩
    have h1 : p'.proj e' ≤ a (p.proj s) := c.proj_toFun s ▸ p'.proj.monotone he
    obtain ⟨y, hy⟩ := hl h1 ⟨_, rfl⟩
    obtain ⟨e'', -, h⟩ := hc.lift s e' he y (ha _ _ (hy ▸ h1)) hy
    exact ⟨e'', h⟩
  dim_eq := hc.dim_eq

lemma IsRelEmb.comp {c : HomOver p p' a} {d : HomOver p' p'' b} (hc : c.IsRelEmb)
    (hd : d.IsRelEmb) : (c.comp d).IsRelEmb where
  le_of_le s t hst h := hc.le_of_le s t hst (hd.le_of_le _ _ (by
    rw [c.proj_toFun, c.proj_toFun]; exact a.monotone hst) h)
  lift s e he y hy hye := by
    obtain ⟨e₁, he₁, rfl⟩ := hd.lift (c.toFun s) e he (a y)
      (by rw [c.proj_toFun]; exact a.monotone hy) hye
    have : e₁ ≤ c.toFun s :=
      hd.le_of_le _ _ (by rw [he₁, c.proj_toFun]; exact a.monotone hy) he
    obtain ⟨e'', h1, rfl⟩ := hc.lift s e₁ this y hy he₁.symm
    exact ⟨e'', h1, rfl⟩
  dim_eq s := (hd.dim_eq _).trans (hc.dim_eq s)

lemma isRelEmb_pullbackFst (p' : Bundle E' F') (a : E →o E') : (pullbackFst p' a).IsRelEmb where
  le_of_le _ _ h1 h2 := ⟨h1, h2⟩
  lift _ e _ y _ hye := ⟨⟨(y, e), hye⟩, rfl, rfl⟩
  dim_eq z := by
    obtain ⟨⟨x, f⟩, hz⟩ := z
    change p'.dim f = (p'.fibre (a x)).dim ⟨f, hz.symm⟩
    exact (p'.dim_eq_fibre ⟨f, hz.symm⟩).symm

end Bundle.HomOver

namespace STower

/-- `f` is the top map of a **relative lower embedding over the base map** `m`: a ladder of
relative lower embeddings of bundles over the maps below. -/
def IsRelEmbOver : {k : ℕ} → {E E' F F' : PartOrd.{u}} → STower E k F → STower E' k F' →
    (E →o E') → (F →o F') → Prop
  | 0, _, _, _, _, .base, .base, m, f => f = m
  | _ + 1, _, _, _, _, .snoc T p, .snoc T' p', m, f =>
    ∃ a, IsRelEmbOver T T' m a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsRelEmb

/-- Lower embeddings are relative lower embeddings. -/
theorem IsLowerEmbOver.isRelEmbOver : ∀ {k : ℕ} {E E' F F' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {m : E →o E'} {f : F →o F'}, T.IsLowerEmbOver T' m f →
    T.IsRelEmbOver T' m f
  | 0, _, _, _, _, .base, .base, _, _, hf => hf.1
  | _ + 1, _, _, _, _, .snoc _ _, .snoc _ _, _, _, hf => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    exact ⟨a, ha.isRelEmbOver, c, rfl, hc.isRelEmb fun x y h =>
      le_antisymm ((ha.le_iff x y).1 h.le) ((ha.le_iff y x).1 h.ge)⟩

/-- **Relative lower embeddings over lower embeddings of bases are lower embeddings.** -/
theorem IsRelEmbOver.isLowerEmbOver : ∀ {k : ℕ} {E E' F F' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {m : E →o E'} {f : F →o F'}, T.IsRelEmbOver T' m f →
    (∀ x y, m x ≤ m y → x ≤ y) → IsLowerSet (Set.range m) → T.IsLowerEmbOver T' m f
  | 0, _, _, _, _, .base, .base, _, _, hf, hm, hl => ⟨hf, hm, hl⟩
  | _ + 1, _, _, _, _, .snoc _ _, .snoc _ _, _, _, hf, hm, hl => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    have ha' := ha.isLowerEmbOver hm hl
    exact ⟨a, ha', c, rfl, hc.isLowerEmb (fun x y => (ha'.le_iff x y).1) ha'.isLowerSet_range⟩

/-- **The top map of a pullback is a relative lower embedding** over the base map. -/
theorem isRelEmbOver_pullMap : ∀ {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F)
    (G : E' →o E), (U.pull G).IsRelEmbOver U G (pullMap U G)
  | 0, _, _, _, .base, _ => rfl
  | _ + 1, _, _, _, .snoc U q, G =>
    ⟨pullMap U G, isRelEmbOver_pullMap U G, Bundle.pullbackFst q (pullMap U G), rfl,
      Bundle.HomOver.isRelEmb_pullbackFst q _⟩

/-- Relative lower embeddings compose. -/
theorem IsRelEmbOver.comp : ∀ {k : ℕ} {E E' E'' F F' F'' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {T'' : STower E'' k F''} {m : E →o E'} {m' : E' →o E''} {f : F →o F'}
    {f' : F' →o F''}, T.IsRelEmbOver T' m f → T'.IsRelEmbOver T'' m' f' →
      T.IsRelEmbOver T'' (m'.comp m) (f'.comp f)
  | 0, _, _, _, _, _, _, .base, .base, .base, _, _, _, _, hf, hf' => by
    change _ = _ at hf hf'
    subst hf hf'
    rfl
  | _ + 1, _, _, _, _, _, _, .snoc _ _, .snoc _ _, .snoc _ _, _, _, _, _, hf, hf' => by
    obtain ⟨_, ha, c, hcf, hc⟩ := hf
    obtain ⟨_, hb, d, hdf, hd⟩ := hf'
    subst hcf hdf
    exact ⟨_, ha.comp hb, c.comp d, rfl, hc.comp hd⟩

/-- **Relative lower embeddings lift through pullbacks**: a relative lower embedding over
`m = G ∘ m'` factors through the top map of the pullback along `G` by one over `m'`. -/
theorem IsRelEmbOver.lift : ∀ {k : ℕ} {E₁ E F₁ F : PartOrd.{u}} {W : STower E₁ k F₁}
    {U : STower E k F} {m : E₁ →o E} {f : F₁ →o F}, W.IsRelEmbOver U m f →
    ∀ {E' : PartOrd.{u}} (G : E' →o E) (m' : E₁ →o E'), G.comp m' = m →
      ∃ f' : F₁ →o pullTop U G, W.IsRelEmbOver (U.pull G) m' f' ∧ (pullMap U G).comp f' = f
  | 0, _, _, _, _, .base, .base, _, _, hf, _, _, m', hm => ⟨m', rfl, hm.trans hf.symm⟩
  | _ + 1, _, _, _, _, .snoc W p, .snoc U q, _, _, hf, _, G, m', hm => by
    obtain ⟨a, ha, c, hcf, hc⟩ := hf
    subst hcf
    obtain ⟨a', ha', haa⟩ := ha.lift G m' hm
    have hpt : ∀ x, pullMap U G (a' x) = a x := fun x => DFunLike.congr_fun haa x
    let f' : _ →o Bundle.PullTotal q (pullMap U G) :=
      ⟨fun e => ⟨(a' (p.proj e), c.toFun e), (hpt _).trans (c.proj_toFun e).symm⟩,
        fun _ _ h => ⟨a'.monotone (p.proj.monotone h), c.toFun.monotone h⟩⟩
    let c' : Bundle.HomOver p (q.pullback (pullMap U G)) a' :=
      ⟨f', fun _ => rfl, fun x _ _ hst => q.fLE_transport (hpt x).symm (c.frame_mono x hst)⟩
    refine ⟨f', ⟨a', ha', c', rfl, ⟨fun s t hst h => hc.le_of_le s t hst h.2, ?_, fun s => ?_⟩⟩, rfl⟩
    · intro s e he y hy hye
      obtain ⟨e'', h1, h2⟩ := hc.lift s e.1.2 he.2 y hy
        (((hpt y).symm.trans (congrArg _ hye)).trans e.2)
      refine ⟨e'', h1, Subtype.ext (Prod.ext ?_ h2)⟩
      exact (congrArg a' h1).trans hye
    · exact ((Bundle.HomOver.isRelEmb_pullbackFst q (pullMap U G)).dim_eq (f' s)).symm.trans
        (hc.dim_eq s)

/-! ### Cells of pullbacks -/

/-- **A cell of a pullback is determined by its base point and its image.** -/
theorem pull_ext : ∀ {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E)
    (z w : pullTop U G), (U.pull G).proj z = (U.pull G).proj w → pullMap U G z = pullMap U G w →
    z = w
  | 0, _, _, _, .base, _, _, _, h, _ => h
  | _ + 1, _, _, _, .snoc U q, G, z, w, h, h' => by
    change z.1.2 = w.1.2 at h'
    have h₁ : z.1.1 = w.1.1 :=
      pull_ext U G _ _ h (z.2.trans ((congrArg q.proj h').trans w.2.symm))
    exact Subtype.ext (Prod.ext h₁ h')

/-- **Every cell over the image of a base point lifts to the pullback.** -/
theorem exists_pull : ∀ {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E)
    (y : E') (u : F), G y = U.proj u → ∃ z, (U.pull G).proj z = y ∧ pullMap U G z = u
  | 0, _, _, _, .base, _, y, _, h => ⟨y, rfl, h⟩
  | _ + 1, _, _, _, .snoc U q, G, y, u, h => by
    obtain ⟨z, hz, hz'⟩ := exists_pull U G y (q.proj u) h
    exact ⟨⟨(z, u), hz'⟩, hz, rfl⟩

/-- **The order of a pullback** is read on base points and images. -/
theorem pull_le_iff : ∀ {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F) (G : E' →o E)
    (z w : pullTop U G), z ≤ w ↔
      (U.pull G).proj z ≤ (U.pull G).proj w ∧ pullMap U G z ≤ pullMap U G w
  | 0, _, _, _, .base, G, _, _ => ⟨fun h => ⟨h, G.monotone h⟩, fun h => h.1⟩
  | _ + 1, _, _, _, .snoc U q, G, z, w => by
    change z.1.1 ≤ w.1.1 ∧ z.1.2 ≤ w.1.2 ↔ (U.pull G).proj z.1.1 ≤ (U.pull G).proj w.1.1 ∧ _
    rw [pull_le_iff U G]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have := q.proj.monotone h.2
    change q.proj z.1.2 ≤ q.proj w.1.2 at this
    rwa [← z.2, ← w.2] at this

/-! ### Splitting lower embeddings -/

variable {B B' : PartOrd.{u}}

/-- **Lower embeddings split at every level**: into a lower embedding of the lower parts and a
lower embedding of the upper parts over it. -/
theorem IsLowerEmbOver.exists_split {n : ℕ} : ∀ (k : ℕ) {F F' : PartOrd.{u}}
    {T : STower B (n + k) F} {T' : STower B' (n + k) F'} {β : B →o B'} {f : F →o F'},
    T.IsLowerEmbOver T' β f →
    ∃ m : midTop k T →o midTop k T', (lowerPart k T).IsLowerEmbOver (lowerPart k T') β m ∧
      (upperPart k T).IsLowerEmbOver (upperPart k T') m f
  | 0, _, _, _, _, _, f, hf => ⟨f, hf, rfl, fun x y => (hf.le_iff x y).1, hf.isLowerSet_range⟩
  | k + 1, _, _, .snoc T p, .snoc T' p', _, _, hf => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨m, hm, hu⟩ := exists_split k ha
    exact ⟨m, hm, a, hu, c, rfl, hc⟩

/-- **Lower embeddings keep the dimensions** of the top bundle. -/
theorem IsLowerEmbOver.dim_top {n : ℕ} {M M' : PartOrd.{u}} {S : STower B (n + 1) M}
    {S' : STower B' (n + 1) M'} {β : B →o B'} {m : M →o M'} (hm : S.IsLowerEmbOver S' β m)
    (x : M) : S'.topBundle.dim (m x) = S.topBundle.dim x := by
  cases S with | snoc T p =>
  cases S' with | snoc T' p' =>
  obtain ⟨_, -, c, rfl, hc⟩ := hm
  exact hc.dim_eq x

/-- **Arrows of a tower factor through every intermediate base point** (Wei `project_factor`,
iterated). -/
theorem exists_between : ∀ {k : ℕ} {E F : PartOrd.{u}} (T : STower E k F) {a f : F}, a ≤ f →
    ∀ {y : E}, T.proj a ≤ y → y ≤ T.proj f → ∃ b, a ≤ b ∧ b ≤ f ∧ T.proj b = y
  | 0, _, _, .base, _, _, _, y, h₁, h₂ => ⟨y, h₁, h₂, rfl⟩
  | _ + 1, _, _, .snoc T p, _, _, h, _, h₁, h₂ => by
    obtain ⟨b₁, hb₁, hb₂, hb⟩ := exists_between T (p.proj.monotone h) h₁ h₂
    obtain ⟨b, hb', hab, hbf⟩ := p.exists_between h hb₁ hb₂
    exact ⟨b, hab, hbf, (congrArg T.proj hb').trans hb⟩

/-! ### Lower embeddings with nested ranges -/

/-- **A lower embedding factors through a lower embedding with a larger range.** -/
theorem IsLowerEmbOver.exists_factor : ∀ {n : ℕ} {F F' F'' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {S : STower B n F''} {f : F →o F''} {f' : F' →o F''},
    T.IsLowerEmbOver S OrderHom.id f → T'.IsLowerEmbOver S OrderHom.id f' →
    Set.range f ⊆ Set.range f' →
    ∃ g : F →o F', T.IsLowerEmbOver T' OrderHom.id g ∧ f'.comp g = f
  | 0, _, _, _, .base, .base, .base, _, _, hf, hf', _ =>
    ⟨OrderHom.id, IsLowerEmbOver.refl _, by rw [hf.1, hf'.1]; rfl⟩
  | _ + 1, _, _, _, .snoc T p, .snoc T' p', .snoc S q, _, _, hf, hf', hr => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨a', ha', c', rfl, hc'⟩ := hf'
    have hra : Set.range a ⊆ Set.range a' := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨e, rfl⟩ := p.proj_surjective y
      obtain ⟨e', he'⟩ := hr ⟨e, rfl⟩
      exact ⟨p'.proj e', by rw [← c'.proj_toFun, he', c.proj_toFun]⟩
    obtain ⟨g₁, hg₁, hgg⟩ := exists_factor ha ha' hra
    have hg₁a : ∀ y, a' (g₁ y) = a y := fun y => DFunLike.congr_fun hgg y
    have ha'i : Function.Injective a' := fun x y h =>
      le_antisymm ((ha'.le_iff x y).1 h.le) ((ha'.le_iff y x).1 h.ge)
    have hc'i : Function.Injective c'.toFun := fun x y h =>
      le_antisymm (hc'.le_of_le x y h.le) (hc'.le_of_le y x h.ge)
    have hci : Function.Injective c.toFun := fun x y h =>
      le_antisymm (hc.le_of_le x y h.le) (hc.le_of_le y x h.ge)
    choose gf hgf using fun e => hr ⟨e, rfl⟩
    have gmono : Monotone gf := fun s t h =>
      hc'.le_of_le _ _ (by rw [hgf, hgf]; exact c.toFun.monotone h)
    have hproj : ∀ e, p'.proj (gf e) = g₁ (p.proj e) := fun e => ha'i (by
      rw [hg₁a, ← c'.proj_toFun, hgf, c.proj_toFun])
    let d : Bundle.HomOver p p' g₁ := ⟨⟨gf, gmono⟩, hproj, fun x s t hst => by
      rcases le_total (α := (p'.fibre (g₁ x)).Fr)
        ⟨gf s.1, (hproj s.1).trans (congrArg g₁ s.2)⟩
        ⟨gf t.1, (hproj t.1).trans (congrArg g₁ t.2)⟩ with h | h
      · exact h
      · have h1 := c'.frame_mono (g₁ x) h
        have h2 := c.frame_mono x hst
        have h1' := (q.fLE_congr (hg₁a x) (hgf t.1) (hgf s.1) _ _
          ((c.proj_toFun _).trans (congrArg a t.2)) ((c.proj_toFun _).trans (congrArg a s.2))).1 h1
        have := congrArg Subtype.val (le_antisymm (α := (q.fibre (a x)).Fr) h2 h1')
        obtain rfl : s = t := Subtype.ext (hci this)
        exact le_refl (α := (p'.fibre (g₁ x)).Fr) _⟩
    refine ⟨d.toFun, ⟨g₁, hg₁, d, rfl, ⟨fun s t h => ?_, ?_, fun e => ?_⟩⟩, ?_⟩
    · exact hc.le_of_le s t (by
        have := c'.toFun.monotone h
        change c'.toFun (gf s) ≤ c'.toFun (gf t) at this
        rwa [hgf, hgf] at this)
    · rintro _ e'' he ⟨e, rfl⟩
      change e'' ≤ gf e at he
      have : c'.toFun e'' ≤ c.toFun e := hgf e ▸ c'.toFun.monotone he
      obtain ⟨e₀, he₀⟩ := hc.isLowerSet this ⟨e, rfl⟩
      exact ⟨e₀, hc'i ((hgf e₀).trans he₀)⟩
    · change p'.dim (gf e) = p.dim e
      rw [← hc'.dim_eq, hgf, hc.dim_eq]
    · ext e
      exact hgf e

/-- **Surjective lower embeddings over the identity are coarsenings.** -/
theorem IsLowerEmbOver.isCoarsening : ∀ {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'}, T.IsLowerEmbOver T' OrderHom.id f →
    Function.Surjective f → T.IsCoarsening T' f
  | 0, _, _, .base, .base, _, hf, _ => hf.1
  | _ + 1, _, _, .snoc T p, .snoc T' p', _, hf, hs => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    have hai : Function.Injective a := fun x y h =>
      le_antisymm ((ha.le_iff x y).1 h.le) ((ha.le_iff y x).1 h.ge)
    have has : Function.Surjective a := fun y => by
      obtain ⟨e', rfl⟩ := p'.proj_surjective y
      obtain ⟨e, rfl⟩ := hs e'
      exact ⟨p.proj e, (c.proj_toFun e).symm⟩
    refine ⟨a, ha.isCoarsening has, c, rfl, fun x => ⟨fun s hs' => ?_, fun β => ?_⟩⟩
    · change (p'.fibre (a x)).dim ⟨c.toFun s.1, _⟩ = 1
      rw [p'.dim_eq_fibre, hc.dim_eq, ← p.dim_eq_fibre]
      exact hs'
    · obtain ⟨e, he⟩ := hs β.1
      exact ⟨⟨e, hai ((c.proj_toFun e).symm.trans ((congrArg p'.proj he).trans β.2))⟩,
        Subtype.ext he⟩

end STower

namespace LSTower

open STower

variable {C : Type*} [Category C]

/-! ### Lower embeddings of labelled towers -/

section LowerEmb

variable {B : PartOrd.{u}} {n : ℕ}

/-- A labelled relative lower embedding over the identity is a lower embedding. -/
def LowerEmb.ofRel {A D : LSTower B n C} {f : A.top →o D.top}
    (hf : A.tower.IsRelEmbOver D.tower OrderHom.id f) (hl : f.monotone.functor ⋙ D.label = A.label) :
    LowerEmb A D :=
  ⟨f, hf.isLowerEmbOver (fun _ _ h => h) (fun _ b _ _ => ⟨b, rfl⟩), hl⟩

/-- **Lower embeddings with equal ranges have isomorphic sources** (Wei `iso_of_equal_ranges`). -/
theorem LowerEmb.exists_isIso_of_range_eq {A A' D : LSTower B n C} (q : LowerEmb A D)
    (q' : LowerEmb A' D) (h : Set.range q.toFun = Set.range q'.toFun) :
    ∃ c : Coarsening A A', c.IsIso := by
  have key : ∀ {A A' : LSTower B n C} (q : LowerEmb A D) (q' : LowerEmb A' D),
      Set.range q.toFun = Set.range q'.toFun → Nonempty (Coarsening A A') := by
    intro A A' q q' h
    obtain ⟨g, hg, hgq⟩ := q.isLowerEmb.exists_factor q'.isLowerEmb h.le
    have hq'i : Function.Injective q'.toFun := fun x y e =>
      le_antisymm ((q'.isLowerEmb.le_iff x y).1 e.le) ((q'.isLowerEmb.le_iff y x).1 e.ge)
    have hs : Function.Surjective g := fun a' => by
      obtain ⟨a, ha⟩ := h.ge ⟨a', rfl⟩
      exact ⟨a, hq'i ((DFunLike.congr_fun hgq a).trans ha)⟩
    refine ⟨⟨g, hg.isCoarsening hs, ?_⟩⟩
    rw [← q'.label, ← q.label]
    exact comp_label_eq (F₁ := g.monotone.functor ⋙ q'.toFun.monotone.functor)
      (F₂ := q.toFun.monotone.functor) (fun x => DFunLike.congr_fun hgq x) D.label
  obtain ⟨c⟩ := key q q' h
  obtain ⟨d⟩ := key q' q h.symm
  exact ⟨c, Coarsening.isIso_of_comp_eq_id (Coarsening.eq_id (c.comp d))⟩

/-- **Lower embeddings pull back**: a labelled relative lower embedding over `m` gives a lower
embedding of the pullbacks along `G₁` and `G = m ∘ G₁`. -/
theorem exists_lowerEmb_pull {k : ℕ} {E₁ E X : PartOrd.{u}} {W : LSTower E₁ k C}
    {U : LSTower E k C} {m : E₁ →o E} {f : W.top →o U.top}
    (hf : W.tower.IsRelEmbOver U.tower m f) (hl : f.monotone.functor ⋙ U.label = W.label)
    (G₁ : X →o E₁) (G : X →o E) (hG : m.comp G₁ = G) :
    ∃ q : LowerEmb (W.pull G₁) (U.pull G),
      (pullMap U.tower G).comp q.toFun = f.comp (pullMap W.tower G₁) := by
  obtain ⟨f', hf', he⟩ := ((isRelEmbOver_pullMap W.tower G₁).comp hf).lift G OrderHom.id
    (by rw [OrderHom.comp_id, hG])
  refine ⟨LowerEmb.ofRel hf' ?_, he⟩
  refine (comp_label_eq
    (F₁ := f'.monotone.functor ⋙ (pullMap U.tower G).monotone.functor)
    (F₂ := (pullMap W.tower G₁).monotone.functor ⋙ f.monotone.functor)
    (fun x => DFunLike.congr_fun he x) U.label).trans ?_
  change (pullMap W.tower G₁).monotone.functor ⋙ f.monotone.functor ⋙ U.label = _
  rw [hl]
  rfl

end LowerEmb

/-! ### Saturated subfamilies of constant families -/

section Saturated

variable {k : ℕ}

/-- The point `0` of the walking arrow. -/
def arrowZero : pointPoset.{u} →o arrowPoset.{u} := ⟨fun _ => ⟨0⟩, fun _ _ _ => le_rfl⟩

lemma arrow_le_or {i j : arrowPoset.{u}} (h : ¬ i ≤ j) : j = ⟨0⟩ ∧ i = ⟨1⟩ := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  change ¬ i ≤ j at h
  fin_cases i <;> fin_cases j
  · exact absurd le_rfl h
  · exact absurd (Fin.zero_le _) h
  · exact ⟨rfl, rfl⟩
  · exact absurd le_rfl h

/-- **A saturated lower subfamily of a constant family over the walking arrow is constant**
(Wei `constant_of_saturated_embedding`): if every cell over `0` lies below a cell over `1`, a
lower embedding into a constant family has a range of the form `arrow × D`, which is also the
range of the constant family on the fibre over `0`. -/
theorem isConst_of_lowerEmb {P : LSTower arrowPoset.{u} k C} {F : LSTower pointPoset.{u} k C}
    (q : LowerEmb P (F.const arrowPoset)) (hsat : ∀ p, P.tower.proj p = ⟨0⟩ →
      ∃ p', p ≤ p' ∧ P.tower.proj p' = ⟨1⟩) : P.IsConst := by
  let π := (F.tower.pull (toPoint arrowPoset)).proj
  let ρ := pullMap F.tower (toPoint arrowPoset.{u})
  have hq : ∀ p, π (q.toFun p) = P.tower.proj p := q.isLowerEmb.proj_apply
  have sat : ∀ z ∈ Set.range q.toFun, ∀ w, ρ w = ρ z → w ∈ Set.range q.toFun := by
    rintro _ ⟨p, rfl⟩ w hw
    have hle : ∀ z', z' ∈ Set.range q.toFun → π w ≤ π z' → ρ w ≤ ρ z' →
        w ∈ Set.range q.toFun := fun z' hz' h1 h2 =>
      q.isLowerEmb.isLowerSet_range ((pull_le_iff F.tower _ w z').2 ⟨h1, h2⟩) hz'
    by_cases h : π w ≤ π (q.toFun p)
    · exact hle _ ⟨p, rfl⟩ h hw.le
    · obtain ⟨h0, h1⟩ := arrow_le_or h
      obtain ⟨p', hp', hp'1⟩ := hsat p ((hq p).symm.trans h0)
      refine hle _ ⟨p', rfl⟩ (by rw [h1, hq, hp'1]) ?_
      rw [hw]
      exact ρ.monotone (q.toFun.monotone hp')
  -- The fibre over `0` and its embedding into `F`.
  let P₀ := P.pull arrowZero
  have h₀ := ((isRelEmbOver_pullMap P.tower arrowZero).comp q.isLowerEmb.isRelEmbOver).comp
    (isRelEmbOver_pullMap F.tower (toPoint arrowPoset))
  have hid : (toPoint arrowPoset.{u}).comp (OrderHom.id.comp arrowZero) = OrderHom.id := rfl
  rw [hid] at h₀
  let q₀ : LowerEmb P₀ F := LowerEmb.ofRel h₀ (by
    change (pullMap P.tower arrowZero).monotone.functor ⋙ q.toFun.monotone.functor ⋙
      (F.const arrowPoset).label = P₀.label
    rw [q.label]
    rfl)
  obtain ⟨q₁, hq₁⟩ := exists_lowerEmb_pull q₀.isLowerEmb.isRelEmbOver q₀.label
    (toPoint arrowPoset) (toPoint arrowPoset) rfl
  have hq₁' : ∀ w, ρ (q₁.toFun w) =
      ρ (q.toFun (pullMap P.tower arrowZero (pullMap P₀.tower (toPoint arrowPoset) w))) :=
    fun w => DFunLike.congr_fun hq₁ w
  obtain ⟨c, hc⟩ := q.exists_isIso_of_range_eq q₁ (by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨w₀, hw₀, hw₀'⟩ := exists_pull F.tower (toPoint arrowPoset) ⟨0⟩ (ρ z) rfl
      obtain ⟨p₀, rfl⟩ := sat z hz w₀ hw₀'
      obtain ⟨v, -, hv⟩ := exists_pull P.tower arrowZero PUnit.unit p₀ ((hq p₀).symm.trans hw₀).symm
      obtain ⟨w, hw, rfl⟩ := exists_pull P₀.tower (toPoint arrowPoset) (π z) v rfl
      refine ⟨w, pull_ext F.tower _ _ _ ?_ ?_⟩
      · exact (q₁.isLowerEmb.proj_apply w).trans hw
      · exact (hq₁' w).trans ((congrArg (fun p => ρ (q.toFun p)) hv).trans hw₀')
    · rintro ⟨w, rfl⟩
      exact sat _ ⟨_, rfl⟩ _ (hq₁' w))
  exact ⟨P₀, c, hc⟩

end Saturated

/-! ### Raw globularity of lower sub-towers -/

section Raw

variable {B B' : PartOrd.{u}}

/-- **Raw globularity at a level passes to lower sub-towers with a greatest cell** (Wei
`GlobularPrincipalRaw`): over a regular arrow of the sub-tower, the pulled-back upper part
lower-embeds into the pulled-back upper part of the tower over the image arrow, which is constant;
the greatest cell makes the embedding saturated. -/
theorem rawAt_of_lowerEmbOver {n k : ℕ} {U : LSTower B (n + 1 + k) C}
    {A : LSTower B' (n + 1 + k) C} {β : B →o B'} {f : U.top →o A.top}
    (hf : U.tower.IsLowerEmbOver A.tower β f) (hl : f.monotone.functor ⋙ A.label = U.label)
    (htop : ∃ t : U.top, ∀ u, u ≤ t) (hA : RawAt n k A) : RawAt n k U := by
  intro x y hx hy h
  obtain ⟨m, hm, hu⟩ := hf.exists_split k
  obtain ⟨F, c, hc⟩ := hA ((hm.dim_top x).trans hx) ((hm.dim_top y).trans hy) (m.monotone h)
  obtain ⟨q, -⟩ := exists_lowerEmb_pull (W := upperPart k U) (U := upperPart k A)
    hu.isRelEmbOver hl (arrowMap h) (arrowMap (m.monotone h)) (arrowMap_comp m h).symm
  obtain ⟨d, hcd, hdc⟩ := hc
  refine isConst_of_lowerEmb ⟨c.toFun.comp q.toFun, q.isLowerEmb.trans
    (c.isCoarsening.isLowerEmbOver d.isCoarsening
      (fun x => DFunLike.congr_fun (congrArg Coarsening.toFun hcd) x)
      (fun y => DFunLike.congr_fun (congrArg Coarsening.toFun hdc) y)),
    by rw [← q.label, ← c.label]; rfl⟩ fun p hp => ?_
  obtain ⟨t, ht⟩ := htop
  let V := STower.upperPart k U.tower
  have hpx : V.proj (pullMap V (arrowMap h) p) = x :=
    (proj_pullMap V (arrowMap h) p).trans (by rw [show (V.pull (arrowMap h)).proj p = _ from hp]; rfl)
  have hyt : y ≤ V.proj t := by
    obtain ⟨u, rfl⟩ := V.proj_surjective y
    exact V.proj.monotone (ht u)
  obtain ⟨u', hu', -, hu'y⟩ := V.exists_between (ht (pullMap V (arrowMap h) p)) (hpx.symm ▸ h) hyt
  obtain ⟨p', hp', hp'u⟩ := exists_pull V (arrowMap h) ⟨1⟩ u' hu'y.symm
  refine ⟨p', (pull_le_iff V _ p p').2 ⟨?_, hp'u ▸ hu'⟩, hp'⟩
  rw [show (V.pull (arrowMap h)).proj p = _ from hp, hp']
  exact Fin.zero_le _

/-- **Raw globularity passes to lower sub-towers with a greatest cell.** -/
theorem rawGlobular_of_lowerEmbOver {N : ℕ} {U : LSTower B N C} {A : LSTower B' N C}
    {β : B →o B'} {f : U.top →o A.top} (hf : U.tower.IsLowerEmbOver A.tower β f)
    (hl : f.monotone.functor ⋙ A.label = U.label) (htop : ∃ t : U.top, ∀ u, u ≤ t)
    (hA : A.RawGlobular) : U.RawGlobular := fun n k h => by
  subst h
  exact rawAt_of_lowerEmbOver hf hl htop (hA n k rfl)

/-- **Local braces of raw globular towers are raw globular** (Wei
`GlobularPrincipalRaw.globular_local_of_raw`, raw form). -/
theorem RawGlobular.localBraceOver {N : ℕ} {A : LSTower B N C} (hA : A.RawGlobular)
    (x : A.top) (b : B) (hb : A.tower.proj x = b) : (A.localBraceOver x b hb).RawGlobular :=
  rawGlobular_of_lowerEmbOver (A.tower.isLowerEmbOver_localBraceOver x b hb) rfl
    ⟨A.apex x, fun u => u.2⟩ hA

/-- **Local braces of globular fibrewise-open towers are globular** (Wei `local_of_normal_raw`
with `globular_local_of_raw`): pass to the normal form, which is raw globular, take the local
brace there, and come back along the restricted coarsening. -/
theorem Globular.localBraceOver {N : ℕ} {A : LSTower B N C} (hA : A.Globular)
    (ho : A.tower.IsFibOpen) (x : A.top) (b : B) (hb : A.tower.proj x = b) :
    (A.localBraceOver x b hb).Globular := by
  obtain ⟨R, hR⟩ := exists_isTop' A
  have hb' : R.tgt.tower.proj (R.map.toFun x) = b := (R.map.isCoarsening.proj_eq x).trans hb
  have hraw := (rawGlobular_of_globular (isNormal_tgt_of_isTop hR)
    ((globular_iff_of_coarsening R.map ho).1 hA)).localBraceOver (R.map.toFun x) b hb'
  exact (globular_iff_of_coarsening (R.map.localBraceOver x b hb hb')
    (isFibOpen_localBraceOver A.tower ho x b hb)).2 (globular_of_rawGlobular hraw)

end Raw

end LSTower

end FCT.Truss
