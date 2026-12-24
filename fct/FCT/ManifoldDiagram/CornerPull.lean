module

public import FCT.ManifoldDiagram.CornerSplit

/-!
# Pullbacks of cons towers (MD arXiv:2208.13758, Term. 2.2.14)

Entrance path trusses of meshes are read top-down (`Tower`, cons form), while corner products
`𝕋^σ × U` pull the upper tower back as a snoc tower (`STower.pull`).  This file identifies the two
pullbacks up to labelled isomorphism.

* **`STower.isCoarseningOver_cons_iff`**: the cons form of coarsenings over a base map (the
  version of `isCoarsening_cons_iff` over a base map).
* `STower.consPull p T G`, **`STower.IsCoarseningOver.lift_consPull`**: the cons form of the
  pullback of `cons p T` along `G` (the pulled-back bottom bundle, with `T` pulled back along its
  second projection), and its universal property.
* **`LSTower.exists_isIso_pull_cons`**: `(A.cons p).pull G ≅ (A.pull p.pullSnd).cons (p.pullback G)`.
* `Tower.toLS`, **`Tower.exists_isIso_toLS_pull`**: the cons recursion `Tower.pull` and the snoc
  recursion `STower.pull` give isomorphic labelled towers.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Coarsenings over a base map of cons towers**: the first bundles map over the base map by a
coarsening `c`, and the upper towers coarsen over the total map of `c` (the version of
`isCoarsening_cons_iff` over a base map). -/
theorem isCoarseningOver_cons_iff {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B' E'}
    {m : B →o B'} {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'}
    {f : F →o F'} :
    (cons p T).IsCoarseningOver (cons p' T') m f ↔
      ∃ c : Bundle.HomOver p p' m, c.IsCoarsening ∧ T.IsCoarseningOver T' c.toFun f := by
  induction T generalizing F' with
  | base =>
    cases T'
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      obtain rfl : a = m := ha
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨m, rfl, c, rfl, hc⟩
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    change (∃ a, (cons p T).IsCoarseningOver (cons p' T') m a ∧ _) ↔ _
    simp only [ih]
    constructor
    · rintro ⟨a, ⟨c, hc, ha⟩, d, hd, hd'⟩
      exact ⟨c, hc, a, ha, d, hd, hd'⟩
    · rintro ⟨c, hc, a, ha, d, hd, hd'⟩
      exact ⟨a, ⟨c, hc, ha⟩, d, hd, hd'⟩

variable {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}} (T : STower E n F)
  (G : B' →o B)

/-- The second projection of a pulled-back bundle, from the bundled total poset. -/
abbrev _root_.FCT.Truss.Bundle.pullSndP : PartOrd.of (Bundle.PullTotal p G) →o E := p.pullSnd G

/-- **The cons form of the pullback** of `cons p T` along `G`: the pulled-back bottom bundle,
with `T` pulled back along its second projection. -/
abbrev consPull : STower B' (n + 1) (pullTop T (p.pullSndP G)) :=
  cons (E := PartOrd.of (Bundle.PullTotal p G)) (p.pullback G) (T.pull (p.pullSndP G))

/-- The cons form of the pullback lies over `G`. -/
theorem isCoarseningOver_consPull :
    (consPull p T G).IsCoarseningOver (cons p T) G (pullMap T (p.pullSndP G)) :=
  isCoarseningOver_cons_iff.2 ⟨Bundle.pullbackFst p G, Bundle.isCoarsening_pullbackFst p G,
    isCoarseningOver_pullMap T (p.pullSndP G)⟩

variable {p T G}

/-- **The universal property of the cons form of the pullback**: a coarsening over `G` into
`cons p T` factors through `consPull p T G` by a coarsening over the identity. -/
theorem IsCoarseningOver.lift_consPull {F₁ : PartOrd.{u}} {W : STower B' (n + 1) F₁}
    {φ : F₁ →o F} (h : W.IsCoarseningOver (cons p T) G φ) :
    ∃ g : F₁ →o pullTop T (p.pullSndP G), W.IsCoarsening (consPull p T G) g ∧
      (pullMap T (p.pullSndP G)).comp g = φ := by
  rw [← cons_uncons W] at h ⊢
  obtain ⟨a, ha, hW⟩ := isCoarseningOver_cons_iff.1 h
  have h₁ : (snoc base W.uncons.2.1).IsCoarseningOver (snoc base p) G a.toFun :=
    ⟨G, rfl, a, rfl, ha⟩
  obtain ⟨f', hf', hfe⟩ := h₁.lift G OrderHom.id rfl
  obtain ⟨a'', ha'', c, hcf, hc⟩ := hf'
  obtain rfl : a'' = OrderHom.id := ha''
  subst hcf
  have hfe' : (p.pullSndP G).comp c.toFun = a.toFun := hfe
  rw [← hfe'] at hW
  obtain ⟨g, hg, hge⟩ := hW.lift (p.pullSndP G) c.toFun rfl
  exact ⟨g, isCoarsening_cons_iff.2 ⟨⟨c.toFun, c.proj_toFun, c.frame_mono⟩, hc, hg⟩, hge⟩

end STower

namespace LSTower

variable {B B' E : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ}

/-- **Pullbacks of cons towers are cons towers of pullbacks**, up to labelled isomorphism:
`(A.cons p).pull G ≅ (A.pull (p.pullSndP G)).cons (p.pullback G)`. -/
theorem exists_isIso_pull_cons (p : Bundle B E) (A : LSTower E n C) (G : B' →o B) :
    ∃ c : Coarsening ((A.cons p).pull G)
      ((A.pull (p.pullSndP G)).cons (E := PartOrd.of (Bundle.PullTotal p G)) (p.pullback G)),
      c.IsIso := by
  refine exists_isIso_of_nonempty ?_ ?_
  · obtain ⟨g, hg, hge⟩ :=
      (STower.isCoarseningOver_pullMap (STower.cons p A.tower) G).lift_consPull
    refine ⟨⟨g, hg, ?_⟩⟩
    exact comp_label_eq
      (F₁ := g.monotone.functor ⋙ (STower.pullMap A.tower (p.pullSndP G)).monotone.functor)
      (F₂ := (STower.pullMap (STower.cons p A.tower) G).monotone.functor)
      (fun x => DFunLike.congr_fun hge x) A.label
  · obtain ⟨g, hg, hge⟩ := (STower.isCoarseningOver_consPull p A.tower G).lift G OrderHom.id rfl
    refine ⟨⟨g, STower.isCoarseningOver_id_iff.1 hg, ?_⟩⟩
    exact comp_label_eq
      (F₁ := g.monotone.functor ⋙ (STower.pullMap (STower.cons p A.tower) G).monotone.functor)
      (F₂ := (STower.pullMap A.tower (p.pullSndP G)).monotone.functor)
      (fun x => DFunLike.congr_fun hge x) A.label

end LSTower

namespace Tower

variable {C : Type u₁} [Category.{v₁} C]

/-- A labelled tower, as a labelled snoc tower. -/
abbrev toLS {n : ℕ} {B : PartOrd.{u}} (t : Tower n B) (L : t.top ⥤ C) : LSTower B n C :=
  ⟨t.top, t.toSnoc, L⟩

/-- **Pullbacks of towers read bottom-up are pullbacks of snoc towers**, up to labelled
isomorphism: the cons recursion `Tower.pull` and the snoc recursion `STower.pull` agree. -/
theorem exists_isIso_toLS_pull : {n : ℕ} → {B B' : PartOrd.{u}} → (G : B' →o B) →
    (t : Tower n B) → (L : t.top ⥤ C) →
    ∃ c : LSTower.Coarsening ((pull G t).toLS ((pullTop G t).monotone.functor ⋙ L))
      ((t.toLS L).pull G), c.IsIso
  | 0, _, _, G, _, L => by
    refine LSTower.exists_isIso_of_nonempty ⟨⟨OrderHom.id, STower.IsCoarsening.id _, rfl⟩⟩
      ⟨⟨OrderHom.id, STower.IsCoarsening.id _, rfl⟩⟩
  | _ + 1, _, _, G, ⟨E, p, t⟩, L => by
    obtain ⟨c₁, hc₁⟩ := exists_isIso_toLS_pull (p.pullSndP G) t L
    obtain ⟨c₂, hc₂⟩ := LSTower.exists_isIso_pull_cons p (t.toLS L) G
    obtain ⟨d₂, -, -⟩ := hc₂
    obtain ⟨d₁, -, -⟩ := hc₁
    exact LSTower.exists_isIso_of_nonempty
      ⟨(c₁.cons (E := PartOrd.of (Bundle.PullTotal p G)) (p.pullback G)).comp d₂⟩
      ⟨c₂.comp (d₁.cons (E := PartOrd.of (Bundle.PullTotal p G)) (p.pullback G))⟩

end Tower

end FCT.Truss
