module

public import FCT.Tangle.PullMaps

/-!
# Globular identities (Wei Thm 4.16)

In a boundary globular tower over a point, the fibre of the upper levels over the `e`-end of a
cell of level `n + 1` does not depend on the cell, up to normal form; in a normal boundary
globular tower it does not depend on the cell at all, up to labelled isomorphism (Wei's thesis
Thm 4.16; TT `ArrowGlobularityIdentities.lean` `boundary_identities_normalise`,
`boundary_identities_raw`; statements only).  Wei states the theorem for the iterated source and
target fibres (`iterateBottom`), which are the fibres over the end sections at the cells
`endpointPath signs`; here the statement is for every cell of level `n`.

The proof has two parts.  Over an arrow `x ≤ y` of the base, a coarsening of the pulled-back
family to a constant family gives coarsenings of both end fibres to its fibre, so both have its
normal form (`LocallyTrivial.sameNF_fibre`); an isomorphism to a constant family gives
isomorphisms (`LocallyRawTrivial.isom_fibre`).  And every total poset of a fibrewise open tower
over a point is connected by its face order: an equivalence relation containing the order is
total (`STower.rel_of_le`), since within a 1-truss frame neighbours are face-comparable and end
sections lift the order of the base.

## Main declarations

* `LSTower.Isom` (labelled isomorphism), `LSTower.SameNF` (isomorphic normal forms), both
  equivalence relations, with `Isom.pull`, `sameNF_of_coarsening`.
* `pointAt x`, the point `x` as a map from the point; `LSTower.fibre A x := A.pull (pointAt x)`,
  with `isom_fibre_pull` and `IsConst.exists_isom_fibre`.
* `LSTower.LocallyRawTrivial.isom_fibre`, `LSTower.LocallyTrivial.sameNF_fibre`.
* `OneTrussStr.rel_of_le`, `Bundle.rel_of_le_fibre`, **`STower.rel_of_le`** (Wei
  `tower_total_const`).
* **`LSTower.boundary_identities`** and **`LSTower.boundary_identities_raw`** (Thm 4.16).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Connectivity of towers over a point -/

namespace OneTrussStr

variable {T : Type*} [PartialOrder T]

/-- **A 1-truss is connected by its face order**: an equivalence relation containing the face
order is total.  Frame neighbours are face-comparable. -/
theorem rel_of_le (X : OneTrussStr T) {r : T → T → Prop} (hr : Equivalence r) (hle : ∀ a b, a ≤ b → r a b)
    (a b : T) : r a b := by
  have key : ∀ a, X.FLE a X.fmax → r a X.fmax :=
    X.fLE_induction (hr.refl _) fun a c hac _ hc => by
      rcases (X.lt_or_gt_iff_fAdj a c).2 (Or.inl hac) with h | h
      · exact hr.trans (hle _ _ h.le) hc
      · exact hr.trans (hr.symm (hle _ _ h.le)) hc
  exact hr.trans (key a (X.fLE_fmax a)) (hr.symm (key b (X.fLE_fmax b)))

end OneTrussStr

/-- **Cells in a common fibre are related** by every equivalence relation containing the order. -/
theorem Bundle.rel_of_le_fibre {X E : Type*} [PartialOrder X] [PartialOrder E] (p : Bundle X E)
    {r : E → E → Prop} (hr : Equivalence r) (hle : ∀ a b, a ≤ b → r a b) {f g : E}
    (h : p.proj f = p.proj g) : r f g :=
  (p.fibre (p.proj g)).rel_of_le (r := fun a b => r a.1 b.1)
    ⟨fun _ => hr.refl _, hr.symm, hr.trans⟩ (fun _ _ hab => hle _ _ hab) ⟨f, h⟩ ⟨g, rfl⟩

/-- **Towers over a point are connected** (Wei `tower_total_const`): on the top total poset of a
fibrewise open tower over a point, an equivalence relation containing the order is total.  The
end section of the top bundle lifts the order of the base, and each cell is related to the end
of its fibre. -/
theorem STower.rel_of_le : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower pointPoset.{u} n F),
    T.IsFibOpen → ∀ {r : F → F → Prop}, Equivalence r → (∀ a b, a ≤ b → r a b) →
      ∀ a b, r a b
  | 0, _, base, _, _, hr, _, a, b => by
    obtain rfl : a = b := Subsingleton.elim _ _
    exact hr.refl a
  | _ + 1, _, snoc T p, hT, r, hr, hle, a, b => by
    let s := p.endSec hT.2 .lower
    have hs := rel_of_le T hT.1 (r := fun x y => r (s x) (s y))
      ⟨fun _ => hr.refl _, hr.symm, hr.trans⟩ (fun _ _ h => hle _ _ (s.monotone h))
    have ha := p.rel_of_le_fibre hr hle (f := a) (g := s (p.proj a)) (Bundle.proj_endSec _).symm
    have hb := p.rel_of_le_fibre hr hle (f := b) (g := s (p.proj b)) (Bundle.proj_endSec _).symm
    exact hr.trans ha (hr.trans (hs _ _) (hr.symm hb))

/-- The point `x`, as a map from the point. -/
def pointAt {E : PartOrd.{u}} (x : E) : pointPoset.{u} →o E := ⟨fun _ => x, fun _ _ _ => le_rfl⟩

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C] {k : ℕ}

/-! ### Isomorphism and sameness of normal forms -/

section Rel

variable {E : PartOrd.{u}}

/-- Labelled towers are **isomorphic**. -/
def Isom (A D : LSTower E k C) : Prop := ∃ c : Coarsening A D, c.IsIso

/-- Labelled towers have **isomorphic normal forms**. -/
def SameNF (A D : LSTower E k C) : Prop :=
  ∀ R : Out A, IsTop R → ∀ R' : Out D, IsTop R' → Isom R.tgt R'.tgt

variable {A D W : LSTower E k C}

/-- Coarsenings in both directions are inverse isomorphisms (`Coarsening.eq_id`). -/
lemma Isom.of_coarsenings (c : Coarsening A D) (d : Coarsening D A) : Isom A D :=
  ⟨c, d, Coarsening.eq_id _, Coarsening.eq_id _⟩

lemma Isom.refl (A : LSTower E k C) : Isom A A := ⟨_, Coarsening.isIso_id A⟩

lemma Isom.symm : Isom A D → Isom D A := fun ⟨_, hc⟩ => hc.exists_inv

lemma Isom.trans : Isom A D → Isom D W → Isom A W := fun ⟨_, hc⟩ ⟨_, hd⟩ => ⟨_, hc.comp hd⟩

/-- **Isomorphisms pull back.** -/
lemma Isom.pull {E' : PartOrd.{u}} (h : Isom A D) (G : E' →o E) : Isom (A.pull G) (D.pull G) := by
  obtain ⟨c, d, -, -⟩ := h
  obtain ⟨c', -⟩ := c.exists_pull G
  obtain ⟨d', -⟩ := d.exists_pull G
  exact Isom.of_coarsenings c' d'

/-- **Refinements have the normal form of their coarsenings** (`exists_isIso_of_coarsening`). -/
lemma sameNF_of_coarsening (c : Coarsening A D) : SameNF A D := fun _ hR _ hR' => by
  obtain ⟨h, ⟨-, hh⟩, -⟩ := exists_isIso_of_coarsening c hR hR'
  exact ⟨h, hh⟩

lemma Isom.sameNF : Isom A D → SameNF A D := fun ⟨c, _⟩ => sameNF_of_coarsening c

lemma SameNF.refl (A : LSTower E k C) : SameNF A A := fun _ hR _ hR' => by
  obtain ⟨h, ⟨-, hh⟩, -⟩ := existsUnique_iso_of_isTop hR hR'
  exact ⟨h, hh⟩

lemma SameNF.symm (h : SameNF A D) : SameNF D A := fun _ hR _ hR' => (h _ hR' _ hR).symm

lemma SameNF.trans (h : SameNF A D) (h' : SameNF D W) : SameNF A W := fun _ hR _ hR'' => by
  obtain ⟨R', hR'⟩ := exists_isTop' D
  exact (h _ hR _ hR').trans (h' _ hR' _ hR'')

end Rel

/-! ### Fibres -/

section Fibre

variable {E E' : PartOrd.{u}}

/-- **The fibre** of a family over the point `x` of its base. -/
abbrev fibre (A : LSTower E k C) (x : E) : LSTower pointPoset.{u} k C := A.pull (pointAt x)

/-- The fibre of a pullback is the fibre over the image point. -/
lemma isom_fibre_pull (A : LSTower E k C) (G : E' →o E) (z : E') :
    Isom ((A.pull G).fibre z) (A.fibre (G z)) :=
  exists_pullComp A G (pointAt z)

/-- The fibres of a constant family are its fibre. -/
lemma isom_const_fibre (F : LSTower pointPoset.{u} k C) (E : PartOrd.{u}) (x : E) :
    Isom ((F.const E).fibre x) F := by
  have h := exists_pullComp F (toPoint E) (pointAt x)
  have e : (toPoint E).comp (pointAt x) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)
  rw [e] at h
  exact Isom.trans h (exists_pullId F)

/-- The fibres of a constant family are isomorphic to a common tower. -/
lemma IsConst.exists_isom_fibre {A : LSTower E k C} (hA : A.IsConst) :
    ∃ F : LSTower pointPoset.{u} k C, ∀ x, Isom (A.fibre x) F := by
  obtain ⟨F, c, hc⟩ := hA
  exact ⟨F, fun x => (Isom.pull ⟨c, hc⟩ (pointAt x)).trans (isom_const_fibre F E x)⟩

variable {U : LSTower E k C} {x y : E} {h : x ≤ y}

/-- The end fibres of the pullback along an arrow are the fibres over its ends. -/
lemma isom_fibre_arrow_zero (U : LSTower E k C) (h : x ≤ y) :
    Isom ((U.pull (arrowMap h)).fibre ⟨0⟩) (U.fibre x) :=
  isom_fibre_pull U (arrowMap h) ⟨0⟩

lemma isom_fibre_arrow_one (U : LSTower E k C) (h : x ≤ y) :
    Isom ((U.pull (arrowMap h)).fibre ⟨1⟩) (U.fibre y) :=
  isom_fibre_pull U (arrowMap h) ⟨1⟩

/-- **Over a locally raw trivial arrow the end fibres are isomorphic.** -/
theorem LocallyRawTrivial.isom_fibre (hr : U.LocallyRawTrivial h) :
    Isom (U.fibre x) (U.fibre y) := by
  obtain ⟨F, hF⟩ := IsConst.exists_isom_fibre hr
  exact ((isom_fibre_arrow_zero U h).symm.trans (hF _)).trans
    ((isom_fibre_arrow_one U h).symm.trans (hF _)).symm

/-- **Over a locally trivial arrow the end fibres have isomorphic normal forms.**  Only the
coarsening to a constant family is used, not its terminality: its pullbacks to the ends are
coarsenings of the end fibres to a common tower. -/
theorem LocallyTrivial.sameNF_fibre (ht : U.LocallyTrivial h) :
    SameNF (U.fibre x) (U.fibre y) := by
  obtain ⟨R, -, hc⟩ := ht
  obtain ⟨F, hF⟩ := IsConst.exists_isom_fibre hc
  have key : ∀ i : arrowPoset.{u}, SameNF ((U.pull (arrowMap h)).fibre i) F := fun i => by
    obtain ⟨c, -⟩ := R.map.exists_pull (pointAt i)
    exact (sameNF_of_coarsening c).trans (hF i).sameNF
  exact ((isom_fibre_arrow_zero U h).symm.sameNF.trans (key _)).trans
    ((isom_fibre_arrow_one U h).symm.sameNF.trans (key _)).symm

end Fibre

/-! ### Thm 4.16 -/

section Identities

variable {n : ℕ} {A : LSTower pointPoset.{u} (n + 1 + k) C}

lemma isFibOpen_lowerPart_lower (hA : A.tower.IsFibOpen) :
    (STower.lowerPart k A.tower).lower.IsFibOpen := by
  have h := hA.lowerPart (k := k)
  rw [← STower.snoc_unsnoc (STower.lowerPart k A.tower)] at h
  exact h.1

/-- **Globular identities, normalised** (Wei Thm 4.16, `boundary_identities_normalise`): in a
tower over a point that is boundary globular at level `n + 1`, the upper `k` levels over the
`e`-ends of any two cells of level `n` have isomorphic normal forms. -/
theorem boundary_identities (hA : A.tower.IsFibOpen) (hb : BoundaryAt n k A hA) (e : FrameEnd)
    (a b : (STower.lowerPart k A.tower).lowerTop) :
    SameNF ((upperPart k A).fibre (STower.sideSec e n k A.tower hA a))
      ((upperPart k A).fibre (STower.sideSec e n k A.tower hA b)) :=
  STower.rel_of_le _ (isFibOpen_lowerPart_lower hA)
    (r := fun a b => SameNF ((upperPart k A).fibre (STower.sideSec e n k A.tower hA a))
      ((upperPart k A).fibre (STower.sideSec e n k A.tower hA b)))
    ⟨fun _ => SameNF.refl _, SameNF.symm, SameNF.trans⟩
    (fun _ _ h => (hb e h).sameNF_fibre) a b

/-- **Globular identities, raw** (Wei Thm 4.16, `boundary_identities_raw`): in a normal tower over
a point that is boundary globular at level `n + 1`, the upper `k` levels over the `e`-ends of any
two cells of level `n` are isomorphic. -/
theorem boundary_identities_raw (hA : A.tower.IsFibOpen) (hn : A.IsNormal)
    (hb : BoundaryAt n k A hA) (e : FrameEnd) (a b : (STower.lowerPart k A.tower).lowerTop) :
    Isom ((upperPart k A).fibre (STower.sideSec e n k A.tower hA a))
      ((upperPart k A).fibre (STower.sideSec e n k A.tower hA b)) :=
  STower.rel_of_le _ (isFibOpen_lowerPart_lower hA)
    (r := fun a b => Isom ((upperPart k A).fibre (STower.sideSec e n k A.tower hA a))
      ((upperPart k A).fibre (STower.sideSec e n k A.tower hA b)))
    ⟨fun _ => Isom.refl _, Isom.symm, Isom.trans⟩
    (fun _ _ h => (boundaryRawAt_of_boundaryAt hA hn hb e h).isom_fibre) a b

end Identities

end LSTower

end FCT.Truss
