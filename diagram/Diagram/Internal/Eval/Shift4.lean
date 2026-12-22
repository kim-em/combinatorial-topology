module

public import Diagram.Internal.Eval.Resolve4
public import Diagram.Internal.Eval.GraySesquiI

/-!
# Diagram.Internal.Eval.Shift4 — a model in dimension 4 with non-trivial 4-cells
(PLAN §7.1 K1, `n = 4`)

`Shift4.Obj4` is a Gray-enriched sesquicategory (with the interchanger of 2-cells, `GraySesquiI`)
with one cell in each dimension below 4. Its 4-cells are the translations of `ℕ` (`Shift`), so
two 4-cells with the same boundary need not be equal. Whiskering is the identity, and every
interchanger is the identity; the axioms hold by `rfl`, except the interchange law of 4-cells,
which is commutativity of translations (`Shift.comm`).

* `Shift4.gens4 P v`: the generators of `P`, with the 4-generator `i` the translation by `v i`.
* `Shift4.evalSeq4_apply`, `Shift4.evalCell4_apply`: the value of a list of 4-events, and of a
  resolved checked 4-cell, is the translation by the sum of the values of its generators.
* `Shift4.model4`: a `Model4` for every presentation with no 5-dimensional declarations
  (`No5`, decided by `no5B`).
-/

@[expose] public section

namespace Diagram.Internal.Eval.Shift4

open CategoryTheory Diagram.Internal.Eval

/-- The 1-cells: one. -/
structure Cell1 : Type where
/-- The 2-cells: one. -/
structure Cell2 : Type where
/-- The 3-cells: one. -/
structure Cell3 : Type where

/-- The 4-cells: translations of `ℕ`, composed by composition. -/
def Shift : Type := {f : ℕ → ℕ // ∃ n, ∀ k, f k = k + n}

/-- Composition of translations. -/
def Shift.comp (f g : Shift) : Shift :=
  ⟨g.1 ∘ f.1, by
    obtain ⟨m, hm⟩ := f.2; obtain ⟨n, hn⟩ := g.2
    exact ⟨m + n, fun k => by simp only [Function.comp, hm, hn]; omega⟩⟩

/-- Translations commute. -/
theorem Shift.comm (f g : Shift) : Shift.comp f g = Shift.comp g f := by
  obtain ⟨f, m, hm⟩ := f; obtain ⟨g, n, hn⟩ := g
  refine Subtype.ext (funext fun k => ?_)
  simp only [Shift.comp, Function.comp, hm, hn]; omega

/-- 4-cells between the 3-cell and itself. -/
@[instance_reducible] def catCell3 : Category.{0} Cell3 where
  Hom _ _ := Shift
  id _ := ⟨id, 0, fun _ => rfl⟩
  comp f g := Shift.comp f g

/-- The strict 2-category of the 3- and 4-cells: whiskering is the identity. -/
@[instance_reducible] def bicat : Bicategory.{0, 0} Cell2 where
  Hom _ _ := Cell3
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := catCell3
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := @Iso.refl _ catCell3 _
  leftUnitor _ := @Iso.refl _ catCell3 _
  rightUnitor _ := @Iso.refl _ catCell3 _
  whisker_exchange η θ := Shift.comm _ _

/-- It is strict. -/
theorem bicatStrict : @Bicategory.Strict Cell2 bicat :=
  @Bicategory.Strict.mk Cell2 bicat (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

/-- 2-cells between the 1-cell and itself. -/
instance catCell2 : Category.{0} Cell1 where
  Hom _ _ := Cell2
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The Gray category of the 2-, 3- and 4-cells: every interchanger of 3-cells is the identity. -/
@[instance_reducible] def gray : GrayCategory.{0, 0, 0} Cell1 where
  homBicategory _ _ := bicat
  homStrict _ _ := bicatStrict
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  whiskerLeft₃ _ _ _ _ _ Θ := Θ
  whiskerRight₃ Θ _ := Θ
  interchange _ _ := @Iso.refl _ catCell3 _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerLeft₃_id := by intros; rfl
  whiskerLeft₃_comp := by intros; rfl
  id_whiskerRight₃ := by intros; rfl
  comp_whiskerRight₃ := by intros; rfl
  whiskerLeft₃_whiskerLeft := by intros; rfl
  whiskerLeft₃_whiskerRight := by intros; rfl
  whiskerRight₃_whiskerLeft := by intros; rfl
  whiskerRight₃_whiskerRight := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  id_whiskerLeft₃ := by intros; rfl
  comp_whiskerLeft₃ := by intros; rfl
  whiskerRight₃_id := by intros; rfl
  whiskerRight₃_comp := by intros; rfl
  whisker_assoc₃ := by intros; rfl
  interchange_naturality_left := by intros; rfl
  interchange_naturality_right := by intros; rfl
  interchange_comp_left := by intros; rfl
  interchange_comp_right := by intros; rfl
  whiskerLeft₃_interchange := by intros; rfl
  interchange_whiskerRight_left := by intros; rfl
  whiskerRight₃_interchange := by intros; rfl


/-- The 0-cells: one. -/
structure Obj4 : Type where

/-- 1-cells. -/
instance catObj4 : Category.{0} Obj4 where
  Hom _ _ := Cell1
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The Gray-enriched sesquicategory: whiskering by 1-cells is the identity. -/
instance sesqui : GraySesqui.{0, 0, 0, 0} Obj4 where
  homCat _ _ := catCell2
  homGray _ _ := gray
  wl _ _ _ η := η
  wr η _ := η
  wl₃ _ _ _ _ _ Θ := Θ
  wr₃ Θ _ := Θ
  wl₄ _ _ _ _ _ _ _ α := α
  wr₄ α _ := α
  wl_id := by intros; rfl
  wl_comp := by intros; rfl
  id_wr := by intros; rfl
  comp_wr := by intros; rfl
  id_wl := by intros; rfl
  comp_wl := by intros; rfl
  wr_id := by intros; rfl
  wr_comp := by intros; rfl
  wassoc := by intros; rfl
  wl₃_id := by intros; rfl
  wl₃_comp := by intros; rfl
  id_wr₃ := by intros; rfl
  comp_wr₃ := by intros; rfl
  wl₃_whiskerLeft := by intros; rfl
  wl₃_whiskerRight := by intros; rfl
  wr₃_whiskerLeft := by intros; rfl
  wr₃_whiskerRight := by intros; rfl
  id_wl₃ := by intros; rfl
  comp_wl₃ := by intros; rfl
  wr₃_id := by intros; rfl
  wr₃_comp := by intros; rfl
  wassoc₃ := by intros; rfl
  wl₄_id := by intros; rfl
  wl₄_comp := by intros; rfl
  id_wr₄ := by intros; rfl
  comp_wr₄ := by intros; rfl
  wl₄_whiskerLeft := by intros; rfl
  wl₄_whiskerRight := by intros; rfl
  wr₄_whiskerLeft := by intros; rfl
  wr₄_whiskerRight := by intros; rfl
  wl₄_whiskerLeft₃ := by intros; rfl
  wl₄_whiskerRight₃ := by intros; rfl
  wr₄_whiskerLeft₃ := by intros; rfl
  wr₄_whiskerRight₃ := by intros; rfl
  wl₄_interchange := by intros; rfl
  wr₄_interchange := by intros; rfl
  id_wl₄ := by intros; rfl
  comp_wl₄ := by intros; rfl
  wr₄_id := by intros; rfl
  wr₄_comp := by intros; rfl
  wassoc₄ := by intros; rfl

/-- The interchanger of 2-cells along a 0-cell is the identity. -/
instance sesquiI : GraySesquiI Obj4 where
  ι _ _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  ιL _ _ := @Iso.refl _ catCell3 _
  ιR _ _ _ _ := @Iso.refl _ catCell3 _
  ι_comp_left := by intros; rfl
  ι_comp_right := by intros; rfl
  wl₃_ι := by intros; rfl
  ι_wr_left := by intros; rfl
  wr₃_ι := by intros; rfl


open Diagram.Core Diagram.Internal

/-- The translation by `n`. -/
def shift (n : ℕ) : Shift := ⟨(· + n), n, fun _ => rfl⟩

/-- The generators of a presentation in `Shift4`: every cell below dimension 4 is trivial, and
the 4-generator `i` is the translation by `v i`. -/
def gens4 (P : CheckedPres) (v : Nat → ℕ) : Gens4 P Obj4 where
  obj _ := ⟨⟩
  hom _ _ _ _ := ⟨⟩
  hom2 _ _ _ _ _ _ _ _ _ := ⟨⟩
  hom3 _ _ _ := ⟨⟩
  hom4 i _ _ := shift (v i)

variable {P : CheckedPres} (v : Nat → ℕ) {a b : Nat} {w F : Word} {E : List Event}

/-- A 4-event translates by the value of its generator. -/
theorem evalEv4_apply (hE : seqOK P a b w E) {L : List Ev3} {e : Ev4} (h : ev4OK P a b w E L e)
    (hF : seqApply P w E = F) (k : ℕ) :
    (show Shift from (gens4 P v).evalEv4 hE h hF).1 k = k + v e.2.2.2 := by
  unfold Gens4.evalEv4
  split
  · rfl
  · exact absurd h (by rename_i hd; rintro ⟨d, hd', -⟩; rw [hd] at hd'; cases hd')

/-- **A list of 4-events translates by the sum of the values of its generators.** -/
theorem evalSeq4_apply (hE : seqOK P a b w E) (hF : seqApply P w E = F) :
    (L : List Ev3) → (hL : seq3OK P a b w E L) → (M : List Ev4) → (h : seq4OK P a b w E L M) →
    (k : ℕ) → (show Shift from (gens4 P v).evalSeq4 hE hF L hL M h).1 k =
      k + (M.map fun e => v e.2.2.2).sum
  | _, _, [], _, k => rfl
  | L, hL, e :: M, h, k => by
    show (show Shift from (gens4 P v).evalSeq4 hE hF _ h.1.apply_ok M h.2).1
      ((show Shift from (gens4 P v).evalEv4 hE h.1 hF).1 k) = _
    rw [evalSeq4_apply hE hF _ h.1.apply_ok M h.2, evalEv4_apply]
    simp only [List.map_cons, List.sum_cons]; omega


/-- The presentation has no 5-dimensional declarations. -/
def No5 (P : CheckedPres) : Prop := ∀ k i, bd5 P k i = none

/-- Decide `No5`. -/
def no5B (P : CheckedPres) : Bool :=
  P.pres.gens.all fun g => match g.bdry with
    | some ⟨4, _, _⟩ => false
    | _ => true

theorem no5_of_no5B {P : CheckedPres} (h : no5B P = true) : No5 P := by
  intro k i
  unfold bd5
  rcases hi : P.pres.gens[i]? with _ | g
  · rfl
  · have hm := List.all_eq_true.mp h g (List.mem_of_getElem? hi)
    split
    · rename_i hg
      obtain rfl := Option.some.inj hg
      simp at hm
    · rfl

/-- **A model in dimension 4 with non-trivial 4-cells**, for a presentation with no
5-dimensional declarations: every relation of dimension at most 4 holds, since all cells below
dimension 4 are trivial. -/
def model4 (P : CheckedPres) (v : Nat → ℕ) (h5 : No5 P) : Model4 P Obj4 where
  toGens4 := gens4 P v
  rel1 _ _ _ _ := rfl
  rel2 _ _ _ _ _ _ _ _ _ := rfl
  rel3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  rel4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  eq5 k i _ _ h := absurd (h.symm.trans (h5 k i)) (by simp)

/-- The value of a resolved checked 4-cell is the translation by the sum of the values of its
4-events. -/
theorem evalCell4_apply {S T : Diag 3} {c : Cell P 4 S T} (r : Resolution4 c) (k : ℕ) :
    (show Shift from evalCell4 (gens4 P v) r).1 k = k + (r.M.map fun e => v e.2.2.2).sum :=
  evalSeq4_apply v _ _ _ _ _ _ k

end Diagram.Internal.Eval.Shift4
