module

public import FCT.Truss.Scaffold
public import FCT.Truss.BundleFunctor
public import FCT.Geometry.ClosedBundle
public import Mathlib.Order.Extension.Linear
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Sections and spacers over a flag of the base, as chains of the total poset

The scaffold order of `FCT.Truss.Scaffold` (DD Lemmas 2.115, 2.121) is stated for a 1-truss
bundle over a simplex `Fin (l + 1)`.  To use it in the total poset of a bundle `p : Bundle B E`,
this file restricts `p` along a **flag** `G : Fin (l + 1) ↪o B`, a chain of the base listed in
order (`Bundle.overFlag`), and reads its sections and spacers as finite chains of `E` over the
range of `G` (`Section.carrier`, `Spacer.carrier`).

* `chainEnum`: the elements of a finite chain of a partial order, listed in order.
* `Bundle.overFlag p G`, with `flag_le_iff` (the total poset embeds in `E`).
* **Dictionary.** A section is a chain of `E` with exactly one element over each point of the
  flag (`exists_section_carrier_eq`); a spacer is a chain over the flag with one element more
  (`exists_spacer_carrier_eq`, using that a monotone surjection `[l + 1] → [l]` is a degeneracy).
  Spacers are determined by their carriers (`Spacer.carrier_injective`).
* **Scaffold facts on carriers.**  The bottom and top sections are the fibrewise frame ends
  (`carrier_botSection`, `carrier_topSection`); a spacer is the union of its two boundary
  sections (`Spacer.carrier_eq_union`); a frame-first element of a spacer lies in its lower
  section (`Spacer.mem_lower_of_eq_fmin`) and a frame-last one in its upper section
  (`Spacer.mem_upper_of_eq_fmax`); a spacer meets every earlier spacer inside its lower
  section (`Spacer.inter_subset_lower`, the side step of the shelling in the proof of DD Lemma 3.27).
-/

@[expose] public section

noncomputable section

namespace FCT.Truss

open Finset

universe u w

/-! ### Enumerating a finite chain -/

section ChainEnum

variable {E : Type u} [PartialOrder E]

/-- An element of `E`, read in a linear extension of its order. -/
def toLin (a : E) : LinearExtension E := a

/-- An element of a linear extension of `E`, read in `E`. -/
def ofLin (a : LinearExtension E) : E := a

omit [PartialOrder E] in
@[simp] lemma ofLin_toLin (a : E) : ofLin (toLin a) = a := rfl

omit [PartialOrder E] in
lemma toLin_injective : Function.Injective (toLin (E := E)) := fun _ _ h => h

/-- A finite set of `E`, read in a linear extension of its order. -/
def toLinFinset (σ : Finset E) : Finset (LinearExtension E) := σ.map ⟨toLin, toLin_injective⟩

omit [PartialOrder E] in
lemma card_toLinFinset (σ : Finset E) : (toLinFinset σ).card = σ.card := card_map _

omit [PartialOrder E] in
lemma mem_toLinFinset {σ : Finset E} {a : LinearExtension E} :
    a ∈ toLinFinset σ ↔ ofLin a ∈ σ := by
  simp only [toLinFinset, mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun h => ⟨ofLin a, h, rfl⟩⟩

/-- The elements of a finite chain, listed in increasing order (through a linear extension). -/
def chainEnum (σ : Finset E) : Fin σ.card → E :=
  fun i => ofLin ((toLinFinset σ).orderEmbOfFin (card_toLinFinset σ) i)

lemma chainEnum_mem (σ : Finset E) (i : Fin σ.card) : chainEnum σ i ∈ σ :=
  mem_toLinFinset.1 ((toLinFinset σ).orderEmbOfFin_mem (card_toLinFinset σ) i)

lemma toLin_lt {a b : E} (h : a < b) : toLin a < toLin b :=
  lt_of_le_of_ne (toLinearExtension.monotone h.le) (fun e => h.ne (toLin_injective e))

lemma chainEnum_strictMono {σ : Finset E} (hσ : IsChain (· ≤ ·) (σ : Set E)) :
    StrictMono (chainEnum σ) := by
  intro i j hij
  have hlt := ((toLinFinset σ).orderEmbOfFin (card_toLinFinset σ)).strictMono hij
  have hi := chainEnum_mem σ i
  have hj := chainEnum_mem σ j
  have hne : chainEnum σ i ≠ chainEnum σ j := fun e => hlt.ne e
  rcases hσ hi hj hne with h | h
  · exact lt_of_le_of_ne h hne
  · exact absurd (toLin_lt (lt_of_le_of_ne h hne.symm)) (not_lt.2 hlt.le)

lemma image_chainEnum [DecidableEq E] (σ : Finset E) : univ.image (chainEnum σ) = σ := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact chainEnum_mem σ i
  · have hinj : Function.Injective (chainEnum σ) := fun i j e =>
      ((toLinFinset σ).orderEmbOfFin (card_toLinFinset σ)).injective e
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Two strictly monotone enumerations of the same finite set agree. -/
lemma eq_of_strictMono_of_image_eq [DecidableEq E] {k : ℕ} {f g : Fin k → E} (hf : StrictMono f)
    (hg : StrictMono g) (h : univ.image f = univ.image g) : f = g := by
  set s := toLinFinset (univ.image f)
  have hs : s.card = k := by
    rw [card_toLinFinset, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have hf' : StrictMono (fun i => toLin (f i)) := fun i j hij => toLin_lt (hf hij)
  have hg' : StrictMono (fun i => toLin (g i)) := fun i j hij => toLin_lt (hg hij)
  have e₁ := orderEmbOfFin_unique hs (f := fun i => toLin (f i))
    (fun i => mem_toLinFinset.2 (mem_image_of_mem f (mem_univ i))) hf'
  have e₂ := orderEmbOfFin_unique hs (f := fun i => toLin (g i))
    (fun i => mem_toLinFinset.2 (by rw [h]; exact mem_image_of_mem g (mem_univ i))) hg'
  funext i
  exact toLin_injective (congrFun (e₁.trans e₂.symm) i)

end ChainEnum

/-! ### A monotone surjection `[l + 1] → [l]` is a degeneracy -/

lemma exists_eq_predAbove {l : ℕ} (g : Fin (l + 2) → Fin (l + 1)) (hg : Monotone g)
    (hs : Function.Surjective g) : ∃ j : Fin (l + 1), ∀ k, g k = j.predAbove k := by
  let θ : SimplexCategory.mk (l + 1) ⟶ SimplexCategory.mk l := SimplexCategory.mkHom ⟨g, hg⟩
  have : CategoryTheory.Epi θ := SimplexCategory.epi_iff_surjective.2 hs
  obtain ⟨j, hj⟩ := SimplexCategory.eq_σ_of_epi θ
  refine ⟨j, fun k => ?_⟩
  have := congrArg (fun φ => φ.toOrderHom k) hj
  simpa [θ, SimplexCategory.σ] using this

/-- A monotone surjection of `Fin (l + 1)` onto itself is the identity. -/
lemma eq_id_of_monotone_surjective {l : ℕ} (g : Fin (l + 1) → Fin (l + 1)) (hg : Monotone g)
    (hs : Function.Surjective g) : g = id := by
  have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hs
  have hsm : StrictMono g := hg.strictMono_of_injective hinj
  have e₁ := orderEmbOfFin_unique (s := (univ : Finset (Fin (l + 1)))) (k := l + 1)
    (by simp) (f := g) (fun _ => mem_univ _) hsm
  have e₂ := orderEmbOfFin_unique (s := (univ : Finset (Fin (l + 1)))) (k := l + 1)
    (by simp) (f := id) (fun _ => mem_univ _) strictMono_id
  exact e₁.trans e₂.symm

namespace Bundle

/-! ### Restriction along a flag -/

section Flag

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)
  {l : ℕ} (G : Fin (l + 1) ↪o B)

/-- The total poset of the restriction along a flag: pairs `(i, e)` with `G i = p e`. -/
abbrev FlagTotal : Type u := {z : Fin (l + 1) × E // G z.1 = p.proj z.2}

/-- The fibre of the restriction over `i` is the fibre of `p` over `G i`. -/
def flagFibreIso (i : Fin (l + 1)) :
    {z : FlagTotal p G // z.1.1 = i} ≃o {e : E // p.proj e = G i} where
  toFun z := ⟨z.1.1.2, z.1.2.symm.trans (congrArg G z.2)⟩
  invFun a := ⟨⟨(i, a.1), a.2.symm⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨y, e⟩, h⟩, rfl⟩; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨y, e⟩, h⟩, rfl⟩ ⟨⟨⟨y', e'⟩, h'⟩, hy⟩
    obtain rfl : y' = y := hy
    exact ⟨fun h => ⟨le_rfl, h⟩, fun h => h.2⟩

/-- **The restriction of a bundle along a flag** `G : [l] ↪ B`. -/
def overFlag : Bundle (Fin (l + 1)) (FlagTotal p G) where
  proj := ⟨fun z => z.1.1, fun _ _ h => h.1⟩
  fibre i := (p.fibre (G i)).ofOrderIso (flagFibreIso p G i)
  arrow {i j} h := by
    refine ((p.arrow (G.monotone h)).comap (flagFibreIso p G i)
      (flagFibreIso p G j)).congr ?_
    rintro ⟨⟨⟨_, a⟩, ha⟩, rfl⟩ ⟨⟨⟨_, b⟩, hb⟩, rfl⟩
    exact ⟨fun r => ⟨h, r⟩, fun r => r.2⟩

variable {p G}

lemma flag_le_iff {z z' : FlagTotal p G} : z ≤ z' ↔ z.1.2 ≤ z'.1.2 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← G.le_iff_le, z.2, z'.2]
  exact p.proj.monotone h

lemma flag_lt_iff {z z' : FlagTotal p G} : z < z' ↔ z.1.2 < z'.1.2 := by
  simp only [lt_iff_le_not_ge, flag_le_iff]

lemma flag_ext {z z' : FlagTotal p G} (h : z.1.2 = z'.1.2) : z = z' := by
  have : z.1.1 = z'.1.1 := G.injective (by rw [z.2, z'.2, h])
  exact Subtype.ext (Prod.ext this h)

@[simp] lemma overFlag_proj (z : FlagTotal p G) : (p.overFlag G).proj z = z.1.1 := rfl

/-- The frame order of a fibre of the restriction is that of the fibre of `p`. -/
lemma overFlag_fLE {i : Fin (l + 1)} {a b : {z : FlagTotal p G // (p.overFlag G).proj z = i}} :
    ((p.overFlag G).fibre i).FLE a b ↔ (p.fibre (G i)).FLE (flagFibreIso p G i a)
      (flagFibreIso p G i b) := Iff.rfl

lemma overFlag_fLT {i : Fin (l + 1)} {a b : {z : FlagTotal p G // (p.overFlag G).proj z = i}} :
    ((p.overFlag G).fibre i).FLT a b ↔ (p.fibre (G i)).FLT (flagFibreIso p G i a)
      (flagFibreIso p G i b) := Iff.rfl

/-! ### Carriers -/

variable [DecidableEq E]

namespace Section

/-- The **carrier** of a section of the restriction: a chain of `E` over the flag. -/
def carrier (K : (p.overFlag G).Section) : Finset E := univ.image fun i => (K.val i).1.2

omit [DecidableEq E] in
lemma fst_val (K : (p.overFlag G).Section) (i : Fin (l + 1)) : (K.val i).1.1 = i := K.proj_val i

omit [DecidableEq E] in
lemma proj_snd_val (K : (p.overFlag G).Section) (i : Fin (l + 1)) :
    p.proj (K.val i).1.2 = G i := by
  rw [← (K.val i).2, K.fst_val]

lemma mem_carrier {K : (p.overFlag G).Section} {y : E} :
    y ∈ K.carrier ↔ ∃ i, (K.val i).1.2 = y := by
  simp [carrier]

lemma eq_of_mem_carrier {K : (p.overFlag G).Section} {y : E} (hy : y ∈ K.carrier) {i}
    (hi : p.proj y = G i) : y = (K.val i).1.2 := by
  obtain ⟨i', rfl⟩ := mem_carrier.1 hy
  obtain rfl : i' = i := G.injective (by rw [← proj_snd_val K i', hi])
  rfl

omit [DecidableEq E] in
lemma snd_strictMono (K : (p.overFlag G).Section) : StrictMono fun i => (K.val i).1.2 :=
  fun _ _ h => flag_lt_iff.1 (K.strictMono h)

lemma card_carrier (K : (p.overFlag G).Section) : K.carrier.card = l + 1 := by
  rw [carrier, card_image_of_injective _ K.snd_strictMono.injective, card_univ, Fintype.card_fin]

lemma isChain_carrier (K : (p.overFlag G).Section) : IsChain (· ≤ ·) (K.carrier : Set E) := by
  rintro _ ha _ hb -
  obtain ⟨i, rfl⟩ := mem_carrier.1 ha
  obtain ⟨j, rfl⟩ := mem_carrier.1 hb
  rcases le_total i j with h | h
  · exact Or.inl (K.snd_strictMono.monotone h)
  · exact Or.inr (K.snd_strictMono.monotone h)

lemma proj_mem_carrier {K : (p.overFlag G).Section} {y : E} (hy : y ∈ K.carrier) :
    ∃ i, p.proj y = G i := by
  obtain ⟨i, rfl⟩ := mem_carrier.1 hy
  exact ⟨i, proj_snd_val K i⟩

lemma carrier_injective : Function.Injective (carrier (p := p) (G := G)) := by
  intro K K' h
  refine Section.ext (funext fun i => flag_ext ?_)
  have hy : (K.val i).1.2 ∈ K'.carrier := h ▸ mem_carrier.2 ⟨i, rfl⟩
  exact eq_of_mem_carrier hy (proj_snd_val K i)

end Section

namespace Spacer

/-- The **carrier** of a spacer of the restriction: a chain of `E` over the flag with one
element more. -/
def carrier (L : (p.overFlag G).Spacer) : Finset E := univ.image fun k => (L.val k).1.2

omit [DecidableEq E] in
lemma fst_val (L : (p.overFlag G).Spacer) (k : Fin (l + 2)) : (L.val k).1.1 = L.j.predAbove k :=
  L.proj_val k

omit [DecidableEq E] in
lemma proj_snd_val (L : (p.overFlag G).Spacer) (k : Fin (l + 2)) :
    p.proj (L.val k).1.2 = G (L.j.predAbove k) := by
  rw [← (L.val k).2, L.fst_val]

lemma mem_carrier {L : (p.overFlag G).Spacer} {y : E} :
    y ∈ L.carrier ↔ ∃ k, (L.val k).1.2 = y := by
  simp [carrier]

omit [DecidableEq E] in
lemma snd_strictMono (L : (p.overFlag G).Spacer) : StrictMono fun k => (L.val k).1.2 :=
  fun _ _ h => flag_lt_iff.1 (L.mono h)

lemma card_carrier (L : (p.overFlag G).Spacer) : L.carrier.card = l + 2 := by
  rw [carrier, card_image_of_injective _ L.snd_strictMono.injective, card_univ, Fintype.card_fin]

lemma isChain_carrier (L : (p.overFlag G).Spacer) : IsChain (· ≤ ·) (L.carrier : Set E) := by
  rintro _ ha _ hb -
  obtain ⟨i, rfl⟩ := mem_carrier.1 ha
  obtain ⟨j, rfl⟩ := mem_carrier.1 hb
  rcases le_total i j with h | h
  · exact Or.inl (L.snd_strictMono.monotone h)
  · exact Or.inr (L.snd_strictMono.monotone h)

lemma proj_mem_carrier {L : (p.overFlag G).Spacer} {y : E} (hy : y ∈ L.carrier) :
    ∃ i, p.proj y = G i := by
  obtain ⟨k, rfl⟩ := mem_carrier.1 hy
  exact ⟨_, proj_snd_val L k⟩

lemma faceSucc_carrier_subset (L : (p.overFlag G).Spacer) : L.faceSucc.carrier ⊆ L.carrier := by
  intro y hy
  obtain ⟨i, rfl⟩ := Section.mem_carrier.1 hy
  exact mem_carrier.2 ⟨_, rfl⟩

lemma faceCast_carrier_subset (L : (p.overFlag G).Spacer) : L.faceCast.carrier ⊆ L.carrier := by
  intro y hy
  obtain ⟨i, rfl⟩ := Section.mem_carrier.1 hy
  exact mem_carrier.2 ⟨_, rfl⟩

lemma lower_carrier_subset (L : (p.overFlag G).Spacer) : L.lower.carrier ⊆ L.carrier := by
  unfold lower; split_ifs
  · exact L.faceSucc_carrier_subset
  · exact L.faceCast_carrier_subset

lemma upper_carrier_subset (L : (p.overFlag G).Spacer) : L.upper.carrier ⊆ L.carrier := by
  unfold upper; split_ifs
  · exact L.faceCast_carrier_subset
  · exact L.faceSucc_carrier_subset

/-- **A spacer is the union of its two faces over its degenerate point.** -/
lemma carrier_eq_faces (L : (p.overFlag G).Spacer) :
    L.carrier = L.faceSucc.carrier ∪ L.faceCast.carrier := by
  refine subset_antisymm (fun y hy => ?_)
    (union_subset L.faceSucc_carrier_subset L.faceCast_carrier_subset)
  obtain ⟨k, rfl⟩ := mem_carrier.1 hy
  by_cases hk : k = L.j.succ
  · refine mem_union_right _ (Section.mem_carrier.2 ⟨L.j, ?_⟩)
    rw [faceCast_val_j, hk]
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
    refine mem_union_left _ (Section.mem_carrier.2 ⟨i, ?_⟩)
    change (L.val _).1.2 = _
    rw [hi]

lemma carrier_eq_union (L : (p.overFlag G).Spacer) :
    L.carrier = L.lower.carrier ∪ L.upper.carrier := by
  rw [carrier_eq_faces]
  unfold lower upper; split_ifs
  · rfl
  · exact union_comm _ _

omit [DecidableEq E] in
/-- The lower and upper sections agree away from the degenerate point. -/
lemma lower_val_eq_upper_val (L : (p.overFlag G).Spacer) {i : Fin (l + 1)} (hi : i ≠ L.j) :
    L.lower.val i = L.upper.val i := by
  unfold lower upper; split_ifs
  · exact (faceCast_val_of_ne L hi).symm
  · exact faceCast_val_of_ne L hi

omit [DecidableEq E] in
/-- Over the degenerate point the lower boundary is frame-smaller. -/
lemma lower_fLT_upper (L : (p.overFlag G).Spacer) :
    ((p.overFlag G).fibre L.j).FLT (L.lower.pt L.j) (L.upper.pt L.j) := by
  obtain ⟨i, hoff, hc⟩ := L.lower_isSucc_upper
  have : i = L.j := by
    by_contra hne
    exact L.lower_val_ne_upper_val (hoff L.j (Ne.symm hne)).symm
  subst this
  exact OneTrussStr.fLT_of_fCov _ hc

/-- An element of a spacer over a point other than the degenerate one lies in both boundary
sections. -/
lemma mem_lower_of_ne (L : (p.overFlag G).Spacer) {y : E} (hy : y ∈ L.carrier) {i}
    (hi : p.proj y = G i) (hij : i ≠ L.j) : y ∈ L.lower.carrier ∧ y ∈ L.upper.carrier := by
  rw [carrier_eq_union] at hy
  rcases mem_union.1 hy with h | h
  · refine ⟨h, ?_⟩
    rw [Section.eq_of_mem_carrier h hi, lower_val_eq_upper_val L hij]
    exact Section.mem_carrier.2 ⟨i, rfl⟩
  · refine ⟨?_, h⟩
    rw [Section.eq_of_mem_carrier h hi, ← lower_val_eq_upper_val L hij]
    exact Section.mem_carrier.2 ⟨i, rfl⟩

lemma carrier_injective : Function.Injective (carrier (p := p) (G := G)) := by
  intro L L' h
  have hv : (fun k => (L.val k).1.2) = fun k => (L'.val k).1.2 :=
    eq_of_strictMono_of_image_eq L.snd_strictMono L'.snd_strictMono h
  have hval : L.val = L'.val := funext fun k => flag_ext (congrFun hv k)
  have hpa : ∀ k, L.j.predAbove k = L'.j.predAbove k := fun k => by
    rw [← fst_val L k, ← fst_val L' k, hval]
  have hj : L.j = L'.j := by
    have h₁ := hpa L.j.castSucc
    have h₂ := hpa L.j.succ
    rw [Fin.ext_iff, val_predAbove, val_predAbove] at h₁ h₂
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    ext
    split_ifs at h₁ h₂ <;> omega
  exact ext' hj hval

end Spacer

/-! ### The dictionary -/

/-- **Chains with one element over each point of the flag are sections.** -/
theorem exists_section_carrier_eq {σ : Finset E} (hσ : IsChain (· ≤ ·) (σ : Set E))
    (hcard : σ.card = l + 1) (himg : ∀ y ∈ σ, ∃ i, p.proj y = G i)
    (hsurj : ∀ i, ∃ y ∈ σ, p.proj y = G i) :
    ∃ K : (p.overFlag G).Section, K.carrier = σ := by
  set f : Fin (l + 1) → E := fun i => chainEnum σ (Fin.cast hcard.symm i)
  have hf : StrictMono f := (chainEnum_strictMono hσ).comp (Fin.cast_strictMono _)
  have hfm (i) : f i ∈ σ := chainEnum_mem σ _
  choose g hg using fun i => himg (f i) (hfm i)
  have hgm : Monotone g := fun i j hij => G.le_iff_le.1 (by
    rw [← hg i, ← hg j]; exact p.proj.monotone (hf.monotone hij))
  have hgs : Function.Surjective g := by
    intro i
    obtain ⟨y, hy, hyi⟩ := hsurj i
    have himf : univ.image f = σ := by
      rw [← image_chainEnum σ]
      ext x
      simp only [mem_image, mem_univ, true_and, f]
      exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast hcard a, by simpa using ha⟩⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 (himf ▸ hy)
    exact ⟨k, G.injective ((hg k).symm.trans hyi)⟩
  have hid := eq_id_of_monotone_surjective g hgm hgs
  refine ⟨⟨fun i => ⟨(i, f i), by show G i = p.proj (f i); rw [hg i, hid]; rfl⟩, fun i => rfl,
    fun i j hij => flag_le_iff.2 (hf.monotone hij)⟩, ?_⟩
  rw [Section.carrier, ← image_chainEnum σ]
  ext x
  simp only [mem_image, mem_univ, true_and, f]
  exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast hcard a, by simpa using ha⟩⟩

/-- **Chains over the flag with one element more are spacers.** -/
theorem exists_spacer_carrier_eq {σ : Finset E} (hσ : IsChain (· ≤ ·) (σ : Set E))
    (hcard : σ.card = l + 2) (himg : ∀ y ∈ σ, ∃ i, p.proj y = G i)
    (hsurj : ∀ i, ∃ y ∈ σ, p.proj y = G i) :
    ∃ L : (p.overFlag G).Spacer, L.carrier = σ := by
  set f : Fin (l + 2) → E := fun i => chainEnum σ (Fin.cast hcard.symm i)
  have hf : StrictMono f := (chainEnum_strictMono hσ).comp (Fin.cast_strictMono _)
  have hfm (i) : f i ∈ σ := chainEnum_mem σ _
  have himf : univ.image f = σ := by
    rw [← image_chainEnum σ]
    ext x
    simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast hcard a, by simpa using ha⟩⟩
  choose g hg using fun i => himg (f i) (hfm i)
  have hgm : Monotone g := fun i j hij => G.le_iff_le.1 (by
    rw [← hg i, ← hg j]; exact p.proj.monotone (hf.monotone hij))
  have hgs : Function.Surjective g := by
    intro i
    obtain ⟨y, hy, hyi⟩ := hsurj i
    obtain ⟨k, -, rfl⟩ := mem_image.1 (himf ▸ hy)
    exact ⟨k, G.injective ((hg k).symm.trans hyi)⟩
  obtain ⟨j, hj⟩ := exists_eq_predAbove g hgm hgs
  refine ⟨⟨j, fun k => ⟨(j.predAbove k, f k), by
    show G (j.predAbove k) = p.proj (f k); rw [hg k, hj k]⟩, fun k => rfl,
    fun i k hik => flag_lt_iff.2 (hf hik)⟩, ?_⟩
  rw [Spacer.carrier, ← himf]

/-! ### Scaffold facts on carriers -/

omit [DecidableEq E] in
lemma botSection_val (i : Fin (l + 1)) :
    ((p.overFlag G).botSection.val i).1.2 = ((p.fibre (G i)).fmin).1 := by
  have h := (p.fibre (G i)).eq_fmin (a := flagFibreIso p G i ((p.overFlag G).botSection.pt i))
    fun t => by
      have := overFlag_fLE.1
        (((p.overFlag G).fibre i).exists_fMin.choose_spec ((flagFibreIso p G i).symm t))
      rwa [OrderIso.apply_symm_apply] at this
  exact congrArg Subtype.val h

omit [DecidableEq E] in
lemma topSection_val (i : Fin (l + 1)) :
    ((p.overFlag G).topSection.val i).1.2 = ((p.fibre (G i)).fmax).1 := by
  have h := (p.fibre (G i)).eq_fmax (a := flagFibreIso p G i ((p.overFlag G).topSection.pt i))
    fun t => by
      have := overFlag_fLE.1
        (((p.overFlag G).fibre i).exists_fMax.choose_spec ((flagFibreIso p G i).symm t))
      rwa [OrderIso.apply_symm_apply] at this
  exact congrArg Subtype.val h

/-- **The bottom section is the frame-first element of each fibre.** -/
lemma carrier_botSection :
    (p.overFlag G).botSection.carrier = univ.image fun i => ((p.fibre (G i)).fmin).1 := by
  simp only [Section.carrier, botSection_val]

/-- **The top section is the frame-last element of each fibre.** -/
lemma carrier_topSection :
    (p.overFlag G).topSection.carrier = univ.image fun i => ((p.fibre (G i)).fmax).1 := by
  simp only [Section.carrier, topSection_val]

namespace Spacer

/-- **A frame-first element of a spacer lies in its lower boundary section.** -/
lemma mem_lower_of_eq_fmin (L : (p.overFlag G).Spacer) {y : E} (hy : y ∈ L.carrier) {i}
    (hi : p.proj y = G i) (hmin : y = ((p.fibre (G i)).fmin).1) : y ∈ L.lower.carrier := by
  by_cases hij : i = L.j
  · subst hij
    rw [carrier_eq_union] at hy
    rcases mem_union.1 hy with h | h
    · exact h
    exfalso
    have hy' := Section.eq_of_mem_carrier h hi
    have hlt := L.lower_fLT_upper
    rw [overFlag_fLT] at hlt
    have hle := (p.fibre (G L.j)).fmin_fLE (flagFibreIso p G L.j (L.lower.pt L.j))
    have : flagFibreIso p G L.j (L.upper.pt L.j) = (p.fibre (G L.j)).fmin :=
      Subtype.ext (hy'.symm.trans hmin)
    rw [this] at hlt
    exact (p.fibre _).not_fLT_of_fLE hle hlt
  · exact (L.mem_lower_of_ne hy hi hij).1

/-- **A frame-last element of a spacer lies in its upper boundary section.** -/
lemma mem_upper_of_eq_fmax (L : (p.overFlag G).Spacer) {y : E} (hy : y ∈ L.carrier) {i}
    (hi : p.proj y = G i) (hmax : y = ((p.fibre (G i)).fmax).1) : y ∈ L.upper.carrier := by
  by_cases hij : i = L.j
  · subst hij
    rw [carrier_eq_union] at hy
    rcases mem_union.1 hy with h | h
    · exfalso
      have hy' := Section.eq_of_mem_carrier h hi
      have hlt := L.lower_fLT_upper
      rw [overFlag_fLT] at hlt
      have hle := (p.fibre (G L.j)).fLE_fmax (flagFibreIso p G L.j (L.upper.pt L.j))
      have : flagFibreIso p G L.j (L.lower.pt L.j) = (p.fibre (G L.j)).fmax :=
        Subtype.ext (hy'.symm.trans hmax)
      rw [this] at hlt
      exact (p.fibre _).not_fLT_of_fLE hle hlt
    · exact h
  · exact (L.mem_lower_of_ne hy hi hij).2

/-- An element of a spacer, read in the fibre of the restriction over its base point, is the
lower or the upper boundary point. -/
lemma eq_lower_or_upper (L : (p.overFlag G).Spacer) {y : E} (hy : y ∈ L.carrier) {i}
    (hi : p.proj y = G i) : y = (L.lower.val i).1.2 ∨ y = (L.upper.val i).1.2 := by
  rw [carrier_eq_union] at hy
  rcases mem_union.1 hy with h | h
  · exact Or.inl (Section.eq_of_mem_carrier h hi)
  · exact Or.inr (Section.eq_of_mem_carrier h hi)

/-- **A spacer meets every spacer of smaller norm inside its lower section** (the side step of
the shelling of a block boundary in the proof of DD Lemma 3.27). -/
lemma inter_subset_lower {L L' : (p.overFlag G).Spacer} (h : L'.norm < L.norm) :
    L'.carrier ∩ L.carrier ⊆ L.lower.carrier := by
  intro y hy
  obtain ⟨hy', hy⟩ := mem_inter.1 hy
  obtain ⟨i, hi⟩ := proj_mem_carrier hy
  have hup : L'.upper.FLE L.lower := Section.norm_le_norm_iff.1 (by
    rw [norm_upper]; exact h)
  have hlo : L'.lower.FLE L'.upper := Section.norm_le_norm_iff.1 (by rw [norm_upper]; omega)
  have hyle : ((p.overFlag G).fibre i).FLE ⟨⟨(i, y), by rw [hi]⟩, rfl⟩ (L.lower.pt i) := by
    rcases eq_lower_or_upper L' hy' hi with e | e
    · have : (⟨⟨(i, y), by rw [hi]⟩, rfl⟩ : {z : FlagTotal p G // (p.overFlag G).proj z = i}) =
          L'.lower.pt i := Subtype.ext (flag_ext e)
      rw [this]
      exact OneTrussStr.fLE_trans _ (hlo i) (hup i)
    · have : (⟨⟨(i, y), by rw [hi]⟩, rfl⟩ : {z : FlagTotal p G // (p.overFlag G).proj z = i}) =
          L'.upper.pt i := Subtype.ext (flag_ext e)
      rw [this]
      exact hup i
  rcases eq_lower_or_upper L hy hi with e | e
  · rw [e]; exact Section.mem_carrier.2 ⟨i, rfl⟩
  · by_cases hij : i = L.j
    · subst hij
      have hlt := L.lower_fLT_upper
      have : (⟨⟨(L.j, y), by rw [hi]⟩, rfl⟩ :
          {z : FlagTotal p G // (p.overFlag G).proj z = L.j}) = L.upper.pt L.j :=
        Subtype.ext (flag_ext e)
      rw [this] at hyle
      exact (((p.overFlag G).fibre L.j).not_fLT_of_fLE hyle hlt).elim
    · rw [e, ← L.lower_val_eq_upper_val hij]
      exact Section.mem_carrier.2 ⟨i, rfl⟩

end Spacer

end Flag

end Bundle

end FCT.Truss
