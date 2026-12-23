module

public import FCT.Realization.KappaLim
public import FCT.Realization.MapReal

/-!
# Mesh coarsenings realizing truss coarsenings

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Obs 4.122 and Constr 4.123: the
mesh realization of a truss coarsening `c : T → S` (`CMsh.map`, which realizes the poset map
simplexwise) collapses simplices, so it is not a homeomorphism and not a mesh coarsening.  This
file builds instead, for closed towers, a **mesh coarsening** `CrsMsh c : CMsh T → CMsh S`: a map
of mesh towers whose maps of total spaces are homeomorphisms, carrying the stratum of `e` into the
stratum of `c e`, so that its entrance path truss map is `c` (`isNatSq_etrsCrsMsh`).

## Construction

Stage by stage, over a homeomorphism `f` of the bases carrying the cell of `b` into the cell of
`α b` (`CellModel.CrsCompat`): the closed 1-truss bundle map `c` over `α` is fibrewise a
coarsening, so each singular element of the target fibre over `α b` has a unique preimage over
`b`, which is singular (`Bundle.HomOver.ret`, `eq_ret`).  The **coarsened family**
`MeshFamily.crsFam` has the realization of `p` as total space, but over the coarser base
stratification pulled back from the target, and only the cuts of these retained elements.  Its
cuts have singular limits: along the cell of `b` the retained cut is a sheet height, continuous on
all of `|Δ B|`, and at a boundary point over the cell `b₀ ≥ b` it is the sheet height of the sheet
through `b₀`, which is again retained, with an index depending only on `α b` and `α b₀`
(`up_ret`, `tendsto_crsCut`).  With these landing data the bundle isomorphism of
`FCT.Realization.KappaLim` (`MeshFamily.kappaLHomeo`) identifies the coarsened family with the
realization of the target bundle.  Its height on the realization of `e` is `fpos (c e) + 1`
(`height_crsFam`), so it carries the cell of `e` into the cell of `c e`, and the recursion goes
on.

## Main declarations

* `Truss.Tower.Hom.IsCoarsening`: every level is fibrewise a coarsening of 1-trusses.
* `MeshTower.Hom.IsCoarsening`: every level is a homeomorphism of total spaces (DD arXiv
  Term 4.59: a mesh map descending to a coarsening of stratifications on every level).
* **`MeshFamily.crsStage`**: the one-stage mesh coarsening, and `crsStage_compat`.
* **`CrsMshAux`**, **`isCoarsening_CrsMshAux`**, **`isNatSq_etrsCrsMshAux`**: the tower recursion
  over cellular models; **`CrsMsh`**, **`isCoarsening_CrsMsh`**, **`isNatSq_etrsCrsMsh`** over the
  point.

## Narrowings

Closed towers only.  DD's construction places the images of vertices and extends linearly
on simplices; here the stage maps are the fibrewise interpolations of the bundle isomorphism, so
they are not claimed to be simplexwise linear.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

/-! ### Retained elements of a coarsening of closed bundles -/

namespace FCT.Truss.Bundle

universe w

variable {B E B' E' : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder B']
  [PartialOrder E'] {p : Bundle B E} {p' : Bundle B' E'} {α : B →o B'}

namespace HomOver

variable (c : p.HomOver p' α)

lemma fpos_le_fpos {e e' : E} (hp : p.proj e = p.proj e') (h : p.fpos e ≤ p.fpos e') :
    p'.fpos (c.toFun e) ≤ p'.fpos (c.toFun e') := by
  have h' : (p.fibre (p.proj e')).FLE ⟨e, hp⟩ ⟨e', rfl⟩ :=
    (fpos_le_fpos_iff (p := p) (b := p.proj e') (s := ⟨e, hp⟩) (t := ⟨e', rfl⟩)).1 h
  exact (fpos_le_fpos_iff (p := p') (b := α (p.proj e'))
    (s := ⟨c.toFun e, (c.proj_toFun e).trans (congrArg α hp)⟩)
    (t := ⟨c.toFun e', c.proj_toFun e'⟩)).2 (c.frame_mono (p.proj e') h')

variable {c}

/-- **Singular elements have at most one preimage** under a fibrewise coarsening of closed
bundles. -/
lemma eq_of_map_eq (hcr : c.IsCoarsening) (hc : ∀ y, (p.fibre y).IsClosed) {e e' : E}
    (hp : p.proj e = p.proj e') (h : c.toFun e = c.toFun e') (hd : p'.dim (c.toFun e) = 0) :
    e = e' := by
  wlog hlt : p.fpos e < p.fpos e' generalizing e e'
  · rcases (not_lt.1 hlt).lt_or_eq with hlt' | heq
    · exact (this hp.symm h.symm (h ▸ hd) hlt').symm
    · exact eq_of_fpos_eq hp heq.symm
  set b := p.proj e
  have hlt' : p.fpos e + 1 < p.fcard b := by
    have := fpos_lt (p := p) e'; rw [← hp] at this; omega
  set g := p.elt b (p.fpos e + 1)
  have hgp : p.proj g = b := proj_elt _ _
  have hgf : p.fpos g = p.fpos e + 1 := fpos_elt hlt'
  have h1 := c.fpos_le_fpos hgp.symm (by omega : p.fpos e ≤ p.fpos g)
  have h2 := c.fpos_le_fpos (hgp.trans hp) (by omega : p.fpos g ≤ p.fpos e')
  rw [← h] at h2
  have hcg : c.toFun g = c.toFun e :=
    eq_of_fpos_eq (by rw [c.proj_toFun, c.proj_toFun, hgp]) (le_antisymm h2 h1)
  have hdg := dim_eq_zero_of_map hcr (hcg ▸ hd)
  have hde := dim_eq_zero_of_map hcr hd
  have a1 := dim_eq_fpos_mod (p := p) e (hc _)
  have a2 := dim_eq_fpos_mod (p := p) g (hc _)
  rw [hde] at a1
  rw [hdg, hgf] at a2
  simp at a1 a2
  omega

lemma exists_map_eq (hcr : c.IsCoarsening) {b : B} {s : E'} (hs : p'.proj s = α b) :
    ∃ e, p.proj e = b ∧ c.toFun e = s := by
  obtain ⟨⟨e, he⟩, h⟩ := (hcr b).2 ⟨s, hs⟩
  exact ⟨e, he, congrArg Subtype.val h⟩

variable (c) in
open Classical in
/-- The **retained element** of index `i` over `b`: the preimage over `b` of the `i`-th singular
element of the target fibre over `α b`. -/
def ret (b : B) (i : ℕ) : E :=
  if h : ∃ e, p.proj e = b ∧ c.toFun e = p'.elt (α b) (2 * i) then h.choose else p.elt b 0

variable (hcr : c.IsCoarsening) (hc : ∀ y, (p.fibre y).IsClosed) (hc' : ∀ y, (p'.fibre y).IsClosed)

include hcr in
lemma ret_spec (b : B) (i : ℕ) :
    p.proj (c.ret b i) = b ∧ c.toFun (c.ret b i) = p'.elt (α b) (2 * i) := by
  have h := exists_map_eq hcr (b := b) (proj_elt (p := p') (α b) (2 * i))
  unfold ret
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

include hcr in
lemma proj_ret (b : B) (i : ℕ) : p.proj (c.ret b i) = b := (ret_spec hcr b i).1

include hcr in
lemma map_ret (b : B) (i : ℕ) : c.toFun (c.ret b i) = p'.elt (α b) (2 * i) := (ret_spec hcr b i).2

include hcr hc' in
lemma dim_ret {b : B} {i : ℕ} (hi : i < (p'.fcard (α b) + 1) / 2) : p.dim (c.ret b i) = 0 :=
  dim_eq_zero_of_map hcr (by rw [map_ret hcr]; exact dim_elt_two_mul hc' hi)

include hcr hc' in
lemma fpos_map_ret {b : B} {i : ℕ} (hi : i < (p'.fcard (α b) + 1) / 2) :
    p'.fpos (c.toFun (c.ret b i)) = 2 * i := by
  rw [map_ret hcr]; exact fpos_elt (two_mul_lt_fcard hc' hi)

include hcr hc hc' in
/-- An element whose image is the `i`-th singular element is the retained element. -/
lemma eq_ret {e : E} {i : ℕ} (hi : i < (p'.fcard (α (p.proj e)) + 1) / 2)
    (he : c.toFun e = p'.elt (α (p.proj e)) (2 * i)) : e = c.ret (p.proj e) i :=
  eq_of_map_eq hcr hc (proj_ret hcr _ _).symm (by rw [he, map_ret hcr])
    (by rw [he]; exact dim_elt_two_mul hc' hi)

include hcr hc hc' in
/-- **Retained elements against an element**: for `e` over `b` with image at frame position `j`,
the `i`-th retained element is frame-below `e` iff `2 i < j`, and equals `e` iff `2 i = j`. -/
lemma fpos_ret_lt_iff {e : E} {i : ℕ} (hi : i < (p'.fcard (α (p.proj e)) + 1) / 2) :
    p.fpos (c.ret (p.proj e) i) < p.fpos e ↔ 2 * i < p'.fpos (c.toFun e) := by
  have hr := fpos_map_ret hcr hc' hi
  have hp := proj_ret hcr (p.proj e) i
  constructor
  · intro hlt
    have hle := c.fpos_le_fpos hp hlt.le
    rw [hr] at hle
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have he : c.toFun e = p'.elt (α (p.proj e)) (2 * i) := by
        rw [h, ← c.proj_toFun e]; exact (elt_fpos _).symm
      have := eq_ret hcr hc hc' hi he
      rw [← this] at hlt
      exact lt_irrefl _ hlt
  · intro hlt
    by_contra hle
    have := c.fpos_le_fpos hp.symm (not_lt.1 hle)
    omega

include hcr hc hc' in
lemma ret_eq_iff {e : E} {i : ℕ} (hi : i < (p'.fcard (α (p.proj e)) + 1) / 2) :
    c.ret (p.proj e) i = e ↔ 2 * i = p'.fpos (c.toFun e) := by
  constructor
  · intro h; rw [← h, fpos_map_ret hcr hc' hi]
  · intro h
    refine (eq_ret hcr hc hc' hi ?_).symm
    rw [h, ← c.proj_toFun e]; exact (elt_fpos _).symm

include hc' in
/-- **Bundle maps commute with sheets** through singular images. -/
lemma map_up {s : E} (hs : p'.dim (c.toFun s) = 0) (hs' : p.dim s = 0) (hc : ∀ y, (p.fibre y).IsClosed)
    {y : B} (hy : p.proj s ≤ y) : c.toFun (p.up s y) = p'.up (c.toFun s) (α y) := by
  obtain ⟨h1, h2⟩ := up_spec hc hs' hy
  have hle := c.toFun.monotone h2
  have := eq_up hc' hs hle
  rwa [c.proj_toFun, h1] at this

/-- The landing index of the `i`-th singular element over `z` at `z₀`. -/
def landIdx (p' : Bundle B' E') (z : B') (i : ℕ) (z₀ : B') : ℕ := p'.fpos (p'.up (p'.elt z (2 * i)) z₀) / 2

omit [PartialOrder B] [PartialOrder E] in
include hc' in
/-- The sheet through the `i`-th singular element over `z` is the singular element of index
`landIdx` over `z₀ ≥ z`. -/
lemma landIdx_spec {z z₀ : B'} (hzz : z ≤ z₀) {i : ℕ} (hi : i < (p'.fcard z + 1) / 2) :
    landIdx p' z i z₀ < (p'.fcard z₀ + 1) / 2 ∧
      p'.up (p'.elt z (2 * i)) z₀ = p'.elt z₀ (2 * landIdx p' z i z₀) := by
  set s' := p'.elt z (2 * i)
  have hs' : p'.dim s' = 0 := dim_elt_two_mul hc' hi
  have hle' : p'.proj s' ≤ z₀ := by rw [proj_elt]; exact hzz
  set u := p'.up s' z₀
  obtain ⟨hu1, -⟩ := up_spec hc' hs' hle'
  have hud : p'.dim u = 0 := dim_up hc' hs' hle'
  have hmod := dim_eq_fpos_mod (p := p') u (hc' _)
  rw [hud] at hmod
  simp only [Fin.val_zero] at hmod
  have hlt := fpos_lt (p := p') u
  rw [hu1] at hlt
  have hodd := fmax_fcard_odd hc' z₀
  have h2m : 2 * landIdx p' z i z₀ = p'.fpos u := by
    change 2 * (p'.fpos u / 2) = p'.fpos u; omega
  refine ⟨by omega, ?_⟩
  rw [h2m]; conv_lhs => rw [← elt_fpos (p := p') u, hu1]

include hcr hc hc' in
/-- **Sheets through retained elements are retained**, with the landing index of the target. -/
lemma up_ret {b b₀ : B} (hbb : b ≤ b₀) {i : ℕ} (hi : i < (p'.fcard (α b) + 1) / 2) :
    landIdx p' (α b) i (α b₀) < (p'.fcard (α b₀) + 1) / 2 ∧
      p'.up (p'.elt (α b) (2 * i)) (α b₀) = p'.elt (α b₀) (2 * landIdx p' (α b) i (α b₀)) ∧
      p.up (c.ret b i) b₀ = c.ret b₀ (landIdx p' (α b) i (α b₀)) := by
  set s' := p'.elt (α b) (2 * i)
  have hs' : p'.dim s' = 0 := dim_elt_two_mul hc' hi
  have hle' : p'.proj s' ≤ α b₀ := by rw [proj_elt]; exact α.monotone hbb
  set u := p'.up s' (α b₀)
  obtain ⟨hu1, -⟩ := up_spec hc' hs' hle'
  have hud : p'.dim u = 0 := dim_up hc' hs' hle'
  have hmod := dim_eq_fpos_mod (p := p') u (hc' _)
  rw [hud] at hmod
  simp only [Fin.val_zero] at hmod
  have hlt := fpos_lt (p := p') u
  rw [hu1] at hlt
  have hodd := fmax_fcard_odd hc' (α b₀)
  have h2m : 2 * landIdx p' (α b) i (α b₀) = p'.fpos u := by
    change 2 * (p'.fpos u / 2) = p'.fpos u; omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [h2m]; conv_lhs => rw [← elt_fpos (p := p') u, hu1]
  · have hr := ret_spec hcr b i
    have hrd : p.dim (c.ret b i) = 0 := dim_ret hcr hc' hi
    have hyr : p.proj (c.ret b i) ≤ b₀ := by rw [hr.1]; exact hbb
    obtain ⟨hv1, -⟩ := up_spec hc hrd hyr
    have hm : c.toFun (p.up (c.ret b i) b₀) = u := by
      rw [map_up hc' (by rw [hr.2]; exact hs') hrd hc hyr, hr.2]
    have hi' : landIdx p' (α b) i (α b₀) < (p'.fcard (α (p.proj (p.up (c.ret b i) b₀))) + 1) / 2 := by
      rw [hv1]; omega
    have := eq_ret hcr hc hc' hi' (by rw [hm, hv1, h2m]; conv_lhs => rw [← elt_fpos (p := p') u, hu1])
    rwa [hv1] at this

omit [PartialOrder B] [PartialOrder E] in
include hc' in
lemma landIdx_self {z : B'} {i : ℕ} (hi : i < (p'.fcard z + 1) / 2) : landIdx p' z i z = i := by
  unfold landIdx
  have hs' : p'.dim (p'.elt z (2 * i)) = 0 := dim_elt_two_mul hc' hi
  have := up_self hc' hs'
  rw [proj_elt] at this
  rw [this, fpos_elt (two_mul_lt_fcard hc' hi)]
  omega

include hcr hc hc' in
lemma ret_zero (b : B) : c.ret b 0 = p.elt b 0 := by
  -- the image of the frame-first element is frame-first
  obtain ⟨a, ha, hca⟩ := exists_map_eq hcr (b := b) (proj_elt (p := p') (α b) 0)
  have hpos : p'.fpos (c.toFun (p.elt b 0)) = 0 := by
    have h := c.fpos_le_fpos ((proj_elt (p := p) b 0).trans ha.symm)
      (by rw [fpos_elt (fcard_pos (p := p) b)]; omega : p.fpos (p.elt b 0) ≤ p.fpos a)
    rw [hca, fpos_elt (fcard_pos (p := p') _)] at h
    omega
  have hi : 0 < (p'.fcard (α (p.proj (p.elt b 0))) + 1) / 2 := by
    have := fcard_pos (p := p') (α (p.proj (p.elt b 0))); omega
  have := eq_ret hcr hc hc' hi (by
    have e := (elt_fpos (p := p') (c.toFun (p.elt b 0))).symm
    rw [hpos, c.proj_toFun] at e
    rw [Nat.mul_zero]; exact e)
  rw [proj_elt] at this
  exact this.symm

include hcr hc hc' in
lemma ret_last (b : B) :
    c.ret b ((p'.fcard (α b) + 1) / 2 - 1) = p.elt b (p.fcard b - 1) := by
  obtain ⟨a, ha, hca⟩ := exists_map_eq hcr (b := b)
    (proj_elt (p := p') (α b) (p'.fcard (α b) - 1))
  have hb := fcard_pos (p := p) b
  have hb' := fcard_pos (p := p') (α b)
  have hodd := fmax_fcard_odd hc' (α b)
  have hl : p.proj (p.elt b (p.fcard b - 1)) = b := proj_elt _ _
  have hpos : p'.fpos (c.toFun (p.elt b (p.fcard b - 1))) = p'.fcard (α b) - 1 := by
    have h := c.fpos_le_fpos (ha.trans hl.symm)
      (by rw [fpos_elt (by omega)]; have := fpos_lt (p := p) a; rw [ha] at this; omega :
        p.fpos a ≤ p.fpos (p.elt b (p.fcard b - 1)))
    rw [hca, fpos_elt (by omega)] at h
    have h' := fpos_lt (p := p') (c.toFun (p.elt b (p.fcard b - 1)))
    rw [c.proj_toFun, hl] at h'
    omega
  have hi : (p'.fcard (α b) + 1) / 2 - 1 <
      (p'.fcard (α (p.proj (p.elt b (p.fcard b - 1)))) + 1) / 2 := by rw [hl]; omega
  have := eq_ret hcr hc hc' hi (by
    rw [hl, show 2 * ((p'.fcard (α b) + 1) / 2 - 1) = p'.fcard (α b) - 1 by omega, ← hpos]
    conv_lhs => rw [← elt_fpos (p := p') (c.toFun _)]
    rw [c.proj_toFun, hl])
  rw [hl] at this
  exact this.symm

end HomOver

end FCT.Truss.Bundle

/-! ### Coarsenings of towers -/

namespace FCT.Truss.Tower

universe u

/-- A map of truss towers is a **coarsening** if it is fibrewise a coarsening of 1-trusses on
every level (DD arXiv Term 2.217). -/
def Hom.IsCoarsening : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => c.IsCoarsening ∧ Hom.IsCoarsening h

end FCT.Truss.Tower

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

/-- A map of mesh towers is a **mesh coarsening** if its map of total spaces is a homeomorphism on
every level (DD arXiv Term 4.59: it descends to a coarsening of stratifications on every level). -/
def MeshTower.Hom.IsCoarsening : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨F', _⟩, _, ⟨c, h⟩ =>
    (∃ e : F.total ≃ₜ F'.total, ∀ z, e z = c.toFun z) ∧ Hom.IsCoarsening h

/-- A homeomorphism carrying strata into strata, with its map of labels. -/
structure CrsMap {X : Type u} [TopologicalSpace X] {I : Type v} (τ : X → I)
    {X' : Type u} [TopologicalSpace X'] {I' : Type v} (τ' : X' → I') where
  /-- The homeomorphism. -/
  toHomeomorph : X ≃ₜ X'
  /-- The map of labels. -/
  lab : I → I'
  comm : ∀ x, τ' (toHomeomorph x) = lab (τ x)

namespace CrsMap

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}

/-- The stratified map. -/
def toStratMap (f : CrsMap τ τ') : StratMap τ τ' :=
  ⟨f.toHomeomorph, f.toHomeomorph.continuous, f.lab, f.comm⟩

/-- The identity. -/
def refl (τ : X → I) : CrsMap τ τ := ⟨Homeomorph.refl X, fun i ↦ i, fun _ ↦ rfl⟩

/-- The homeomorphism as a stratified homeomorphism onto the target, for the pulled-back
stratification of the source. -/
def pullHomeo (f : CrsMap τ τ') : StratHomeo (fun x ↦ τ' (f.toHomeomorph x)) τ' where
  toHomeomorph := f.toHomeomorph
  lab i := i
  labInv i := i
  comm _ := rfl
  comm_symm y := by simp

end CrsMap

/-- Cellular models **compatible** with a homeomorphism over a poset map: the cell of `a` goes
into the cell of `α a`. -/
structure CellModel.CrsCompat {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
    {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
    {P P' : Type w} [PartialOrder P] [PartialOrder P']
    (M : CellModel τ P) (M' : CellModel τ' P') (f : CrsMap τ τ') (α : P →o P') : Prop where
  leastVertex_apply : ∀ x, OrdReal.leastVertex (M'.φ (f.toHomeomorph x)) =
    α (OrdReal.leastVertex (M.φ x))
  lab_ι : ∀ a, f.lab (M.ι a) = M'.ι (α a)


namespace MeshFamily

/-! ### The coarsened family -/

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {B E B' E' : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder B'] [PartialOrder E']
  [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  {p : Bundle B E} {p' : Bundle B' E'} {α : B →o B'} {c : p.HomOver p' α}
  (hcr : c.IsCoarsening) (hc : ∀ y, (p.fibre y).IsClosed) (hc' : ∀ y, (p'.fibre y).IsClosed)
  {M : CellModel τ B} {M' : CellModel τ' B'} {f : CrsMap τ τ'} (hM : M.CrsCompat M' f α)

local notation "lv" => OrdReal.leastVertex

omit [Fintype B] [DecidableEq B] in
include hM in
lemma ncut_real' (x : X) :
    (realStage p' hc' M').ncut (τ' (f.toHomeomorph x)) = (p'.fcard (α (lv (M.φ x))) + 1) / 2 := by
  rw [realStage_ncut, hM.leastVertex_apply]

include hM in
omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
lemma label_apply (x : X) : τ' (f.toHomeomorph x) = M'.ι (α (lv (M.φ x))) := by
  rw [M'.label, hM.leastVertex_apply]

variable (c M) in
/-- The `i`-th retained cut over a point: the sheet height of the `i`-th retained element over its
cell. -/
def crsCut (i : ℕ) (x : X) : ℝ := p.sheetHeight p.fh (c.ret (lv (M.φ x)) i) (M.φ x)

include hM in
omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
lemma preimage_crs (z : B') :
    (fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z} = ⋃ b : {b : B // α b = z}, τ ⁻¹' {M.ι b.1} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_iUnion, label_apply hM, M'.injective.eq_iff,
    M.label, M.injective.eq_iff]
  constructor
  · intro h; exact ⟨⟨_, h⟩, rfl⟩
  · rintro ⟨⟨b, hb⟩, h⟩; rw [h]; exact hb

omit [DecidableEq B] [Fintype B'] [DecidableEq B'] in
include hcr hc hc' hM in
/-- **Retained cuts have singular limits**: along the coarsened stratum of `z`, the `i`-th
retained cut tends at any point `x₀` to the retained cut of the landing index. -/
theorem tendsto_crsCut {z : B'} {i : ℕ} (hi : i < (p'.fcard z + 1) / 2) (x₀ : X) :
    Tendsto (crsCut c M i) (𝓝[(fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z}] x₀)
      (𝓝 (crsCut c M (HomOver.landIdx p' z i (α (lv (M.φ x₀)))) x₀)) := by
  rw [preimage_crs hM, nhdsWithin_iUnion]
  refine tendsto_iSup.2 fun ⟨b, hb⟩ ↦ ?_
  subst hb
  by_cases hx : x₀ ∈ closure (τ ⁻¹' {M.ι b})
  · have hcl := hx
    rw [M.closure_preimage_label] at hcl
    have hbb : b ≤ lv (M.φ x₀) := hcl (OrdReal.leastVertex_mem _)
    obtain ⟨-, -, h3⟩ := HomOver.up_ret hcr hc hc' hbb hi
    have key : p.sheetHeight p.fh (c.ret b i) (M.φ x₀) =
        crsCut c M (HomOver.landIdx p' (α b) i (α (lv (M.φ x₀)))) x₀ := by
      unfold crsCut
      rw [← h3, sheetHeight_up hc (HomOver.dim_ret hcr hc' hi)
        (by rw [HomOver.proj_ret hcr]; exact hbb) fun c' hc'' ↦ OrdReal.leastVertex_le _ hc'']
    rw [← key]
    refine (((continuous_sheetHeight (p := p) (h := p.fh) _).comp M.φ.continuous).tendsto
      x₀).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : τ x = M.ι b)
    rw [M.label, M.injective.eq_iff] at hx
    simp only [Function.comp_apply, crsCut, hx]
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hx]
    exact tendsto_bot

variable (p p' c M M' f) in
include hcr hc hM in
/-- **The coarsened family**: the realization of `p` over the base stratification pulled back from
the target, with the cuts of the retained elements only. -/
def crsFam :
    MeshFamily (fun x ↦ τ' (f.toHomeomorph x)) where
  lo _ := 0
  hi x := p.topHeight p.fh (M.φ x)
  loClosed _ := True
  hiClosed _ := True
  ncut := (realStage p' hc' M').ncut
  cut _ i x := crsCut c M i x
  lo_le_hi x := Finset.sum_nonneg fun _ hb ↦
    mul_nonneg (coords_pos hb).le (isHeight_fpos.nonneg _)
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt x {i j} hij hj := by
    rw [ncut_real' hc' hM] at hj
    set b := lv (M.φ x)
    set e := c.ret b j
    have hpj : p.proj e = b := HomOver.proj_ret hcr b j
    have hpi := HomOver.proj_ret hcr b i
    have hj' : j < (p'.fcard (α (p.proj e)) + 1) / 2 := by rw [hpj]; exact hj
    have hi' : i < (p'.fcard (α (p.proj e)) + 1) / 2 := by rw [hpj]; omega
    have hlt := (HomOver.fpos_ret_lt_iff hcr hc hc' hi').2
      (by rw [show c.toFun e = c.toFun (c.ret (p.proj e) j) by rw [hpj],
        HomOver.fpos_map_ret hcr hc' hj']; omega)
    rw [hpj] at hlt
    change p.sheetHeight p.fh (c.ret b i) (M.φ x) < p.sheetHeight p.fh e (M.φ x)
    exact sheetHeight_lt_sheetHeight hc isHeight_fpos (hpi.trans hpj.symm)
      (HomOver.dim_ret hcr hc' (by omega)) (HomOver.dim_ret hcr hc' hj) hpj.symm
      (by unfold fh; exact_mod_cast hlt)
  cut_mem x {i} hi := by
    rw [ncut_real' hc' hM] at hi
    have hy : ∀ c' ∈ (M.φ x).val.support, p.proj (c.ret (lv (M.φ x)) i) ≤ c' :=
      fun c' hc'' ↦ by rw [HomOver.proj_ret hcr]; exact OrdReal.leastVertex_le _ hc''
    refine ⟨(sheetHeight_nonneg isHeight_fpos _ _).lt_or_eq.imp id fun h ↦ ⟨trivial, h.symm⟩,
      (sheetHeight_le_topHeight hc isHeight_fpos (HomOver.dim_ret hcr hc' hi) hy).lt_or_eq.imp
        id fun h ↦ ⟨trivial, h⟩⟩
  lo_cut x _ := by
    rw [ncut_real' hc' hM]
    refine ⟨by have := fcard_pos (p := p') (α (lv (M.φ x))); omega, ?_⟩
    change p.sheetHeight p.fh (c.ret (lv (M.φ x)) 0) (M.φ x) = 0
    rw [HomOver.ret_zero hcr hc hc', elt_zero_eq_fmin]
    exact sheetHeight_fmin hc fun c' hc'' ↦ OrdReal.leastVertex_le _ hc''
  hi_cut x _ := by
    rw [ncut_real' hc' hM]
    refine ⟨by have := fcard_pos (p := p') (α (lv (M.φ x))); omega, ?_⟩
    change p.sheetHeight p.fh (c.ret (lv (M.φ x)) _) (M.φ x) = _
    rw [HomOver.ret_last hcr hc hc', elt_last_eq_fmax]
    exact sheetHeight_fmax hc fun c' hc'' ↦ OrdReal.leastVertex_le _ hc''
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := by
    refine Continuous.continuousOn ?_
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp M.φ.continuous).mul
        continuous_const
  continuousOn_cut s i hi x hx := by
    have hx : τ' (f.toHomeomorph x) = s := hx
    rw [label_apply hM] at hx
    subst hx
    rw [realStage_lift_ncut] at hi
    have := tendsto_crsCut hcr hc hc' hM hi x
    rwa [HomOver.landIdx_self hc' hi] at this

omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
include hM in
lemma closure_crs {z : B'} {x₀ : X}
    (hx : x₀ ∈ closure ((fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z})) :
    z ≤ α (lv (M.φ x₀)) := by
  have h : f.toHomeomorph x₀ ∈ closure (τ' ⁻¹' {M'.ι z}) := by
    change x₀ ∈ closure (f.toHomeomorph ⁻¹' (τ' ⁻¹' {M'.ι z})) at hx
    rw [← f.toHomeomorph.preimage_closure] at hx; exact hx
  rw [M'.closure_preimage_label] at h
  have := h (OrdReal.leastVertex_mem _)
  rwa [hM.leastVertex_apply] at this

omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
include hM in
lemma exists_of_nonempty {r : S'} (hr : ((fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {r}).Nonempty) :
    ∃ z, M'.ι z = r := by
  obtain ⟨x, hx⟩ := hr
  exact ⟨_, (label_apply hM x).symm.trans hx⟩

include hcr hc hc' hM in
/-- **The coarsened family has singular limits.** -/
theorem hasSingularLimits_crsFam : (crsFam p p' c hcr hc hc' M M' f hM).HasSingularLimits := by
  intro r i hi x₀ hx₀
  obtain ⟨z, rfl⟩ := exists_of_nonempty hM (closure_nonempty_iff.1 ⟨x₀, hx₀⟩)
  have hi' : i < (p'.fcard z + 1) / 2 := by
    have h := hi
    change i < (realStage p' hc' M').ncut (M'.ι z) at h
    rwa [realStage_lift_ncut] at h
  obtain ⟨hm, -⟩ := HomOver.landIdx_spec hc' (closure_crs hM hx₀) hi'
  refine ⟨HomOver.landIdx p' z i (α (lv (M.φ x₀))), ?_, tendsto_crsCut hcr hc hc' hM hi' x₀⟩
  change _ < (realStage p' hc' M').ncut (τ' (f.toHomeomorph x₀))
  rw [ncut_real' hc' hM]
  exact hm

include hcr hc hc' hM in
theorem isClosedLim_crsFam : (crsFam p p' c hcr hc hc' M M' f hM).IsClosedLim where
  continuous_lo := continuous_const
  continuous_hi := by
    change Continuous fun x ↦ p.topHeight p.fh (M.φ x)
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp M.φ.continuous).mul
        continuous_const
  closed _ := ⟨trivial, trivial⟩
  lim := hasSingularLimits_crsFam hcr hc hc' hM

omit [Fintype B] [DecidableEq B] in
/-- The cuts of the realization of `p'`, over the cell of `z`, are sheet heights everywhere. -/
lemma realStage_cut_ι (z : B') (j : ℕ) (y : X') :
    (realStage p' hc' M').cut (M'.ι z) j y = p'.sheetHeight p'.fh (p'.elt z (2 * j)) (M'.φ y) := by
  unfold realStage; exact M'.lift_ι (fun b ↦ p'.sheetHeight p'.fh (p'.elt b (2 * j)) (M'.φ y)) 0 z

include hcr hc hc' hM in
/-- **Landing data of the coarsened family** against the realization of the target bundle. -/
theorem landData_crsFam :
    LandData (crsFam p p' c hcr hc hc' M M' f hM) (realStage p' hc' M') f.pullHomeo where
  ncut _ := rfl
  land {r j} hj {x} hx _ hne := by
    obtain ⟨z, rfl⟩ := exists_of_nonempty hM hne
    have hj' : j < (p'.fcard z + 1) / 2 := by
      have h := hj
      change j < (realStage p' hc' M').ncut (M'.ι z) at h
      rwa [realStage_lift_ncut] at h
    have hzz := closure_crs hM hx
    obtain ⟨hm, hup⟩ := HomOver.landIdx_spec hc' hzz hj'
    set m := HomOver.landIdx p' z j (α (lv (M.φ x)))
    refine ⟨m, ?_, ?_, ?_⟩
    · change _ < (realStage p' hc' M').ncut (τ' (f.toHomeomorph x))
      rw [ncut_real' hc' hM]; exact hm
    · have : NeBot (𝓝[(fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z}] x) :=
        mem_closure_iff_nhdsWithin_neBot.1 hx
      exact (tendsto_crsCut hcr hc hc' hM hj' x).limUnder_eq
    · change (realStage p' hc' M').extendCut (M'.ι z) j (f.toHomeomorph x) = _
      have hx' : f.toHomeomorph x ∈ closure (τ' ⁻¹' {M'.ι z}) := by
        change x ∈ closure (f.toHomeomorph ⁻¹' (τ' ⁻¹' {M'.ι z})) at hx
        rw [← f.toHomeomorph.preimage_closure] at hx; exact hx
      have : NeBot (𝓝[τ' ⁻¹' {M'.ι z}] (f.toHomeomorph x)) :=
        mem_closure_iff_nhdsWithin_neBot.1 hx'
      have hg : Continuous fun y ↦ p'.sheetHeight p'.fh (p'.elt z (2 * j)) (M'.φ y) :=
        (continuous_sheetHeight (p := p') (h := p'.fh) _).comp M'.φ.continuous
      have ht : Tendsto ((realStage p' hc' M').cut (M'.ι z) j) (𝓝[τ' ⁻¹' {M'.ι z}]
          (f.toHomeomorph x)) (𝓝 (p'.sheetHeight p'.fh (p'.elt z (2 * j))
            (M'.φ (f.toHomeomorph x)))) := by
        refine ((hg.tendsto _).mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall
          fun y ↦ ?_)
        exact (realStage_cut_ι hc' z j y).symm
      change limUnder _ _ = _
      rw [ht.limUnder_eq, realStage_cut]
      change _ = p'.sheetHeight p'.fh (p'.elt (lv (M'.φ (f.toHomeomorph x))) (2 * m))
        (M'.φ (f.toHomeomorph x))
      rw [hM.leastVertex_apply, ← hup,
        sheetHeight_up hc' (dim_elt_two_mul hc' hj') (by rw [proj_elt]; exact hzz)
          fun c' hc'' ↦ by rw [← hM.leastVertex_apply]; exact OrdReal.leastVertex_le _ hc'']

section Stage

variable [Fintype E]

omit [Fintype E] in
include hcr hc hc' hM in
/-- **Heights of the coarsened family**: on the realization of a point `w` of `|Δ E|`, the height
is that of the image of its least vertex: `fpos (c e) + 1`. -/
theorem height_crsFam (w : OrdReal E) :
    (crsFam p p' c hcr hc hc' M M' f hM).height (realPt p hc M w).1.1 (realPt p hc M w).1.2 =
      p'.fpos (c.toFun (lv w)) + 1 := by
  set x := (realPt p hc M w).1.1
  set y := (realPt p hc M w).1.2
  set e₀ := lv w
  set F := realStage p hc M
  set G := crsFam p p' c hcr hc hc' M M' f hM
  have hb : lv (M.φ x) = p.proj e₀ := leastVertex_realPt w
  have hF : F.height x y = p.fpos e₀ + 1 := height_realPt w
  set j := p'.fpos (c.toFun e₀)
  have hj : j < p'.fcard (α (p.proj e₀)) := by
    have := fpos_lt (p := p') (c.toFun e₀); rwa [c.proj_toFun] at this
  have hodd := fmax_fcard_odd hc' (α (p.proj e₀))
  set ns := (p'.fcard (α (p.proj e₀)) + 1) / 2
  have hn : G.ncut (τ' (f.toHomeomorph x)) = ns := by
    change (realStage p' hc' M').ncut (τ' (f.toHomeomorph x)) = _
    rw [ncut_real' hc' hM, hb]
  have hFn : F.ncut (τ x) = (p.fcard (p.proj e₀) + 1) / 2 := by rw [realStage_ncut, hb]
  have hodd' := fmax_fcard_odd hc (p.proj e₀)
  -- the retained cuts are cuts of the realization
  have hcut (i : ℕ) (hi : i < ns) :
      G.cut (τ' (f.toHomeomorph x)) i x =
        F.cut (τ x) (p.fpos (c.ret (p.proj e₀) i) / 2) x ∧
      p.fpos (c.ret (p.proj e₀) i) / 2 < F.ncut (τ x) ∧
      2 * (p.fpos (c.ret (p.proj e₀) i) / 2) = p.fpos (c.ret (p.proj e₀) i) := by
    set r := c.ret (p.proj e₀) i
    have hr : p.proj r = p.proj e₀ := HomOver.proj_ret hcr _ _
    have hrd : p.dim r = 0 := HomOver.dim_ret hcr hc' hi
    have hmod := dim_eq_fpos_mod (p := p) r (hc _)
    rw [hrd] at hmod
    simp only [Fin.val_zero] at hmod
    have hlt := fpos_lt (p := p) r
    rw [hr] at hlt
    have h2 : 2 * (p.fpos r / 2) = p.fpos r := by omega
    refine ⟨?_, by rw [hFn]; omega, h2⟩
    rw [realStage_cut, hb, h2]
    change p.sheetHeight p.fh (c.ret (lv (M.φ x)) i) (M.φ x) = _
    rw [hb]
    conv_rhs => rw [← hr, elt_fpos]
  have hlt (i : ℕ) (hi : i < ns) : G.cut (τ' (f.toHomeomorph x)) i x < y ↔ 2 * i < j := by
    obtain ⟨h1, h2, h3⟩ := hcut i hi
    rw [h1, ← not_le, F.le_cut_iff_height h2, hF, not_le,
      ← HomOver.fpos_ret_lt_iff hcr hc hc' hi]
    omega
  have heq (i : ℕ) (hi : i < ns) : G.cut (τ' (f.toHomeomorph x)) i x = y ↔ 2 * i = j := by
    obtain ⟨h1, h2, h3⟩ := hcut i hi
    rw [h1, ← HomOver.ret_eq_iff hcr hc hc' hi, eq_comm, ← F.height_eq_odd_iff.trans
      (and_iff_right h2), hF, h3]
    constructor
    · intro h
      exact eq_of_fpos_eq (HomOver.proj_ret hcr _ _) (by omega)
    · intro h; rw [h]
  have hbelow : G.below x y = (j + 1) / 2 := by
    unfold below
    rw [hn]
    rw [Finset.filter_congr fun i hi ↦ hlt i (Finset.mem_range.1 hi)]
    rw [show (Finset.range ns).filter (fun i ↦ 2 * i < j) = Finset.range ((j + 1) / 2) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    exact Finset.card_range _
  have hmem : y ∈ G.cutSet x ↔ j % 2 = 0 := by
    rw [mem_cutSet, hn]
    constructor
    · rintro ⟨i, hi, h⟩; have := (heq i hi).1 h; omega
    · intro h; exact ⟨j / 2, by omega, (heq _ (by omega)).2 (by omega)⟩
  unfold height
  rw [hbelow]
  split_ifs with h
  · have := hmem.1 h; omega
  · have := mt hmem.2 h; omega

variable [DecidableEq E] [Fintype E'] [DecidableEq E']

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
lemma total_crsFam : (realStage p hc M).total = (crsFam p p' c hcr hc hc' M M' f hM).total := rfl

include hcr hc hc' hM in
/-- **The stage homeomorphism**: the bundle isomorphism between the coarsened family and the
realization of the target bundle, over `f`. -/
def crsHomeo : (realStage p hc M).total ≃ₜ (realStage p' hc' M').total :=
  (Homeomorph.setCongr (total_crsFam hcr hc hc' hM)).trans
    (kappaLHomeo (F := crsFam p p' c hcr hc hc' M M' f hM) (isClosedLim_crsFam hcr hc hc' hM)
      (isClosedBundle_realStage (p := p') (hc := hc') (M := M')).isClosedLim f.pullHomeo
      (landData_crsFam hcr hc hc' hM) M')

omit [Fintype E] [DecidableEq E] [DecidableEq E'] in
lemma crsHomeo_fst (q : (realStage p hc M).total) :
    (crsHomeo hcr hc hc' hM q).1.1 = f.toHomeomorph q.1.1 := rfl

omit [Fintype E] [DecidableEq E] [DecidableEq E'] in
lemma height_crsHomeo (q : (realStage p hc M).total) :
    (realStage p' hc' M').height (crsHomeo hcr hc hc' hM q).1.1 (crsHomeo hcr hc hc' hM q).1.2 =
      (crsFam p p' c hcr hc hc' M M' f hM).height q.1.1 q.1.2 :=
  height_kappaL (F := crsFam p p' c hcr hc hc' M M' f hM) _ _ _ _ _ ⟨q.1, q.2⟩

omit [Fintype E] [DecidableEq E] [DecidableEq E'] in
lemma crsHomeo_strictMono {q q' : (realStage p hc M).total} (hb : q.1.1 = q'.1.1)
    (hlt : q.1.2 < q'.1.2) : (crsHomeo hcr hc hc' hM q).1.2 < (crsHomeo hcr hc hc' hM q').1.2 :=
  kappaL_strictMono (F := crsFam p p' c hcr hc hc' M M' f hM) _ _ _ _ _ (q := ⟨q.1, q.2⟩)
    (q' := ⟨q'.1, q'.2⟩) hb hlt

include hcr hc hc' hM in
/-- **The one-stage mesh coarsening**: the stage homeomorphism, with the label map sending the
sheet of `e` to the sheet of `c e`. -/
def crsStage : CrsMap (realStage p hc M).tot (realStage p' hc' M').tot where
  toHomeomorph := crsHomeo hcr hc hc' hM
  lab t := (realCellModel p hc M).lift (fun e ↦ realLabel p' M' (c.toFun e)) (f.lab t.1, 0) t
  comm q := by
    obtain ⟨w, rfl⟩ : ∃ w, realPt p hc M w = q := ⟨_, realPt_realHomeo q⟩
    rw [(realCellModel p hc M).label, CellModel.lift_ι]
    change (realStage p' hc' M').tot (crsHomeo hcr hc hc' hM (realPt p hc M w)) =
      realLabel p' M' (c.toFun (lv (realHomeo p hc M (realPt p hc M w))))
    rw [realHomeo_realPt]
    refine Prod.ext ?_ ?_
    · change τ' (f.toHomeomorph (realPt p hc M w).1.1) = M'.ι (p'.proj (c.toFun (lv w)))
      rw [label_apply hM, leastVertex_realPt, c.proj_toFun]
    · change (realStage p' hc' M').height _ _ = p'.fpos (c.toFun (lv w)) + 1
      rw [height_crsHomeo, height_crsFam hcr hc hc' hM]

include hcr hc hc' hM in
/-- The one-stage mesh coarsening as a map of 1-mesh families over `f`. -/
def crsStageHom : Hom (realStage p hc M) (realStage p' hc' M') f.toStratMap where
  toStratMap := (crsStage hcr hc hc' hM).toStratMap
  fst _ := rfl
  mono q q' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (crsHomeo_strictMono hcr hc hc' hM hb hlt).le
    · have : q = q' := Subtype.ext (Prod.ext hb heq)
      rw [this]

omit [DecidableEq E] [DecidableEq E'] in
/-- The one-stage mesh coarsening is compatible with the cellular models of the realizations,
over `c`. -/
theorem crsStage_compat :
    (realCellModel p hc M).CrsCompat (realCellModel p' hc' M') (crsStage hcr hc hc' hM) c.toFun where
  leastVertex_apply q := by
    have h1 := (realCellModel p' hc' M').label (crsHomeo hcr hc hc' hM q)
    have h2 := (crsStage hcr hc hc' hM).comm q
    rw [(realCellModel p hc M).label q] at h2
    change _ = (realCellModel p hc M).lift (fun e ↦ realLabel p' M' (c.toFun e)) _
      ((realCellModel p hc M).ι _) at h2
    rw [CellModel.lift_ι] at h2
    exact realLabel_injective (h1.symm.trans h2)
  lab_ι e := by
    change (realCellModel p hc M).lift (fun e ↦ realLabel p' M' (c.toFun e)) _ _ = _
    exact CellModel.lift_ι _ _ _ e

end Stage

end MeshFamily

/-! ### Towers -/

open MeshFamily in
/-- **The mesh coarsening realizing a coarsening of closed truss towers** over compatible
cellular models of the bases (DD arXiv Constr 4.123): the tower of one-stage mesh coarsenings. -/
def CrsMshAux : {n : ℕ} → {B B' : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    [Fintype B'] → [DecidableEq B'] → {T : Truss.Tower n B} → {T' : Truss.Tower n B'} →
    (hT : T.IsClosed) → (hT' : T'.IsClosed) → {α : B →o B'} → (c : T.Hom T' α) →
    c.IsCoarsening → {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : CellModel τ B} → {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} →
    {τ' : X' → S'} → {M' : CellModel τ' B'} → {f : CrsMap τ τ'} → M.CrsCompat M' f α →
    (CMshAux T hT M).Hom (CMshAux T' hT' M') f.toStratMap
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, ⟨hc, ht⟩, ⟨hc', ht'⟩, _, ⟨_, h⟩,
    ⟨hcr, hh⟩, _, _, _, _, _, _, _, _, _, _, _, hM =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    letI := p'.fintypeTotal
    letI : DecidableEq E' := Classical.decEq _
    ⟨crsStageHom hcr hc hc' hM, CrsMshAux ht ht' h hh (crsStage_compat hcr hc hc' hM)⟩

open MeshFamily in
/-- **The realization is a mesh coarsening**: on every level its map of total spaces is a
homeomorphism. -/
theorem isCoarsening_CrsMshAux : {n : ℕ} → {B B' : PartOrd.{w}} → [Fintype B] →
    [DecidableEq B] → [Fintype B'] → [DecidableEq B'] → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → (hT : T.IsClosed) → (hT' : T'.IsClosed) → {α : B →o B'} →
    (c : T.Hom T' α) → (hcc : c.IsCoarsening) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → {M : CellModel τ B} → {X' : Type u} → [TopologicalSpace X'] →
    {S' : Type v} → {τ' : X' → S'} → {M' : CellModel τ' B'} → {f : CrsMap τ τ'} →
    (hM : M.CrsCompat M' f α) → (CrsMshAux hT hT' c hcc hM).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, ⟨hc, ht⟩, ⟨hc', ht'⟩, _, ⟨_, h⟩,
    ⟨hcr, hh⟩, _, _, _, _, _, _, _, _, _, _, _, hM =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    letI := p'.fintypeTotal
    letI : DecidableEq E' := Classical.decEq _
    ⟨⟨crsHomeo hcr hc hc' hM, fun _ ↦ rfl⟩,
      isCoarsening_CrsMshAux ht ht' h hh (crsStage_compat hcr hc hc' hM)⟩

open MeshFamily in
/-- **The entrance path truss map of the realization is the coarsening** (DD arXiv Constr 4.123,
`ETrs (CrsMsh c) = c`): through the isomorphisms `ETrs (CMsh T) ≅ T`, over compatible cellular
models. -/
theorem isNatSq_etrsCrsMshAux : {n : ℕ} → {B B' : PartOrd.{w}} → [Fintype B] →
    [DecidableEq B] → [Fintype B'] → [DecidableEq B'] → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → (hT : T.IsClosed) → (hT' : T'.IsClosed) → {α : B →o B'} →
    (c : T.Hom T' α) → (hcc : c.IsCoarsening) → {X : Type u} → [TopologicalSpace X] →
    {S : Type w} → {τ : X → S} → {M : CellModel τ B} → {X' : Type u} → [TopologicalSpace X'] →
    {S' : Type w} → {τ' : X' → S'} → {M' : CellModel τ' B'} → {f : CrsMap τ τ'} →
    (hM : M.CrsCompat M' f α) → [Fact (IsEntrAntisymm τ)] → [Fact (IsEntrAntisymm τ')] →
    (h₁ : (CMshAux T hT M).IsClosedTower) → (h₂ : (CMshAux T' hT' M').IsClosedTower) →
    Tower.Hom.IsNatSq (ETrs.map h₁ h₂ (CrsMshAux hT hT' c hcc hM)) (etrsCMshAuxIso T hT M)
      (etrsCMshAuxIso T' hT' M') c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    trivial
  | _ + 1, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, ⟨hc, ht⟩, ⟨hc', ht'⟩, _, ⟨c, h⟩,
    ⟨hcr, hh⟩, _, _, _, _, M, _, _, _, _, M', _, hM, _, _, ⟨_, h₁⟩, ⟨_, h₂⟩ => by
    let := p.fintypeTotal
    let : DecidableEq E := Classical.decEq _
    let := p'.fintypeTotal
    let : DecidableEq E' := Classical.decEq _
    refine ⟨fun e ↦ ?_, isNatSq_etrsCrsMshAux ht ht' h hh (crsStage_compat hcr hc hc' hM)
      h₁ h₂⟩
    change (realCellModel p' hc' M').cell _ = c.toFun ((realCellModel p hc M).cell e)
    refine (realCellModel p' hc' M').cell_eq ?_
    change _ = (crsStageHom hcr hc hc' hM).lab e.1
    conv_rhs => rw [← (realCellModel p hc M).ι_cell e]
    exact ((crsStage_compat hcr hc hc' hM).lab_ι _).symm

/-- The point model is compatible with the identity. -/
lemma CellModel.crsCompat_pointModel :
    pointModel.{0, 0, 0}.CrsCompat pointModel.{0, 0, 0} (CrsMap.refl pointStrat) OrderHom.id where
  leastVertex_apply _ := rfl
  lab_ι _ := rfl

/-- **The mesh coarsening `CrsMsh c : CMsh T → CMsh S`** realizing a coarsening `c` of closed
`n`-trusses (DD arXiv Constr 4.123). -/
def CrsMsh {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})} (hT : T.IsClosed)
    (hT' : T'.IsClosed) (c : T.Hom T' OrderHom.id) (hcc : c.IsCoarsening) :
    (CMsh T hT).Hom (CMsh T' hT') (StratMap.id pointStrat) :=
  CrsMshAux hT hT' c hcc CellModel.crsCompat_pointModel

/-- **`CrsMsh c` is a mesh coarsening.** -/
theorem isCoarsening_CrsMsh {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})}
    (hT : T.IsClosed) (hT' : T'.IsClosed) (c : T.Hom T' OrderHom.id) (hcc : c.IsCoarsening) :
    (CrsMsh hT hT' c hcc).IsCoarsening :=
  isCoarsening_CrsMshAux hT hT' c hcc CellModel.crsCompat_pointModel

/-- **`ETrs (CrsMsh c) = c`** (DD arXiv Constr 4.123), through the isomorphisms
`ETrs (CMsh T) ≅ T`. -/
theorem isNatSq_etrsCrsMsh {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})}
    (hT : T.IsClosed) (hT' : T'.IsClosed) (c : T.Hom T' OrderHom.id) (hcc : c.IsCoarsening) :
    Tower.Hom.IsNatSq (ETrs.map (isClosedTower_CMsh T hT) (isClosedTower_CMsh T' hT')
      (CrsMsh hT hT' c hcc)) (etrsCMshIso T hT) (etrsCMshIso T' hT') c :=
  isNatSq_etrsCrsMshAux hT hT' c hcc CellModel.crsCompat_pointModel _ _

/-! ### Checks -/

namespace Tests

open FCT.Truss FCT.Truss.LSTower Tests

lemma isClosed_str_five : (Coord.str 5 0).IsClosed := by
  unfold OneTrussStr.IsClosed
  decide

/-- The closed 1-truss `s ≺ r ≺ s ≺ r ≺ s`, as a tower over the point. -/
def closedFive : Truss.Tower 1 (PartOrd.of PUnit.{1}) :=
  Tower.ofBundle (B := PartOrd.of PUnit.{1}) (E := PartOrd.of (Coord 5 0))
    (pointBundle (Coord.str 5 0))

lemma isClosed_closedFive : closedFive.IsClosed :=
  ⟨fun _ ↦ (OneTrussStr.isClosed_ofOrderIso _).2 isClosed_str_five, trivial⟩

/-- The index map of `s r s r s → s r s`, collapsing the middle `r s r` onto `r`. -/
def collapseIdx (i : ℕ) : ℕ := if i = 0 then 0 else if i = 4 then 2 else 1

/-- `s r s r s → s r s`, collapsing the middle `r s r` onto `r`. -/
def collapseMid : OneTrussStr.Hom (Coord.str 5 0) (Coord.str 3 0) where
  toFun a := ⟨⟨collapseIdx a.idx.val, by unfold collapseIdx; split_ifs <;> omega⟩⟩
  face_mono := by
    intro a b
    revert a b
    decide
  frame_mono := by
    intro a b h
    change collapseIdx a.idx.val ≤ collapseIdx b.idx.val
    have ha := a.idx.isLt
    have hb := b.idx.isLt
    change a.idx.val ≤ b.idx.val at h
    unfold collapseIdx
    split_ifs <;> omega

lemma collapseMid_isCoarsening : collapseMid.IsCoarsening :=
  ⟨by intro a; revert a; decide, by intro y; revert y; decide⟩

/-- The coarsening `closedFive → closedThree` given by `collapseMid`. -/
def collapseTower : closedFive.Hom closedThree OrderHom.id :=
  ⟨⟨⟨collapseMid.toFun, collapseMid.face_mono⟩, fun _ ↦ Subsingleton.elim _ _,
    fun _ _ _ h ↦ collapseMid.frame_mono h⟩, PUnit.unit⟩

lemma isCoarsening_collapseTower : collapseTower.IsCoarsening := by
  refine ⟨fun x ↦ ⟨fun a ha ↦ collapseMid_isCoarsening.1 a.1 ha, fun y ↦ ?_⟩, trivial⟩
  obtain ⟨a, ha⟩ := collapseMid_isCoarsening.2 y.1
  exact ⟨⟨a, Subsingleton.elim _ _⟩, Subtype.ext ha⟩

/-- **The collapse `s r s r s → s r s` realizes to a mesh coarsening** `[0, 4] → [0, 2]`,
whose entrance path truss map is the collapse. -/
example : (CrsMsh isClosed_closedFive isClosed_closedThree collapseTower
    isCoarsening_collapseTower).IsCoarsening :=
  isCoarsening_CrsMsh _ _ _ _

example : Tower.Hom.IsNatSq (ETrs.map (isClosedTower_CMsh _ _) (isClosedTower_CMsh _ _)
    (CrsMsh isClosed_closedFive isClosed_closedThree collapseTower isCoarsening_collapseTower))
    (etrsCMshIso _ _) (etrsCMshIso _ _) collapseTower :=
  isNatSq_etrsCrsMsh _ _ _ _

/-- The identity coarsening realizes to a mesh coarsening of the closed interval. -/
example : (CrsMsh isClosed_closedThree isClosed_closedThree (Tower.Hom.id closedThree)
    ⟨Bundle.HomOver.isCoarsening_id, trivial⟩).IsCoarsening :=
  isCoarsening_CrsMsh _ _ _ _

end Tests

end FCT.Mesh
