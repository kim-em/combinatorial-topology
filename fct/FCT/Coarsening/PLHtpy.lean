module

public import FCT.Coarsening.PLMatch
public import FCT.Realization.HomContract

/-!
# The flat framed Hauptvermutung for compact supports, with the homotopy

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Cor 5.6 (flat framed
Hauptvermutung) for compact supports and every `n`, including the homotopy:
**`NMesh.flatFramedHauptvermutungCompactHtpy`** proves the named Prop
`NMesh.FlatFramedHauptvermutungCompactHtpy n`.  A framed homeomorphism `E` of compact supports
carrying the labels of `f` to those of `g` is homotopic, through maps that send every point into
the cell of the coarsest refining mesh of `g` of its image under `E`, to a piecewise linear framed
homeomorphism.

DD's proof: `E` and the piecewise linear `E'` induce maps of coarsest refining meshes that agree on
entrance path trusses, so they are homotopic by weak faithfulness (DD Prop 4.99, via Prop 4.102).
Here `E'` is the one of `NMesh.flatFramedHauptvermutungCompact_sameCells`, which sends every point
into the same cell as `E`; both become maps of mesh towers between the coarsest refining meshes,
which are closed towers since the supports are compact; and the lifting of homotopies
(`MeshTower.exists_lift`), applied to the constant homotopy of the base map as in the proof of
`MeshTower.contractibleSpace_singFib`, connects them.

* **`MeshTower.isClosedTower_of_isClosed_flatFib`** and **`NMesh.isClosedTower_of_isClosed`**: a
  bundle tower with closed fibres, or an `n`-mesh with closed stages, is a closed tower.
* `MeshTower.IsFlatHom`: stage maps in flattened coordinates that are triangular, keep the
  stages and the strata, are increasing on the fibres and continuous on the stages.
  **`MeshTower.homOfFlat`** is the map of mesh towers they define, and
  **`MeshTower.sameLab_homOfFlat`**: if two of them send every point to the same stratum, so do
  their maps of mesh towers.
* `MeshTower.Hom.flat`: the flattened stage maps of a map of mesh towers;
  **`MeshTower.flat_homOfFlat`** (they are the given ones for `homOfFlat`),
  **`MeshTower.Hom.flat_eq_of_agree`**, **`MeshTower.Hom.rel_flat_of_sameLab`**,
  **`MeshTower.Hom.continuous_flat`** (jointly continuous in continuous families).
* `NMesh.FramedHomeo.flatMap` and **`NMesh.isFlatHom_flatMap`**: a framed homeomorphism carrying
  strata into strata gives flattened stage maps of a map of mesh towers.
-/

@[expose] public section

noncomputable section

open Set Function

namespace FCT.Mesh

universe u v w

/-! ### Closed towers from closed fibres -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

/-- **A fibre that is a closed set has closed ends.** -/
lemma closed_of_isClosed_supp {b : B} (h : IsClosed (F.supp b)) :
    F.loClosed (σ b) ∧ F.hiClosed (σ b) := by
  rcases (F.lo_le_hi b).lt_or_eq with hlt | heq
  · have hcl : closure (Ioo (F.lo b) (F.hi b)) ⊆ F.supp b :=
      h.closure_subset_iff.2 fun y hy ↦ ⟨Or.inl hy.1, Or.inl hy.2⟩
    rw [closure_Ioo hlt.ne] at hcl
    obtain ⟨h1 | h1, -⟩ := hcl (left_mem_Icc.2 hlt.le)
    · exact absurd h1 (lt_irrefl _)
    obtain ⟨-, h2 | h2⟩ := hcl (right_mem_Icc.2 hlt.le)
    · exact absurd h2 (lt_irrefl _)
    exact ⟨h1.1, h2.1⟩
  · exact F.closed_of_eq b heq

end MeshFamily

namespace MeshTower

/-- **A bundle tower whose fibres are closed sets is a closed tower.** -/
theorem isClosedTower_of_isClosed_flatFib : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower →
    (∀ k x, M.Mem k x → IsClosed (M.flatFib k x)) → M.IsClosedTower
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, h => by
    refine ⟨⟨hF, fun b ↦ F.closed_of_isClosed_supp ?_⟩,
      isClosedTower_of_isClosed_flatFib T hT fun k x hx ↦ ?_⟩
    · have := h 0 (b, Fin.elim0) (mem_zero _ _)
      rwa [flatFib_cons_zero] at this
    · have := h (k + 1) (x.1.1.1, Fin.cons x.1.1.2 x.2) ((mem_cons F T k _ _ _).2 ⟨x.1.2, hx⟩)
      rwa [flatFib_cons_succ] at this

/-- The projection of a point of a stage lies in the previous stage. -/
lemma mem_init_of_mem {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    {M : MeshTower n σ} {k : ℕ} {x : B × (Fin (k + 1) → ℝ)} (hx : M.Mem (k + 1) x) :
    M.Mem k (x.1, Fin.init x.2) :=
  (M.mem_iff_exists_snoc (Nat.lt_of_succ_le hx.le) x.1 _).2
    ⟨x.2 (Fin.last k), by rw [Fin.snoc_init_self]; exact hx⟩

/-! ### Maps of mesh towers from flattened stage maps -/

section FlatHom

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- **Flattened stage maps of a map of mesh towers** over a stratified base map `φ`: at every
stage, `Φ k` covers `φ`, is triangular (it descends along the projection forgetting the last
coordinate), sends the stage into the stage and strata into strata, is increasing on the fibres
and continuous on the stage. -/
structure IsFlatHom (M : MeshTower n σ) (M' : MeshTower n σ') (φ : StratMap σ σ')
    (Φ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)) : Prop where
  fst : ∀ k x, M.Mem k x → (Φ k x).1 = φ.toFun x.1
  init : ∀ k x, M.Mem (k + 1) x → Fin.init (Φ (k + 1) x).2 = (Φ k (x.1, Fin.init x.2)).2
  mem : ∀ k x, M.Mem k x → M'.Mem k (Φ k x)
  rel : ∀ k x y, M.Rel k x y → M'.Rel k (Φ k x) (Φ k y)
  mono : ∀ k x x', M.Mem (k + 1) x → M.Mem (k + 1) x' → x.1 = x'.1 →
    Fin.init x.2 = Fin.init x'.2 → x.2 (Fin.last k) ≤ x'.2 (Fin.last k) →
    (Φ (k + 1) x).2 (Fin.last k) ≤ (Φ (k + 1) x').2 (Fin.last k)
  cont : ∀ k, Continuous fun x : {x : B × (Fin k → ℝ) // M.Mem k x} ↦ Φ k x.1

/-- A point of the plane over `B` as a point of the first stage. -/
def pt1 (q : B × ℝ) : B × (Fin 1 → ℝ) := (q.1, fun _ ↦ q.2)

namespace IsFlatHom

variable {M : MeshTower n σ} {M' : MeshTower n σ'} {φ : StratMap σ σ'}
  {Φ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)}

/-- The first coordinate of the image depends only on the first coordinate. -/
theorem apply_zero (h : IsFlatHom M M' φ Φ) : ∀ (k : ℕ) (x : B × (Fin (k + 1) → ℝ)),
    M.Mem (k + 1) x → (Φ (k + 1) x).2 0 = (Φ 1 (x.1, fun _ ↦ x.2 0)).2 0
  | 0, x, _ => by
    have e : x = (x.1, fun _ ↦ x.2 0) :=
      Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun j ↦ j.elim0) i)
    rw [← e]
  | k + 1, x, hx => by
    have e := congrFun (h.init (k + 1) x hx) 0
    have e' : Fin.init (Φ (k + 2) x).2 0 = (Φ (k + 2) x).2 0 := rfl
    rw [← e', e, h.apply_zero k _ (mem_init_of_mem hx)]
    rfl

section Bottom

variable {F : MeshFamily σ} {T : MeshTower n F.tot} {F' : MeshFamily σ'}
  {T' : MeshTower n F'.tot}

lemma mem_pt1 (q : F.total) : Mem (n := n + 1) (σ := σ) ⟨F, T⟩ 1 (pt1 q.1) :=
  ⟨q.2, mem_zero _ _⟩

lemma mem_up {k : ℕ} {p : F.total × (Fin k → ℝ)} (hp : T.Mem k p) :
    Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (p.1.1.1, Fin.cons p.1.1.2 p.2) :=
  (mem_cons F T k _ _ _).2 ⟨p.1.2, hp⟩

lemma rel_one_iff {x y : B × (Fin 1 → ℝ)} :
    Rel (n := n + 1) (σ := σ) ⟨F, T⟩ 1 x y ↔ ∃ (hx : (x.1, x.2 0) ∈ F.total)
      (hy : (y.1, y.2 0) ∈ F.total), F.tot ⟨_, hx⟩ = F.tot ⟨_, hy⟩ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ rel_zero T _ _

lemma rel_pt1 {q q' : F.total} (e : F.tot q = F.tot q') :
    Rel (n := n + 1) (σ := σ) ⟨F, T⟩ 1 (pt1 q.1) (pt1 q'.1) :=
  rel_one_iff.2 ⟨q.2, q'.2, e⟩

variable {φ : StratMap σ σ'} {Φ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)}
  (h : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ φ Φ)
include h

lemma bot_mem (q : F.total) : (φ.toFun q.1.1, (Φ 1 (pt1 q.1)).2 0) ∈ F'.total := by
  obtain ⟨h1, -⟩ := h.mem 1 _ (mem_pt1 q)
  rwa [h.fst 1 _ (mem_pt1 q)] at h1

omit h in
/-- The map of the first total spaces. -/
def botFun (h : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ φ Φ) (q : F.total) : F'.total :=
  ⟨_, h.bot_mem q⟩

lemma botFun_eq {k : ℕ} {x : B × (Fin (k + 1) → ℝ)}
    (hx : Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x)
    (hx' : ((Φ (k + 1) x).1, (Φ (k + 1) x).2 0) ∈ F'.total) :
    (⟨_, hx'⟩ : F'.total) = h.botFun ⟨(x.1, x.2 0), hx.1⟩ :=
  Subtype.ext (Prod.ext (h.fst _ _ hx) (h.apply_zero k x hx))

lemma tot_botFun_eq_of_rel {ψ : StratMap σ σ'} {Ψ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)}
    (h' : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ ψ Ψ) {q q' : F.total}
    (hr : Rel (n := n + 1) (σ := σ') ⟨F', T'⟩ 1 (Φ 1 (pt1 q.1)) (Ψ 1 (pt1 q'.1))) :
    F'.tot (h.botFun q) = F'.tot (h'.botFun q') := by
  obtain ⟨hx, hy, e⟩ := rel_one_iff.1 hr
  rwa [h.botFun_eq (k := 0) (mem_pt1 q) hx, h'.botFun_eq (k := 0) (mem_pt1 q') hy] at e

lemma continuous_botFun : Continuous h.botFun := by
  have hι : Continuous fun q : F.total ↦
      (⟨pt1 q.1, mem_pt1 q⟩ : {x : B × (Fin 1 → ℝ) // Mem (n := n + 1) (σ := σ) ⟨F, T⟩ 1 x}) :=
    ((continuous_subtypeVal.fst).prodMk
      (continuous_pi fun _ ↦ continuous_subtypeVal.snd)).subtype_mk _
  exact ((φ.continuous.comp continuous_subtypeVal.fst).prodMk
    ((continuous_apply 0).comp (continuous_snd.comp ((h.cont 1).comp hι)))).subtype_mk _

omit h in
open Classical in
/-- The map of labels of the first total spaces. -/
def botLab (h : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ φ Φ) (t : S × ℕ) : S' × ℕ :=
  if ht : ∃ q, F.tot q = t then F'.tot (h.botFun ht.choose) else (φ.lab t.1, 0)

omit h in
/-- **The map of the first 1-mesh families.** -/
def botHom (h : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ φ Φ) : MeshFamily.Hom F F' φ where
  toFun := h.botFun
  continuous := h.continuous_botFun
  lab := h.botLab
  comm q := by
    have ht : ∃ q', F.tot q' = F.tot q := ⟨q, rfl⟩
    simp only [botLab, ht, ↓reduceDIte]
    exact h.tot_botFun_eq_of_rel h (h.rel 1 _ _ (rel_pt1 ht.choose_spec.symm))
  fst _ := rfl
  mono p q hpq hle := h.mono 0 (pt1 p.1) (pt1 q.1) (mem_pt1 p) (mem_pt1 q) hpq
    (funext fun i ↦ i.elim0) hle

omit h in
/-- The flattened stage maps of the upper tower. -/
def shiftΦ (h : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ φ Φ) (k : ℕ)
    (p : F.total × (Fin k → ℝ)) : F'.total × (Fin k → ℝ) :=
  (h.botFun p.1, Fin.tail (Φ (k + 1) (p.1.1.1, Fin.cons p.1.1.2 p.2)).2)

lemma shift_mem {k : ℕ} {p : F.total × (Fin k → ℝ)} (hp : T.Mem k p) :
    T'.Mem k (h.shiftΦ k p) := by
  obtain ⟨hx, hm⟩ := h.mem (k + 1) _ (mem_up hp)
  rwa [h.botFun_eq (mem_up hp) hx] at hm

lemma shift_rel {ψ : StratMap σ σ'} {Ψ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)}
    (h' : IsFlatHom (n := n + 1) ⟨F, T⟩ ⟨F', T'⟩ ψ Ψ) {k : ℕ} {p p' : F.total × (Fin k → ℝ)}
    (hp : T.Mem k p) (hp' : T.Mem k p')
    (hr : Rel (n := n + 1) (σ := σ') ⟨F', T'⟩ (k + 1) (Φ (k + 1) (p.1.1.1, Fin.cons p.1.1.2 p.2))
      (Ψ (k + 1) (p'.1.1.1, Fin.cons p'.1.1.2 p'.2))) :
    T'.Rel k (h.shiftΦ k p) (h'.shiftΦ k p') := by
  obtain ⟨hx, hy, hr⟩ := hr
  rwa [h.botFun_eq (mem_up hp) hx, h'.botFun_eq (mem_up hp') hy] at hr

/-- **The flattened stage maps of the upper tower** form flattened stage maps over the map of the
first total spaces. -/
theorem shift : IsFlatHom T T' h.botHom.toStratMap h.shiftΦ where
  fst _ _ _ := rfl
  init k p hp := by
    simp only [shiftΦ]
    rw [← Fin.tail_init_eq_init_tail, h.init (k + 1) _ (mem_up hp), init_cons_eq]
  mem _ _ hp := h.shift_mem hp
  rel k p p' hr := h.shift_rel h hr.mem.1 hr.mem.2
    (h.rel (k + 1) _ _ ((rel_cons F T k _ _ _ _ _ _).2 ⟨p.1.2, p'.1.2, hr⟩))
  mono k p p' hp hp' h1 h2 h3 := h.mono (k + 1) _ _ (mem_up hp) (mem_up hp') (by rw [h1])
    (by rw [init_cons_eq, init_cons_eq, h1, h2]) h3
  cont k := by
    have c₁ : Continuous fun x : {x : F.total × (Fin k → ℝ) // T.Mem k x} ↦ x.1.1 :=
      continuous_fst.comp continuous_subtypeVal
    have hι : Continuous fun x : {x : F.total × (Fin k → ℝ) // T.Mem k x} ↦
        (⟨(x.1.1.1.1, Fin.cons x.1.1.1.2 x.1.2), mem_up x.2⟩ :
          {x : B × (Fin (k + 1) → ℝ) // Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x}) :=
      ((continuous_subtypeVal.comp c₁).fst.prodMk (Continuous.finCons
        (continuous_subtypeVal.comp c₁).snd (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
    exact (h.continuous_botFun.comp c₁).prodMk (continuous_pi fun i ↦
      (continuous_apply i.succ).comp (continuous_snd.comp ((h.cont (k + 1)).comp hι)))

end Bottom

end IsFlatHom

/-- **The map of mesh towers of flattened stage maps.** -/
def homOfFlat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {φ : StratMap σ σ'} →
    {Φ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)} → IsFlatHom M M' φ Φ → M.Hom M' φ
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, h => ⟨h.botHom, homOfFlat h.shift⟩

/-- **Flattened stage maps sending every point to the same stratum give maps of mesh towers
sending every point to the same stratum.** -/
theorem sameLab_homOfFlat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {φ ψ : StratMap σ σ'} →
    {Φ Ψ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)} → (h : IsFlatHom M M' φ Φ) →
    (h' : IsFlatHom M M' ψ Ψ) → (∀ k x, M.Mem k x → M'.Rel k (Φ k x) (Ψ k x)) →
    (homOfFlat h).SameLab (homOfFlat h')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, h, h', hr =>
    ⟨fun q ↦ h.tot_botFun_eq_of_rel h' (hr 1 _ (IsFlatHom.mem_pt1 q)),
      sameLab_homOfFlat h.shift h'.shift fun _ _ hp ↦
        h.shift_rel h' hp hp (hr _ _ (IsFlatHom.mem_up hp))⟩

end FlatHom

/-! ### The flattened stage maps of a map of mesh towers -/

section Flat

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {T : MeshTower n F.tot}

/-- A point of the `(k+1)`-st stage as a point of the `k`-th stage of the upper tower. -/
def down {k : ℕ} (x : {x : B × (Fin (k + 1) → ℝ) // Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x}) :
    {y : F.total × (Fin k → ℝ) // T.Mem k y} :=
  ⟨(⟨(x.1.1, x.1.2 0), x.2.1⟩, Fin.tail x.1.2), x.2.2⟩

/-- A point of the `k`-th stage of the upper tower as a point of the `(k+1)`-st stage. -/
def up {k : ℕ} (y : {y : F.total × (Fin k → ℝ) // T.Mem k y}) :
    {x : B × (Fin (k + 1) → ℝ) // Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x} :=
  ⟨(y.1.1.1.1, Fin.cons y.1.1.1.2 y.1.2), ⟨y.1.1.2, y.2⟩⟩

lemma continuous_down {k : ℕ} :
    Continuous (down : {x : B × (Fin (k + 1) → ℝ) //
      Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x} → _) :=
  (((continuous_subtypeVal.fst.prodMk ((continuous_apply 0).comp continuous_subtypeVal.snd)).subtype_mk
    _).prodMk (continuous_pi fun i ↦ (continuous_apply i.succ).comp
      continuous_subtypeVal.snd)).subtype_mk _

lemma continuous_up {k : ℕ} :
    Continuous (up : {y : F.total × (Fin k → ℝ) // T.Mem k y} → {x : B × (Fin (k + 1) → ℝ) //
      Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x}) := by
  have c₁ : Continuous fun y : {y : F.total × (Fin k → ℝ) // T.Mem k y} ↦ y.1.1.1 :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  exact (c₁.fst.prodMk (Continuous.finCons c₁.snd
    (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

end Flat

/-- **The flattened stage maps of a map of mesh towers.** -/
def Hom.flat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f →
    (k : ℕ) → {x : B × (Fin k → ℝ) // T.Mem k x} → {y : B' × (Fin k → ℝ) // T'.Mem k y}
  | _, _, _, _, _, _, _, _, _, _, _, f, _, 0, x => ⟨(f.toFun x.1.1, x.1.2), mem_zero _ _⟩
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, x => False.elim x.2
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, h⟩, k + 1, x =>
    up (Hom.flat h k (down x))

section FlatLemmas

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

lemma Hom.flat_zero {T : MeshTower n σ} {T' : MeshTower n σ'} {f : StratMap σ σ'}
    (h : T.Hom T' f) (x : {x : B × (Fin 0 → ℝ) // T.Mem 0 x}) :
    (h.flat 0 x).1 = (f.toFun x.1.1, x.1.2) := by
  cases n <;> rfl

lemma Hom.flat_succ {F : MeshFamily σ} {T : MeshTower n F.tot} {F' : MeshFamily σ'}
    {T' : MeshTower n F'.tot} {f : StratMap σ σ'}
    (h : Hom (n := n + 1) (σ := σ) (σ' := σ') ⟨F, T⟩ ⟨F', T'⟩ f) {k : ℕ}
    (x : {x : B × (Fin (k + 1) → ℝ) // Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) x}) :
    h.flat (k + 1) x = up (h.2.flat k (down x)) := by
  obtain ⟨_, _⟩ := h
  rfl

end FlatLemmas

/-- **The flattened stage maps of `homOfFlat` are the given ones.** -/
theorem flat_homOfFlat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {φ : StratMap σ σ'} →
    {Φ : ∀ k, B × (Fin k → ℝ) → B' × (Fin k → ℝ)} → (h : IsFlatHom M M' φ Φ) →
    ∀ k x, ((homOfFlat h).flat k x).1 = Φ k x.1
  | _, _, _, _, _, _, _, _, _, _, _, _, _, h, 0, x => by
    rw [Hom.flat_zero]
    exact Prod.ext (h.fst 0 _ x.2).symm (funext fun i ↦ i.elim0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, x => False.elim x.2
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, φ, Φ, h, k + 1, x => by
    have ih := flat_homOfFlat h.shift k (down x)
    rw [Hom.flat_succ]
    change (up ((homOfFlat h.shift).flat k (down x))).1 = _
    simp only [up]
    rw [ih]
    simp only [IsFlatHom.shiftΦ, down, IsFlatHom.botFun, pt1, Fin.cons_self_tail]
    refine Prod.ext (h.fst _ _ x.2).symm (funext fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i)
    · exact (h.apply_zero k x.1 x.2).symm
    · rfl

/-- **Agreeing maps of mesh towers have the same flattened stage maps.** -/
theorem Hom.flat_eq_of_agree : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → {h : T.Hom T' f} →
    {h' : T.Hom T' g} → h.Agree h' → (∀ b, f.toFun b = g.toFun b) → ∀ k x,
    h.flat k x = h'.flat k x
  | _, _, _, _, _, _, _, _, _, _, _, _, _, h, h', _, hfg, 0, x => by
    refine Subtype.ext ?_
    rw [Hom.flat_zero, Hom.flat_zero, hfg]
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, x => False.elim x.2
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩, _, k + 1, x => by
    exact congrArg up (Hom.flat_eq_of_agree a e k (down x))

/-- **Maps of mesh towers sending every point to the same stratum have flattened stage maps
sending every point to the same stratum.** -/
theorem Hom.rel_flat_of_sameLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → {h : T.Hom T' f} →
    {h' : T.Hom T' g} → h.SameLab h' → (∀ b, σ' (f.toFun b) = σ' (g.toFun b)) → ∀ k x,
    T'.Rel k (h.flat k x).1 (h'.flat k x).1
  | _, _, _, _, _, _, _, _, _, _, T', _, _, h, h', _, hfg, 0, x => by
    rw [Hom.flat_zero, Hom.flat_zero, rel_zero]
    exact hfg _
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, x => False.elim x.2
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩, _, k + 1, x => by
    exact ⟨_, _, Hom.rel_flat_of_sameLab a e k (down x)⟩

/-- **The flattened stage maps of a continuous family of maps of mesh towers are jointly
continuous**, when the base maps are. -/
theorem Hom.continuous_flat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {X : Type w} → [TopologicalSpace X] →
    {f : X → StratMap σ σ'} → (h : ∀ x, T.Hom T' (f x)) → Hom.IsContFam h →
    (Continuous fun p : X × B ↦ (f p.1).toFun p.2) → ∀ k,
    Continuous fun p : X × {x : B × (Fin k → ℝ) // T.Mem k x} ↦ ((h p.1).flat k p.2).1
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, hf, 0 => by
    simp only [Hom.flat_zero]
    exact (hf.comp (continuous_fst.prodMk (continuous_subtypeVal.fst.comp continuous_snd))).prodMk
      (continuous_subtypeVal.snd.comp continuous_snd)
  | 0, B, _, _, _, _, _, _, _, T, _, X, _, _, _, _, _, k + 1 => by
    have : IsEmpty {x : B × (Fin (k + 1) → ℝ) // T.Mem (k + 1) x} := ⟨fun x ↦ x.2⟩
    exact continuous_of_discreteTopology
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, X, _, f, h, ⟨hc, hk⟩, _, k + 1 => by
    have ih := Hom.continuous_flat (fun x ↦ Sigma.snd (h x)) hk hc k
    simp only [Hom.flat_succ]
    exact continuous_subtypeVal.comp (continuous_up.comp ((ih.comp
      (continuous_fst.prodMk (continuous_down.comp continuous_snd))).subtype_mk _))

end MeshTower

/-! ### Framed homeomorphisms as maps of mesh towers -/

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **An `n`-mesh with closed stages is a closed tower.** -/
theorem isClosedTower_of_isClosed {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hZ : ∀ k, IsClosed (Z k)) : M.IsClosedTower := by
  refine M.isClosedTower_of_isClosed_flatFib hM fun k x hx ↦ ?_
  rcases (Mem.le hx).lt_or_eq with hk | rfl
  · have e : M.flatFib k x =
        (fun a ↦ Fin.snoc (α := fun _ ↦ ℝ) x.2 a) ⁻¹' Z ⟨k + 1, by omega⟩ := by
      ext a
      exact hMZ ⟨k + 1, by omega⟩ _
    rw [e]
    exact (hZ _).preimage (Continuous.finSnoc (A := fun _ ↦ ℝ) continuous_const continuous_id)
  · have e : M.flatFib k x = ∅ :=
      eq_empty_of_forall_notMem fun a ha ↦ by have := Mem.le ha; omega
    rw [e]
    exact isClosed_empty

namespace FramedHomeo

open Classical in
/-- The flattened stage maps of a framed homeomorphism: `E` on the supports, the identity
elsewhere. -/
def flatMap (E : FramedHomeo Z W) (k : ℕ) (x : PUnit.{1} × (Fin k → ℝ)) :
    PUnit.{1} × (Fin k → ℝ) :=
  if h : ∃ hk : k < n + 1, x.2 ∈ Z ⟨k, hk⟩ then ((), (E.e ⟨k, h.1⟩ ⟨x.2, h.2⟩).1) else x

lemma flatMap_apply (E : FramedHomeo Z W) {k : ℕ} (hk : k < n + 1)
    {x : PUnit.{1} × (Fin k → ℝ)} (hx : x.2 ∈ Z ⟨k, hk⟩) :
    E.flatMap k x = ((), (E.e ⟨k, hk⟩ ⟨x.2, hx⟩).1) := by
  have h : ∃ hk : k < n + 1, x.2 ∈ Z ⟨k, hk⟩ := ⟨hk, hx⟩
  simp only [flatMap, h, ↓reduceDIte]

end FramedHomeo

/-- **A framed homeomorphism carrying strata into strata gives flattened stage maps of a map of
mesh towers.** -/
theorem isFlatHom_flatMap {M M' : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hM'W : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k ((), v) ↔ v ∈ W k)
    (E : FramedHomeo Z W)
    (hE : ∀ (k : Fin (n + 1)) (a b : Z k), M.Rel k ((), a.1) ((), b.1) →
      M'.Rel k ((), (E.e k a).1) ((), (E.e k b).1)) :
    IsFlatHom M M' (StratMap.id pointStrat) E.flatMap where
  fst _ _ _ := rfl
  init k x hx := by
    have hk : k + 1 < n + 1 := Nat.lt_succ_of_le hx.le
    have hz := (hMZ ⟨k + 1, hk⟩ x.2).1 hx
    have hi := (hMZ ⟨k, by omega⟩ _).1 (mem_init_of_mem hx)
    rw [E.flatMap_apply hk hz, E.flatMap_apply (x := (x.1, Fin.init x.2)) (by omega) hi]
    exact E.framed k (by omega) ⟨x.2, hz⟩ hi
  mem k x hx := by
    have hk := Nat.lt_succ_of_le hx.le
    rw [E.flatMap_apply hk ((hMZ ⟨k, hk⟩ x.2).1 hx)]
    exact (hM'W ⟨k, hk⟩ _).2 (E.e _ _).2
  rel k x y hr := by
    obtain ⟨hx, hy⟩ := hr.mem
    have hk := Nat.lt_succ_of_le hx.le
    rw [E.flatMap_apply hk ((hMZ ⟨k, hk⟩ x.2).1 hx), E.flatMap_apply hk ((hMZ ⟨k, hk⟩ y.2).1 hy)]
    exact hE ⟨k, hk⟩ ⟨x.2, _⟩ ⟨y.2, _⟩ hr
  mono k x x' hx hx' _ hi hle := by
    have hk : k < n := Nat.lt_of_succ_le hx.le
    have hz := (hMZ ⟨k + 1, by omega⟩ x.2).1 hx
    have hz' := (hMZ ⟨k + 1, by omega⟩ x'.2).1 hx'
    rw [E.flatMap_apply (by omega) hz, E.flatMap_apply (by omega) hz']
    rcases hle.lt_or_eq with hlt | heq
    · exact (E.mono k hk ⟨_, hz⟩ ⟨_, hz'⟩ hi hlt).le
    · have e : (⟨x.2, hz⟩ : Z ⟨k + 1, by omega⟩) = ⟨x'.2, hz'⟩ := Subtype.ext (by
        show x.2 = x'.2
        rw [← Fin.snoc_init_self x.2, ← Fin.snoc_init_self x'.2, hi, heq])
      rw [e]
  cont k := by
    by_cases hk : k < n + 1
    · have hc : Continuous fun x : {x : PUnit.{1} × (Fin k → ℝ) // M.Mem k x} ↦
          ((() : PUnit.{1}), (E.e ⟨k, hk⟩ ⟨x.1.2, (hMZ ⟨k, hk⟩ x.1.2).1 x.2⟩).1) :=
        continuous_const.prodMk (continuous_subtypeVal.comp ((E.e _).continuous.comp
          ((continuous_subtypeVal.snd).subtype_mk _)))
      exact hc.congr fun x ↦ (E.flatMap_apply hk _).symm
    · have : IsEmpty {x : PUnit.{1} × (Fin k → ℝ) // M.Mem k x} :=
        ⟨fun x ↦ hk (Nat.lt_succ_of_le x.2.le)⟩
      exact continuous_of_discreteTopology

/-! ### The homotopy -/

/-- **The flat framed Hauptvermutung for compact supports, with the homotopy**, in dimension `n`
(DD arXiv:2112.14700, Cor 5.6, compact supports): under the hypotheses of
`FlatFramedHauptvermutungCompact n`, the framed homeomorphism `E` is homotopic, stage by stage, to
a piecewise linear framed homeomorphism `E'` keeping the labels, through maps that send every
point into the cell of the coarsest refining mesh of `g` of its image under `E` (so the homotopy
is constant on cells, and keeps the labels).  Proved for every `n` as
`NMesh.flatFramedHauptvermutungCompactHtpy`. -/
def FlatFramedHauptvermutungCompactHtpy (n : ℕ) : Prop :=
  ∀ (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f) →
    (∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) →
    (∀ k, IsCompact (Z k)) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ E' : FramedHomeo Z W, E'.IsPL ∧ (∀ z, g (E'.e _ z) = f z) ∧
        ∃ H : ∀ k, ContinuousMap.Homotopy (E.e k).toContinuousMap (E'.e k).toContinuousMap,
          (∀ s z, g (H (Fin.last n) (s, z)) = f z) ∧
          ∀ m' : ∀ k : Fin (n + 1), Setoid (W k), IsCoarsest (refiningNMeshes W g) m' →
            ∀ k s z, m' k (H k (s, z)) (E.e k z)

/-- **The flat framed Hauptvermutung for compact supports, with the homotopy**, in every dimension
(DD arXiv:2112.14700, Cor 5.6, compact supports).  The piecewise linear `E'` of
`flatFramedHauptvermutungCompact_sameCells` sends every point into the same cell of the coarsest
refining mesh of `g` as `E`.  The coarsest refining meshes of `f` and `g` are closed towers, since
the supports are compact, and `E`, `E'` give maps of mesh towers between them
(`isFlatHom_flatMap`, `MeshTower.homOfFlat`) sending every point to the same stratum.  As in DD's
proof by weak faithfulness (DD Prop 4.99, via Prop 4.102), lifting the constant homotopy of the
base map (`MeshTower.exists_lift`) connects them by a continuous family of maps of mesh towers
sending every point to the same stratum; its flattened stage maps are the homotopy. -/
theorem flatFramedHauptvermutungCompactHtpy (n : ℕ) : FlatFramedHauptvermutungCompactHtpy n := by
  intro Z W I f g hf hg hM hN hc E hEfg
  obtain ⟨E', hE'PL, hE'lab, hcell⟩ :=
    flatFramedHauptvermutungCompact_sameCells hf hg hM hN hc E hEfg
  obtain ⟨M, hMB, hMR⟩ := hM
  obtain ⟨M', hM'B, hM'R⟩ := hN
  have hWc : ∀ k, IsCompact (W k) := by
    intro k
    have : CompactSpace (Z k) := isCompact_iff_compactSpace.1 (hc k)
    have h := isCompact_range (continuous_subtypeVal.comp (E.e k).continuous)
    rwa [(E.e k).surjective.range_comp, Subtype.range_coe] at h
  obtain ⟨N, T, -, hT, hlab, -⟩ := PLSecMesh.exists_secTower_coarsest hf hMB hMR hc
  obtain ⟨N'', T'', -, hT'', hlab'', -⟩ := PLSecMesh.exists_secTower_coarsest hg hM'B hM'R hWc
  have hne : (refiningNMeshes Z f).Nonempty := ⟨_, PLSecMesh.mem_refiningNMeshes hT hlab⟩
  have hWb : FibBdd W :=
    fibBdd_of_mem_refiningMeshesIf (PLSecMesh.mem_refiningNMeshes hT'' hlab'')
  have hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z') := fun z z' ↦ by
    rw [hEfg, hEfg]
  obtain ⟨m, hm, hm'⟩ := exists_coarsest_nMesh_transport E hWb hfg hne
  set m' := piSetoidCongr (fun k ↦ (E.e k).toEquiv) m
  have hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b := fun k a b ↦ by
    change m k ((E.e k).symm (E.e k a)) ((E.e k).symm (E.e k b)) ↔ m k a b
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  obtain ⟨M₀, hM₀B, -, hM₀Z, hM₀m, -⟩ := hm.mem
  obtain ⟨M₁, hM₁B, -, hM₁W, hM₁m, hmg⟩ := hm'.mem
  have hM₀c := isClosedTower_of_isClosed hM₀B hM₀Z fun k ↦ (hc k).isClosed
  have hM₁c := isClosedTower_of_isClosed hM₁B hM₁W fun k ↦ (hWc k).isClosed
  have hrel₀ : ∀ k (a b : Z k), M₀.Rel k ((), a.1) ((), b.1) ↔ m k a b := fun k a b ↦ by
    rw [hM₀m k, stageSetoid_iff (fun v hv ↦ (hM₀Z k v).2 hv)]
  have hrel₁ : ∀ k (a b : W k), M₁.Rel k ((), a.1) ((), b.1) ↔ m' k a b := fun k a b ↦ by
    rw [hM₁m k, stageSetoid_iff (fun v hv ↦ (hM₁W k v).2 hv)]
  have hc' : ∀ k (z : Z k), m' k (E'.e k z) (E.e k z) := hcell m' hm'
  have hΦ := isFlatHom_flatMap hM₀Z hM₁W E fun k a b h ↦
    (hrel₁ k _ _).2 ((hE k a b).2 ((hrel₀ k a b).1 h))
  have hΦ' := isFlatHom_flatMap hM₀Z hM₁W E' fun k a b h ↦
    (hrel₁ k _ _).2 (Setoid.trans' _ (Setoid.trans' _ (hc' k a) ((hE k a b).2 ((hrel₀ k a b).1 h)))
      (Setoid.symm' _ (hc' k b)))
  have hmem : ∀ (k : Fin (n + 1)) (z : Z k), M₀.Mem k ((), z.1) := fun k z ↦ (hM₀Z k z.1).2 z.2
  have hsame : ∀ k x, M₀.Mem k x → M₁.Rel k (E.flatMap k x) (E'.flatMap k x) := by
    intro k x hx
    have hk := Nat.lt_succ_of_le hx.le
    have hz := (hM₀Z ⟨k, hk⟩ x.2).1 hx
    rw [E'.flatMap_apply hk hz, E.flatMap_apply hk hz]
    exact (hrel₁ ⟨k, hk⟩ _ _).2 (Setoid.symm' _ (hc' _ _))
  -- the two maps of mesh towers, as a family over `Bool`
  let h : Bool → M₀.Hom M₁ (StratMap.id pointStrat) := fun b ↦ cond b (homOfFlat hΦ') (homOfFlat hΦ)
  have hl : ∀ b, (h b).SameLab (h true) := by
    intro b
    cases b
    · exact sameLab_homOfFlat hΦ hΦ' hsame
    · exact sameLab_homOfFlat hΦ' hΦ' fun k x hx ↦ Rel.refl (hΦ'.mem k x hx)
  have hk := Hom.isContFam_of_continuous hM₀c h continuous_of_discreteTopology
  obtain ⟨H, hH, hHl, hH0, hH1⟩ := exists_lift (M₀.hasCells hM₀c) hM₁c true
    (f := fun _ ↦ StratMap.id pointStrat) (fun p ↦ p.2) continuous_snd (fun _ _ ↦ rfl)
    (g := id) (fun _ ↦ rfl) h hk hl (f' := fun _ ↦ StratMap.id pointStrat) (fun p ↦ p.2)
    continuous_snd (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  -- the flattened homotopy
  have hcont := Hom.continuous_flat H hH continuous_snd
  let G : ∀ k : Fin (n + 1), unitInterval × Z k → W k := fun k p ↦
    ⟨((H (false, p.1)).flat k ⟨((), p.2.1), hmem k p.2⟩).1.2,
      (hM₁W k _).1 ((H (false, p.1)).flat k ⟨((), p.2.1), hmem k p.2⟩).2⟩
  have hGc : ∀ k, Continuous (G k) := fun k ↦
    (continuous_snd.comp ((hcont k).comp (((continuous_const.prodMk continuous_id).comp
      continuous_fst).prodMk ((continuous_const.prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)))).subtype_mk _
  have hflat : ∀ (s : unitInterval) k (z : Z k) (b : Bool), (H (false, s)).Agree (h b) →
      (G k (s, z)).1 = ((h b).flat k ⟨((), z.1), hmem k z⟩).1.2 := fun s k z b ha ↦ by
    change ((H (false, s)).flat k _).1.2 = _
    rw [Hom.flat_eq_of_agree ha (fun _ ↦ rfl)]
  have hG0 : ∀ k (z : Z k), G k (0, z) = E.e k z := fun k z ↦
    Subtype.ext ((hflat 0 k z false (hH0 false)).trans (by
      change ((homOfFlat hΦ).flat k _).1.2 = _
      rw [flat_homOfFlat hΦ, E.flatMap_apply k.2 z.2]))
  have hG1 : ∀ k (z : Z k), G k (1, z) = E'.e k z := fun k z ↦
    Subtype.ext ((hflat 1 k z true (hH1 false)).trans (by
      change ((homOfFlat hΦ').flat k _).1.2 = _
      rw [flat_homOfFlat hΦ', E'.flatMap_apply k.2 z.2]))
  have hcellG : ∀ k s (z : Z k), m' k (G k (s, z)) (E.e k z) := by
    intro k s z
    have hr := Hom.rel_flat_of_sameLab (hHl (false, s)) (fun _ ↦ rfl) k ⟨((), z.1), hmem k z⟩
    have e : ((h true).flat k ⟨((), z.1), hmem k z⟩).1 = ((), (E'.e k z).1) := by
      change ((homOfFlat hΦ').flat k _).1 = _
      rw [flat_homOfFlat hΦ', E'.flatMap_apply k.2 z.2]
    rw [e] at hr
    exact Setoid.trans' _ ((hrel₁ k (G k (s, z)) (E'.e k z)).1 hr) (hc' k z)
  refine ⟨E', hE'PL, hE'lab, fun k ↦ ⟨⟨G k, hGc k⟩, hG0 k, hG1 k⟩, fun s z ↦ ?_,
    fun m'' hm'' k s z ↦ ?_⟩
  · exact (hmg (hcellG (Fin.last n) s z)).trans (hEfg z)
  · rw [hm''.unique hm']
    exact hcellG k s z

end NMesh

end FCT.Mesh
