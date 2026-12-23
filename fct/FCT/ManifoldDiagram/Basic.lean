module

public import FCT.ManifoldDiagram.CoarseningFibres
public import FCT.Geometry.ReducedBrace
public import FCT.Geometry.RegularBottom
public import FCT.Geometry.TangleLinks
public import FCT.Geometry.Singularity

/-!
# Combinatorial manifold diagrams (MD arXiv:2208.13758, §2.2)

MD defines a combinatorial manifold diagram as a normalised open stratified truss which is
*combinatorially conical* at every point (MD Defn. 2.2.9 and Defn. 2.2.10): the normalised
stratified neighbourhood of `x` splits as a product of the open `k`-cube truss with a stratified
open cone.  We formalise this with poset labels, faces ordered generic `≤` special, so that the
open star of `x` is `Set.Iic x` (the local brace).

* `LSTower.ccs`: **the connected component splitting** of a poset labelling (MD Rmk 1.2.51,
  Rmk 1.2.53): a cell is labelled by the component of its label fibre that contains it.
  `relabel_ccs`, `isCompRefining_ccs`, `isStrat_ccs`.
* `LSTower.stratNbhd A x`: **the stratified neighbourhood** of `x` (MD Defn. 2.2.2), the
  component splitting of the restriction of the labels to the local brace of `x`.
* `LSTower.IsStratOpenCone`: **a stratified open cone** (MD Defn. 2.2.4 with Defn. 2.2.5): a
  fibrewise open tower with a top cell, singular at every level, that is its own stratum.
* `LSTower.IsPointCone`, `LSTower.IsCubeCone N`: `N` is isomorphic to the product of the open
  `k`-cube truss with a stratified open cone, the cube factor being the bottom `k` levels.  For
  `k = n` the cone factor is the base, which is a point cone.
* **`LSTower.isCubeCone_iff`**: for a normal fibrewise-open tower with a top cell `t` and labels
  in a poset, `N` splits as a cube times a cone iff the signature of `t` is transversal and `t`
  is its own stratum (*splitting off the maximal cube factor*).
* `LSTower.IsCombConicalAt A x`: the normal form of the stratified neighbourhood of `x` splits as
  a cube times a cone.  **`LSTower.isCombConicalAt_iff`**: for fibrewise-open `A` this holds iff
  `A.ConeCrit x`: the transverse signature of `x` is transversal and the apex is alone in its
  label in the normal form of the plain local brace.  So the component splitting can be computed
  after normalising.
* `LSTower.IsCombMDiag`: **combinatorial manifold diagrams**, and `IsCombMDiag.isCMD`: they are
  combinatorial manifold diagrams in the sense of transversal transverse signatures.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ u₂

namespace STower

variable {B : PartOrd.{u}}

/-- **Below a top cell that is regular at every level, the projection to the base is
injective.** -/
theorem proj_injective_of_isTop : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) {t : F},
    IsTop t → (∀ i, T.dimSig t i = 1) → Function.Injective T.proj
  | 0, _, .base, _, _, _ => Function.injective_id
  | _ + 1, _, .snoc T p, t, ht, hs => by
    have hlast := hs (Fin.last _)
    rw [dimSig_snoc, Fin.snoc_last] at hlast
    have htop : IsTop (p.proj t) := fun e => by
      obtain ⟨⟨a, rfl⟩⟩ := (p.fibre e).nonempty
      exact p.proj.monotone (ht a)
    have hT : Function.Injective T.proj := proj_injective_of_isTop T htop fun i => by
      have := hs i.castSucc
      rwa [dimSig_snoc, Fin.snoc_castSucc] at this
    have hp : Function.Injective p.proj := fun a b hab => congrArg Subtype.val
      ((p.subsingleton_fibre_of_isTop ht hlast (p.proj b)).elim ⟨a, hab⟩ ⟨b, rfl⟩)
    rw [proj_snoc]
    exact hT.comp hp

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-! ### Connected component splitting -/

/-- The labels of a poset-labelled tower, as a monotone map. -/
def labelHom (A : LSTower B n P) : A.top →o P := ⟨A.label.obj, A.label.monotone⟩

/-- **The connected component splitting** of a poset labelling (MD Rmk 1.2.51, Rmk 1.2.53):
every cell is labelled by the component of its label fibre that contains it. -/
def ccs (A : LSTower B n P) : LSTower B n (Comp A.labelHom) :=
  ⟨A.top, A.tower, (Comp.mk A.labelHom).monotone.functor⟩

lemma relabel_ccs (A : LSTower B n P) : A.ccs.relabel (Comp.lbl A.labelHom) = A := by
  rcases A with ⟨At, AT, AL⟩
  change LSTower.mk At AT _ = LSTower.mk At AT AL
  congr 1

lemma isCompRefining_ccs (A : LSTower B n P) : A.ccs.IsCompRefining (Comp.lbl A.labelHom) :=
  fun _ _ h => Comp.mk_eq_mk_iff.2 h

/-- The component splitting is a stratification (MD Rmk 1.2.51). -/
lemma isStrat_ccs (A : LSTower B n P) : A.ccs.IsStrat := Comp.isCQuot_mk

/-- **The stratified neighbourhood** of `x` (MD Defn. 2.2.2): the connected component splitting
of the labels restricted to the local brace of `x`. -/
def stratNbhd (A : LSTower B n P) (x : A.top) :
    LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) n
      (Comp (A.localBraceOver x _ rfl).labelHom) :=
  (A.localBraceOver x _ rfl).ccs

/-! ### Cubes and cones -/

/-- `t` is **its own stratum**: no other cell carries its label. -/
def IsOwnStratum {C : Type*} [Category C] (N : LSTower B n C) (t : N.top) : Prop :=
  ∀ y, N.label.obj y = N.label.obj t → y = t

/-- **A stratified open cone** (MD Defn. 2.2.4 with Defn. 2.2.5): a fibrewise-open tower with a
top cell, singular at every level, that is its own stratum. -/
def IsStratOpenCone {C : Type*} [Category C] (U : LSTower B n C) : Prop :=
  U.tower.IsFibOpen ∧ ∃ t, IsTop t ∧ (∀ i, U.tower.dimSig t i = 0) ∧ U.IsOwnStratum t

/-- **A point cone** on the base: a labelling of the base with a top element that is its own
stratum. -/
def IsPointCone {C : Type*} [Category C] (K : B ⥤ C) : Prop :=
  ∃ b, IsTop b ∧ ∀ b', K.obj b' = K.obj b → b' = b

/-- **`N` is a cube times a cone** (MD Defn. 2.2.9, the right-hand side of
`⟦T^{≤x}⟧ = O𝕋^k × C_x`): either `N` is isomorphic to the unit tower on a point cone
(`k = n`), or to the `k`-fold shift of a stratified open cone of height `m + 1` with
`m + k + 1 = n`.  The open `k`-cube truss (MD Term. 2.2.8) is the tower of `k` unit bundles,
and the product puts it on the lower levels (MD Defn. 2.2.7). -/
def IsCubeCone {C : Type*} [Category C] (N : LSTower B n C) : Prop :=
  (∃ K : B ⥤ C, IsPointCone K ∧ ∃ c : Coarsening N (unitL B n K), c.IsIso) ∨
    ∃ (m k : ℕ) (h : m + k + 1 = n) (U : LSTower B (m + 1) C),
      U.IsStratOpenCone ∧ ∃ c : Coarsening N (h ▸ U.shift k), c.IsIso

lemma Coarsening.IsIso.injective {C : Type*} [Category C] {A D : LSTower B n C}
    {c : Coarsening A D} (hc : c.IsIso) : Function.Injective c.toFun := by
  obtain ⟨d, hcd, -⟩ := hc
  intro a b h
  have e : ∀ s, d.toFun (c.toFun s) = s := fun s =>
    DFunLike.congr_fun (congrArg Coarsening.toFun hcd) s
  rw [← e a, ← e b]
  exact congrArg d.toFun h

lemma Coarsening.isTop_map {C : Type*} [Category C] {A D : LSTower B n C} (c : Coarsening A D)
    {t : A.top} (ht : IsTop t) : IsTop (c.toFun t) := fun e => by
  obtain ⟨a, rfl⟩ := c.surjective e
  exact c.toFun.monotone (ht a)

lemma label_obj_eq {C : Type*} [Category C] {A D : LSTower B n C} (c : Coarsening A D)
    (e : A.top) : D.label.obj (c.toFun e) = A.label.obj e :=
  Functor.congr_obj c.label e

/-- Own strata are carried back along isomorphisms. -/
lemma IsOwnStratum.of_isIso {C : Type*} [Category C] {A D : LSTower B n C} {c : Coarsening A D}
    (hc : c.IsIso) {t : A.top} (h : D.IsOwnStratum (c.toFun t)) : A.IsOwnStratum t :=
  fun y hy => hc.injective (h _ (by rw [label_obj_eq, label_obj_eq, hy]))

/-- Own strata are carried forward along coarsenings. -/
lemma IsOwnStratum.map {C : Type*} [Category C] {A D : LSTower B n C} (c : Coarsening A D)
    {t : A.top} (h : A.IsOwnStratum t) : D.IsOwnStratum (c.toFun t) := fun y hy => by
  obtain ⟨s, rfl⟩ := c.surjective y
  rw [h s (by rw [← label_obj_eq c, ← label_obj_eq c t, hy])]

/-- The point-cone branch: a cell regular at every level of a normal tower, alone in its
stratum, makes the tower the unit tower on a point cone. -/
theorem exists_pointCone (N : LSTower B n P) (hN : N.IsNormal) {t : N.top} (ht : IsTop t)
    (hs : ∀ i, N.tower.dimSig t i = 1) (ho : N.IsOwnStratum t) :
    ∃ K : B ⥤ P, IsPointCone K ∧ ∃ c : Coarsening N (unitL B n K), c.IsIso := by
  have hinj := N.tower.proj_injective_of_isTop ht hs
  have hpc := STower.isCoarsening_proj N.tower
  have hsurj : Function.Surjective N.tower.proj := hpc.surjective
  set g := Function.surjInv hsurj
  have hg : ∀ s, g (N.tower.proj s) = s := fun s => hinj (Function.surjInv_eq hsurj _)
  have hmono : Monotone fun b => N.label.obj (g b) := by
    intro b b' hb
    obtain ⟨s', rfl⟩ := hsurj b'
    obtain ⟨s, hs, rfl⟩ := hpc.exists_le_of_le_map hb
    show N.label.obj (g _) ≤ N.label.obj (g _)
    rw [hg, hg]
    exact (N.label.map (homOfLE hs)).le
  let K : B ⥤ P := hmono.functor
  have hK : N.tower.proj.monotone.functor ⋙ K = N.label :=
    StratCoarsening.functor_ext fun s => by
      change N.label.obj (g (N.tower.proj s)) = _
      rw [hg]
  refine ⟨K, ⟨N.tower.proj t, STower.isTop_proj _ ht, fun b' hb' => ?_⟩, N.collapse K hK,
    hN.isIso ⟨_, N.collapse K hK⟩⟩
  obtain ⟨s, rfl⟩ := hsurj b'
  change N.label.obj (g (N.tower.proj s)) = N.label.obj (g (N.tower.proj t)) at hb'
  rw [hg, hg] at hb'
  rw [ho s hb']

/-- **Splitting off the maximal cube factor.**  A normal fibrewise-open tower with a top cell `t`
and poset labels is a cube times a cone iff the signature of `t` is transversal and `t` is its own
stratum. -/
theorem isCubeCone_iff (N : LSTower B n P) (hN : N.IsNormal) (hO : N.tower.IsFibOpen) {t : N.top}
    (ht : IsTop t) : N.IsCubeCone ↔ IsTransversal (N.tower.dimSig t) ∧ N.IsOwnStratum t := by
  constructor
  · rintro (⟨K, ⟨b, hb, hK⟩, c, hc⟩ | ⟨m, k, rfl, U, ⟨-, u, hu, hu0, huo⟩, c, hc⟩)
    · have hs : N.tower.dimSig t = fun _ => 1 := by
        rw [← hc.dimSig_eq t]; exact STower.dimSig_unit n _
      refine ⟨hs ▸ isTransversal_one n, IsOwnStratum.of_isIso hc fun y hy => ?_⟩
      have h1 : c.toFun t = b := le_antisymm (hb _) (c.isTop_map ht b)
      change K.obj y = K.obj (c.toFun t) at hy
      rw [h1] at hy ⊢
      exact hK y hy
    · have h1 : c.toFun t = u := le_antisymm (hu _) (c.isTop_map ht u)
      have hsig := hc.dimSig_eq t
      rw [h1] at hsig
      have hval : ∀ i : Fin (m + k + 1), N.tower.dimSig t i = if (i : ℕ) < k then 1 else 0 := by
        intro i
        rw [← hsig]
        split_ifs with hi
        · exact STower.dimSig_shift_lt _ k u i hi
        · have := STower.dimSig_shift_add U.tower k u ⟨i - k, by omega⟩
          rw [show (⟨k + (i - k : ℕ), by omega⟩ : Fin (m + k + 1)) = i from
            Fin.ext (by simp; omega)] at this
          exact this.trans (hu0 _)
      have htot : totalDim (N.tower.dimSig t) = k := by
        rw [totalDim, Finset.sum_congr rfl fun i _ => congrArg Fin.val (hval i)]
        simp only [apply_ite, Fin.val_one, Fin.val_zero]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
        rw [show (Finset.univ.filter fun i : Fin (m + k + 1) => (i : ℕ) < k) =
          Finset.univ.filter (fun i : Fin (m + k + 1) => (i : ℕ) < k) from rfl]
        rw [Fin.card_filter_val_lt]
        omega
      refine ⟨fun i => ?_, IsOwnStratum.of_isIso hc (h1 ▸ huo)⟩
      rw [htot, hval i]
      split_ifs <;> rfl
  · rintro ⟨hT, ho⟩
    obtain ⟨k, hk⟩ : ∃ k, totalDim (N.tower.dimSig t) = k := ⟨_, rfl⟩
    have hkn : k ≤ n := by
      rw [← hk]
      calc totalDim (N.tower.dimSig t) ≤ totalDim (fun _ : Fin n => (1 : Fin 2)) :=
            totalDim_mono fun i => Fin.le_last _
        _ = n := totalDim_one n
    rcases Nat.eq_or_lt_of_le hkn with hkn | hkn
    · refine .inl (N.exists_pointCone hN ht (fun i => Fin.ext ?_) ho)
      rw [hT.apply_eq hk i, hkn]
      simp [i.isLt]
    · obtain ⟨m, rfl⟩ : ∃ m, m + k + 1 = n := ⟨n - k - 1, by omega⟩
      obtain ⟨U, c, hc⟩ := exists_isIso_shift k N ht fun i hi => by
        rw [hT.apply_eq hk i]; simp [hi]
      refine .inr ⟨m, k, rfl, U, ⟨?_, c.toFun t, c.isTop_map ht, fun i => ?_,
        ho.map c⟩, c, hc⟩
      · exact STower.IsFibOpen.of_shift k (c.isCoarsening.isFibOpen hO)
      · have := STower.dimSig_shift_add U.tower k (c.toFun t) i
        change (U.shift k).tower.dimSig (c.toFun t) _ = _ at this
        rw [← this, hc.dimSig_eq t, hT.apply_eq hk]
        simp

/-! ### Combinatorial conicality -/

/-- **`A` is combinatorially conical at `x`** (MD Defn. 2.2.9): the normal form of the stratified
neighbourhood of `x` is a cube times a cone. -/
def IsCombConicalAt (A : LSTower B n P) (x : A.top) : Prop :=
  (A.stratNbhd x).nf.tgt.IsCubeCone

/-- **A combinatorial manifold diagram** (MD Defn. 2.2.10): a normalised open stratified tower that
is combinatorially conical at every cell. -/
def IsCombMDiag (A : LSTower B n P) : Prop :=
  A.IsStrat ∧ A.tower.IsFibOpen ∧ A.IsNormal ∧ ∀ x, A.IsCombConicalAt x

/-- A terminal coarsening can be precomposed with an isomorphism. -/
theorem isTop_precomp {C : Type*} [Category C] {L₁ L₂ : LSTower B n C} (i : Coarsening L₁ L₂)
    (j : Coarsening L₂ L₁) (hji : ∀ s, i.toFun (j.toFun s) = s) {R : Out L₂} (hR : IsTop R) :
    IsTop (⟨R.tgt, i.comp R.map⟩ : Out L₁) := by
  intro R'
  obtain ⟨h, eh⟩ := hR ⟨R'.tgt, j.comp R'.map⟩
  refine ⟨h, Coarsening.ext fun s => ?_⟩
  have e1 : h.toFun (R'.map.toFun (j.toFun (i.toFun s))) = R.map.toFun (i.toFun s) :=
    DFunLike.congr_fun (congrArg Coarsening.toFun eh) (i.toFun s)
  have hij : j.toFun (i.toFun s) = s := by
    obtain ⟨s', rfl⟩ := j.surjective s
    rw [hji]
  rw [hij] at e1
  exact e1

/-- The identity coarsening of a tower onto an equal tower with the same top and tower. -/
def Coarsening.ofLabel {C : Type*} [Category C] (T : PartOrd.{u}) (S : STower B n T)
    {L L' : T ⥤ C} (h : L = L') : Coarsening ⟨T, S, L⟩ ⟨T, S, L'⟩ :=
  ⟨OrderHom.id, STower.IsCoarsening.id S, h ▸ rfl⟩

/-- **Combinatorial conicality is the cone criterion** (MD Defn. 2.2.9 against the criterion on
normalised local braces): for a fibrewise-open tower the normalised stratified neighbourhood of
`x` is a cube times a cone iff the transverse signature of `x` is transversal and the apex is alone
in its label in the normal form of the local brace. -/
theorem isCombConicalAt_iff (A : LSTower B n P) (hA : A.tower.IsFibOpen) (x : A.top) :
    A.IsCombConicalAt x ↔ A.ConeCrit x := by
  set L := A.localBraceOver x _ rfl
  set S := A.stratNbhd x
  have hS : S.IsCompRefining (Comp.lbl L.labelHom) := isCompRefining_ccs L
  have hO : S.nf.tgt.tower.IsFibOpen :=
    S.nf.map.isCoarsening.isFibOpen (A.tower.isFibOpen_localBraceOver hA x _ rfl)
  rw [IsCombConicalAt, isCubeCone_iff _ (isNormal_tgt_of_isTop (isTop_nf S)) hO
    (S.nf.map.isTop_map (t := A.apex x) fun e => e.2)]
  -- a terminal coarsening of the plain local brace built from the normal form of `S`
  have hR := isTop_relabel hS (isTop_nf S)
  let i : Coarsening L (S.relabel (Comp.lbl L.labelHom)) :=
    Coarsening.ofLabel L.top L.tower (StratCoarsening.functor_ext fun _ => rfl)
  let j : Coarsening (S.relabel (Comp.lbl L.labelHom)) L :=
    Coarsening.ofLabel L.top L.tower (StratCoarsening.functor_ext fun _ => rfl)
  have hT := isTop_precomp i j (fun _ => rfl) hR
  rw [coneCrit_iff_of_isTop A x hT]
  refine and_congr Iff.rfl ⟨fun h y hy => ?_,
    fun h y hy => h y (congrArg (Comp.lbl L.labelHom) hy)⟩
  obtain ⟨s, rfl⟩ := S.nf.map.surjective y
  refine h _ ?_
  change Comp.lbl L.labelHom (S.nf.tgt.label.obj (S.nf.map.toFun s)) =
    Comp.lbl L.labelHom (S.nf.tgt.label.obj (S.nf.map.toFun (A.apex x))) at hy
  have e1 := label_obj_eq S.nf.map s
  have e2 := label_obj_eq S.nf.map (A.apex x)
  rw [e1, e2] at hy ⊢
  exact Comp.mk_eq_mk_of_le s.2 hy

/-- **Combinatorial manifold diagrams have transversal transverse signatures.** -/
theorem IsCombMDiag.isCMD {A : LSTower B n P} (h : A.IsCombMDiag) : A.IsCMD := fun x =>
  ((A.isCombConicalAt_iff h.2.1 x).1 (h.2.2.2 x)).1

end LSTower

end FCT.Truss
