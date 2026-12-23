module

public import FCT.ManifoldDiagram.ApexSplit

/-!
# Transverse signatures along the order, and the transversal stratification

MD arXiv:2208.13758, §3.1, subsection "Refining tame tangles to manifold diagrams", refines a
tangle truss by the components of the subposets of cells of a fixed transversal dimension
(combinatorial transversality stratification).  This needs the transverse dimension to be monotone
along the face order, so that pairing it with the labels is again a poset labelling.

* **`STower.dimSig_anti`**: dimension signatures decrease along `≤` (faces ordered generic `≤`
  special): everything below a regular element is regular.
* **`LSTower.tdimSig_anti`**: so do transverse signatures.  The transverse signature of `x` is
  the signature of the apex of the normalised local brace; for `y ≤ x` the image of `y` there
  has a larger signature, which is at most its own transverse signature, that of `y`.
* `LSTower.tdimLabel`, `LSTower.withTDim`: the labels paired with the total transverse dimension,
  in `TLabel P` (the product order on `P × ℕᵒᵈ`).  **`LSTower.isNormal_withTDim`**, **`LSTower.tdimSig_withTDim`**: the pairing
  keeps normality and does not change transverse signatures.
* **`LSTower.tstr`**: the transversal stratification, the component splitting of `withTDim`.
  It refines the labels (`relabel_fst_withTDim`, `relabel_tstr`), is a stratification
  (`isStrat_tstr`), keeps normality (`isNormal_tstr`) and transverse signatures
  (**`tdimSig_tstr`**).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace STower

variable {B : PartOrd.{u}}

/-- **Dimension signatures decrease along the order**: everything below a regular element is
regular, at every level. -/
theorem dimSig_anti : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) {a b : F}, a ≤ b →
    T.dimSig b ≤ T.dimSig a
  | 0, _, .base, _, _, _ => fun i => i.elim0
  | _ + 1, _, .snoc T p, _, _, h => by
    rw [dimSig_snoc, dimSig_snoc, snoc_le_snoc_iff]
    have key : ∀ d e : Fin 2, (e = 1 → d = 1) → e ≤ d := by decide
    exact ⟨dimSig_anti T (p.proj.monotone h), key _ _ (p.dim_eq_one_of_le h)⟩

/-- **Over a point, comparable cells with the same dimension signature are equal.** -/
theorem eq_of_le_of_dimSig_eq [Subsingleton B] : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F)
    {y z : F}, y ≤ z → T.dimSig y = T.dimSig z → y = z
  | 0, _, .base, y, z, _, _ => Subsingleton.elim y z
  | _ + 1, _, .snoc T p, y, z, h, hs => by
    rw [dimSig_snoc, dimSig_snoc] at hs
    have hp : p.proj y = p.proj z := eq_of_le_of_dimSig_eq T (p.proj.monotone h)
      (funext fun i => by simpa using congrFun hs i.castSucc)
    have hl : p.dim y = p.dim z := by simpa using congrFun hs (Fin.last _)
    by_cases hz : p.dim z = 1
    · exact Bundle.eq_of_le_of_proj_eq_of_dim_eq_one p h hp hz
    · exact Bundle.eq_of_le_of_proj_eq_of_dim_eq_zero p h hp (by
        rw [hl]; revert hz; generalize p.dim z = d; decide +revert)

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ}

/-- **Transverse signatures decrease along the order.**  For `y ≤ x`, the image of `y` in the
normalised local brace of `x` lies below the apex, so its signature is at least that of the apex;
it is at most its transverse signature there, which is that of `y` in the tower. -/
theorem tdimSig_anti {C : Type u₁} [Category.{v₁} C] (A : LSTower B n C) {y x : A.top}
    (h : y ≤ x) : A.tdimSig x ≤ A.tdimSig y := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    set L := A.localBraceOver x _ rfl
    let y' : Set.Iic x := ⟨y, h⟩
    have h₁ : L.nf.tgt.tower.dimSig (L.nf.map.toFun (A.apex x)) ≤
        L.nf.tgt.tower.dimSig (L.nf.map.toFun y') :=
      STower.dimSig_anti _ (L.nf.map.toFun.monotone (show y' ≤ A.apex x from h))
    have h₂ := L.nf.tgt.dimSig_le_tdimSig (L.nf.map.toFun y')
    have h₃ := L.nf.map.tdimSig_map y'
    exact h₁.trans (h₂.trans_eq (h₃.trans (tdimSig_localBraceOver A x y')))

/-- The total transverse dimension decreases along the order. -/
theorem totalDim_tdimSig_anti {C : Type u₁} [Category.{v₁} C] (A : LSTower B n C) {y x : A.top}
    (h : y ≤ x) : totalDim (A.tdimSig x) ≤ totalDim (A.tdimSig y) :=
  totalDim_mono (A.tdimSig_anti h)

end LSTower

/-! ### Pairing the labels with the transverse dimension -/

/-- **Labels paired with a dimension**, ordered as the product of `P` with `ℕᵒᵈ`.  This is a
type synonym, so that its category structure is that of the poset (not the product category). -/
def TLabel (P : Type u₁) : Type u₁ := P × ℕᵒᵈ

namespace TLabel

variable {P : Type u₁} [PartialOrder P]

instance : PartialOrder (TLabel P) := inferInstanceAs (PartialOrder (P × ℕᵒᵈ))

/-- A label paired with a dimension. -/
def mk (a : P) (k : ℕ) : TLabel P := (a, OrderDual.toDual k)

lemma mk_le_mk {a b : P} {k l : ℕ} : mk a k ≤ mk b l ↔ a ≤ b ∧ l ≤ k := Iff.rfl

/-- Forgetting the dimension. -/
def fst : TLabel P →o P := ⟨fun x => Prod.fst (α := P) (β := ℕᵒᵈ) x, fun _ _ h => h.1⟩

@[simp] lemma fst_mk (a : P) (k : ℕ) : fst (mk a k) = a := rfl

end TLabel

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P]

/-- The labels paired with the total transverse dimension, which decreases along the order. -/
noncomputable def tdimLabel (A : LSTower B n P) : A.top →o TLabel P where
  toFun x := TLabel.mk (A.label.obj x) (totalDim (A.tdimSig x))
  monotone' _ _ h := TLabel.mk_le_mk.2 ⟨A.labelHom.monotone h, A.totalDim_tdimSig_anti h⟩

/-- **The labels paired with the total transverse dimension.** -/
noncomputable def withTDim (A : LSTower B n P) : LSTower B n (TLabel P) :=
  ⟨A.top, A.tower, A.tdimLabel.monotone.functor⟩

/-- Forgetting the transverse dimension gives back the labels. -/
lemma relabel_fst_withTDim (A : LSTower B n P) : A.withTDim.relabel TLabel.fst = A := rfl

/-- **Pairing with the transverse dimension keeps normality.** -/
theorem isNormal_withTDim {A : LSTower B n P} (hA : A.IsNormal) : A.withTDim.IsNormal :=
  IsNormal.of_relabel (π := TLabel.fst) hA

/-- A labelled coarsening carries the paired labels: it keeps transverse signatures. -/
noncomputable def Coarsening.withTDim {A D : LSTower B n P} (c : Coarsening A D) :
    Coarsening A.withTDim D.withTDim where
  toFun := c.toFun
  isCoarsening := c.isCoarsening
  label := StratCoarsening.functor_ext fun y => by
    change TLabel.mk (D.label.obj (c.toFun y)) (totalDim (D.tdimSig (c.toFun y))) =
      TLabel.mk (A.label.obj y) (totalDim (A.tdimSig y))
    exact congrArg₂ TLabel.mk (c.label_obj (e := y)) (congrArg totalDim (c.tdimSig_map (x := y)))

/-- **Pairing with the transverse dimension does not change transverse signatures.**  The normal
form of the local brace carries the paired labels, and stays terminal with them. -/
theorem tdimSig_withTDim (A : LSTower B n P) (x : A.top) :
    A.withTDim.tdimSig x = A.tdimSig x := by
  cases n with
  | zero => exact funext fun i => i.elim0
  | succ n =>
    set L := A.localBraceOver x _ rfl
    let c : Coarsening (A.withTDim.localBraceOver x _ rfl) L.nf.tgt.withTDim :=
      { toFun := L.nf.map.toFun
        isCoarsening := L.nf.map.isCoarsening
        label := StratCoarsening.functor_ext fun y => by
          change TLabel.mk (L.nf.tgt.label.obj (L.nf.map.toFun y))
              (totalDim (L.nf.tgt.tdimSig (L.nf.map.toFun y))) =
            TLabel.mk (A.label.obj y.1) (totalDim (A.tdimSig y.1))
          exact congrArg₂ TLabel.mk (L.nf.map.label_obj (e := y))
            (congrArg totalDim ((L.nf.map.tdimSig_map (x := y)).trans
              (tdimSig_localBraceOver A x y))) }
    have hR : IsTop (⟨_, c⟩ : Out (A.withTDim.localBraceOver x _ rfl)) :=
      (isTop_iff_isNormal_tgt _).2 (isNormal_withTDim (isNormal_tgt_of_isTop L.isTop_nf))
    exact A.withTDim.tdimSig_eq_of_isTop x rfl hR

/-! ### The transversal stratification -/

/-- **The transversal stratification** (MD §3.1, "combinatorial transversality stratification"):
the components of the subposets of cells with a common label and a common total transverse
dimension. -/
noncomputable def tstr (A : LSTower B n P) : LSTower B n (Comp A.withTDim.labelHom) :=
  A.withTDim.ccs

lemma relabel_tstr (A : LSTower B n P) :
    A.tstr.relabel (Comp.lbl A.withTDim.labelHom) = A.withTDim :=
  relabel_ccs A.withTDim

/-- The transversal stratification is a stratification. -/
lemma isStrat_tstr (A : LSTower B n P) : A.tstr.IsStrat := isStrat_ccs _

/-- **The transversal stratification of a normal tower is normal.** -/
theorem isNormal_tstr {A : LSTower B n P} (hA : A.IsNormal) : A.tstr.IsNormal :=
  (isNormal_relabel_iff (isCompRefining_ccs A.withTDim)).1 (isNormal_withTDim hA)

/-- **The transversal stratification does not change transverse signatures.** -/
theorem tdimSig_tstr (A : LSTower B n P) (x : A.top) : A.tstr.tdimSig x = A.tdimSig x := by
  have h := tdimSig_relabel (A := A.tstr) (π := Comp.lbl A.withTDim.labelHom) x
    ((isCompRefining_ccs A.withTDim).localBraceOver x _ rfl)
  exact h.symm.trans (A.tdimSig_withTDim x)

/-! ### Combinatorial manifold diagrams refine combinatorial transversality -/

/-- **The cone criterion for the labels paired with the transverse dimension.**  Over a point, if
every transverse signature is transversal, then a cell `y` below `x` with the same label and total
transverse dimension has the transverse signature of `x`.  In the normal form of the local brace
its image lies below the apex, whose signature is that transverse signature, and its signature is
at most its own transverse signature; so the two signatures agree, and the image is the apex. -/
theorem coneCrit_withTDim [Subsingleton B] {A : LSTower B n P} (hA : A.IsCMD) (x : A.top) :
    A.withTDim.ConeCrit x := by
  have hsub : Subsingleton (Set.Iic (A.tower.proj x)) := inferInstance
  cases n with
  | zero =>
    refine ⟨fun i => i.elim0, fun y _ => ?_⟩
    obtain ⟨s, hs⟩ := (A.withTDim.localBraceOver x _ rfl).nf.map.surjective y
    rw [← hs]
    exact STower.eq_of_le_of_dimSig_eq (A.withTDim.localBraceOver x _ rfl).nf.tgt.tower
      ((A.withTDim.localBraceOver x _ rfl).nf.map.toFun.monotone s.2) (funext fun i => i.elim0)
  | succ n =>
    refine ⟨by rw [tdimSig_withTDim]; exact hA x, fun y hy => ?_⟩
    obtain ⟨s, hs⟩ := (A.withTDim.localBraceOver x _ rfl).nf.map.surjective y
    rw [← hs] at hy ⊢
    have hlab : TLabel.mk (A.label.obj s.1) (totalDim (A.tdimSig s.1)) =
        TLabel.mk (A.label.obj x) (totalDim (A.tdimSig x)) :=
      ((A.withTDim.localBraceOver x _ rfl).nf.map.label_obj s).symm.trans
        (hy.trans ((A.withTDim.localBraceOver x _ rfl).nf.map.label_obj (A.withTDim.apex x)))
    have hk : totalDim (A.tdimSig s.1) = totalDim (A.tdimSig x) :=
      congrArg (fun t : TLabel P => OrderDual.ofDual (Prod.snd (α := P) (β := ℕᵒᵈ) t)) hlab
    have hsig : A.tdimSig s.1 = A.tdimSig x := funext fun i => Fin.ext (by
      rw [(hA s.1).apply_eq hk i, (hA x).apply_eq rfl i])
    have hle : (A.withTDim.localBraceOver x _ rfl).nf.map.toFun s ≤
        (A.withTDim.localBraceOver x _ rfl).nf.map.toFun (A.withTDim.apex x) :=
      (A.withTDim.localBraceOver x _ rfl).nf.map.toFun.monotone s.2
    have h₁ := (A.withTDim.localBraceOver x _ rfl).nf.tgt.dimSig_le_tdimSig
      ((A.withTDim.localBraceOver x _ rfl).nf.map.toFun s)
    have h₂ := (A.withTDim.localBraceOver x _ rfl).nf.map.tdimSig_map s
    have h₃ := tdimSig_localBraceOver A.withTDim x s
    have h₅ : A.withTDim.tdimSig s.1 = A.withTDim.tdimSig x :=
      (A.tdimSig_withTDim s.1).trans (hsig.trans (A.tdimSig_withTDim x).symm)
    have hd : (A.withTDim.localBraceOver x _ rfl).nf.tgt.tower.dimSig
          ((A.withTDim.localBraceOver x _ rfl).nf.map.toFun s) =
        (A.withTDim.localBraceOver x _ rfl).nf.tgt.tower.dimSig
          ((A.withTDim.localBraceOver x _ rfl).nf.map.toFun (A.withTDim.apex x)) :=
      le_antisymm (h₁.trans_eq (h₂.trans (h₃.trans h₅))) (STower.dimSig_anti _ hle)
    exact STower.eq_of_le_of_dimSig_eq (A.withTDim.localBraceOver x _ rfl).nf.tgt.tower hle hd

/-- **Combinatorial manifold diagrams from combinatorial transversality** (MD §3.1, "Tangles
refine to manifold diagrams", combinatorially): over a point, the transversal stratification of a
fibrewise-open normal tower whose transverse signatures are all transversal is a combinatorial
manifold diagram. -/
theorem isCombMDiag_tstr [Subsingleton B] {A : LSTower B n P} (hO : A.tower.IsFibOpen)
    (hN : A.IsNormal) (hA : A.IsCMD) : A.tstr.IsCombMDiag :=
  (A.withTDim.isCombMDiag_ccs_iff hO (isNormal_withTDim hN)).2 (coneCrit_withTDim hA)

/-- The same for the normal form of a fibrewise-open tower whose transverse signatures are all
transversal: it need not be normal itself. -/
theorem isCombMDiag_tstr_nf [Subsingleton B] {A : LSTower B n P} (hO : A.tower.IsFibOpen)
    (hA : A.IsCMD) : A.nf.tgt.tstr.IsCombMDiag :=
  isCombMDiag_tstr (A.nf.map.isCoarsening.isFibOpen hO) (isNormal_tgt_of_isTop A.isTop_nf)
    ((A.nf.map.isCMD_iff).1 hA)

end LSTower

namespace Torus

open LSTower

/-- **The torus refines to a combinatorial manifold diagram** (MD §3.1, "Tangles refine to
manifold diagrams"): the normal form of the torus movie, refined by its transversal strata, is a
combinatorial manifold diagram.  Compare `not_isCombMDiag_ccs_movie`: the plain Boolean component
splitting is not. -/
theorem isCombMDiag_tstr_nf_movie : movie.nf.tgt.tstr.IsCombMDiag :=
  isCombMDiag_tstr_nf isFibOpen_movie isTangle_movie.1.2.1

end Torus

end FCT.Truss
