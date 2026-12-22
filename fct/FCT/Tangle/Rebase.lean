module

public import FCT.Tangle.Generation

/-!
# Rebasing towers over one-point bases

The reduced singularities of the assembly (Wei's thesis Thm 4.12) live over principal down-sets
`Iic b` of the base, while the reconstruction (Prop 4.23) and the empty point of the generation
rules live over `pointPoset`.  W has a single point type.  Natively a tower over a one-point
base is read over `pointPoset` by `LSTower.rebase`, and this file shows that rebasing changes
none of the conditions of the generation theorem.

* `STower.IsFibOpen.rebase`, `STower.proj_rebase`.
* **`LSTower.tdimSig_rebase`**: local braces commute with rebasing
  (`STower.isCoarsening_localBraceOver_rebase`), so transverse signatures do not change, and
  neither do the CMD conditions (`isCMD_rebase_iff`, `isCMDmn_rebase_iff`).
* **`LSTower.boundaryRawGlobular_rebase_iff`**, over one-point bases: the top layers agree, and
  the bottom test is vacuous over a subsingleton.
* `LSTower.isom_rebase_symm` and `Generated.of_rebase`: a tower over a one-point base is
  generated once its reading over another one is.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u w

namespace Bundle

variable {E B F : Type u} [PartialOrder E] [PartialOrder B] [PartialOrder F]

/-- Rebasing keeps fibres open. -/
lemma isOpen_rebase (e : E ≃o B) (q : Bundle E F) (h : ∀ x, (q.fibre x).IsOpen) (y : B) :
    ((q.rebase e).fibre y).IsOpen := by
  have h' := (h (e.symm y)).of_isCoarsening (HomOver.isCoarsening_toRebase e q (e.symm y))
  have key : ∀ z, z = y → ((q.rebase e).fibre z).IsOpen → ((q.rebase e).fibre y).IsOpen := by
    rintro z rfl hz; exact hz
  exact key _ (e.apply_symm_apply y) h'

end Bundle

/-- The order isomorphism of principal down-sets induced by an order isomorphism. -/
def _root_.OrderIso.iicMap {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) (b : X) :
    Set.Iic b ≃o Set.Iic (e b) where
  toFun z := ⟨e z.1, e.monotone z.2⟩
  invFun z := ⟨e.symm z.1, e.symm_apply_le.2 z.2⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)
  map_rel_iff' := e.le_iff_le

namespace STower

variable {E B : PartOrd.{u}}

/-- Rebasing composes the projection with the isomorphism. -/
lemma proj_rebase (e : E ≃o B) : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower E (n + 1) F) (x : F),
    (rebase e T).proj x = e (T.proj x)
  | 0, _, snoc base _, _ => rfl
  | _ + 1, _, snoc T q, x => proj_rebase e T (q.proj x)

/-- **Rebasing keeps towers fibrewise open.** -/
theorem IsFibOpen.rebase (e : E ≃o B) : ∀ {n : ℕ} {F : PartOrd.{u}} {T : STower E (n + 1) F},
    T.IsFibOpen → (STower.rebase e T).IsFibOpen
  | 0, _, snoc base q, h => ⟨trivial, Bundle.isOpen_rebase e q h.2⟩
  | _ + 1, _, snoc _ _, h => ⟨IsFibOpen.rebase e h.1, h.2⟩

/-- At the bottom level, the restriction of a rebased bundle maps onto the rebased restriction
by the identity. -/
def _root_.FCT.Truss.Bundle.HomOver.restrictRebase {F : PartOrd.{u}} (e : E ≃o B)
    (q : Bundle E F) (x : F) :
    Bundle.HomOver ((q.rebase e).restrict x) ((q.restrict x).rebase (e.iicMap (q.proj x)))
      OrderHom.id where
  toFun := OrderHom.id
  proj_toFun _ := rfl
  frame_mono _ _ _ h := h

lemma _root_.FCT.Truss.Bundle.HomOver.isCoarsening_restrictRebase {F : PartOrd.{u}}
    (e : E ≃o B) (q : Bundle E F) (x : F) :
    (Bundle.HomOver.restrictRebase e q x).IsCoarsening := by
  exact (Bundle.HomOver.isCoarsening_iff _).2 ⟨fun s hs => hs, fun y t ht => ⟨t, ht, rfl⟩⟩

/-- **Local braces commute with rebasing**: the local brace of a rebased tower maps onto the
rebased local brace by the identity. -/
theorem isCoarsening_localBraceOver_rebase (e : E ≃o B) : ∀ {n : ℕ} {F : PartOrd.{u}}
    (T : STower E (n + 1) F) (x : F) (b : E) (hb : T.proj x = b)
    (hb' : (rebase e T).proj x = e b),
    ((rebase e T).localBraceOver x (e b) hb').IsCoarsening
      (rebase (e.iicMap b) (T.localBraceOver x b hb)) OrderHom.id
  | 0, _, snoc base q, x, _, rfl, _ =>
    ⟨OrderHom.id, rfl, Bundle.HomOver.restrictRebase e q x, rfl,
      Bundle.HomOver.isCoarsening_restrictRebase e q x⟩
  | _ + 1, _, snoc T q, x, _, rfl, hb' =>
    ⟨OrderHom.id, isCoarsening_localBraceOver_rebase e T (q.proj x) _ rfl hb',
      Bundle.HomOver.id _, rfl, Bundle.HomOver.isCoarsening_id⟩

end STower

namespace LSTower

variable {E B : PartOrd.{u}} {n : ℕ} {C : Type*} [Category C]

/-- **Rebasing does not change transverse signatures.** -/
theorem tdimSig_rebase (e : E ≃o B) (A : LSTower E (n + 1) C) (x : A.top) :
    (A.rebase e).tdimSig x = A.tdimSig x := by
  set L := A.localBraceOver x _ rfl
  have hb' : (A.rebase e).tower.proj x = e (A.tower.proj x) := STower.proj_rebase e _ x
  let c : Coarsening ((A.rebase e).localBraceOver x _ hb') (L.rebase (e.iicMap _)) :=
    ⟨OrderHom.id, STower.isCoarsening_localBraceOver_rebase e _ x _ rfl hb', rfl⟩
  let R : Out ((A.rebase e).localBraceOver x _ hb') :=
    ⟨L.nf.tgt.rebase _, c.comp (L.nf.map.rebase _)⟩
  have hR : IsTop R := (isTop_iff_isNormal_tgt R).2 ((isNormal_tgt_of_isTop L.isTop_nf).rebase _)
  rw [(A.rebase e).tdimSig_eq_of_isTop x hb' hR]
  exact STower.dimSig_rebase _ _ _

theorem isCMD_rebase_iff (e : E ≃o B) (A : LSTower E (n + 1) C) :
    (A.rebase e).IsCMD ↔ A.IsCMD :=
  forall_congr' fun x => Iff.of_eq (congrArg IsTransversal (tdimSig_rebase e A x))

theorem isCMDmn_rebase_iff (e : E ≃o B) (m : ℕ) (A : LSTower E (n + 1) Bool) :
    (A.rebase e).IsCMDmn m ↔ A.IsCMDmn m :=
  and_congr Iff.rfl (and_congr (isCMD_rebase_iff e A)
    (forall_congr' fun x => Iff.of_eq
      (congrArg (fun s => A.label.obj x = true → totalDim s ≤ m) (tdimSig_rebase e A x))))

/-- Rebasing there and back is an isomorphism. -/
theorem isom_rebase_symm (e : E ≃o B) (A : LSTower E (n + 1) C) :
    Isom ((A.rebase e).rebase e.symm) A :=
  ⟨⟨OrderHom.id, STower.isCoarsening_symm_rebase e _, rfl⟩,
    Coarsening.isIso_of_inverse _ ⟨OrderHom.id, STower.isCoarsening_rebase_symm e _, rfl⟩
      fun _ => rfl⟩

end LSTower

/-! ### Boundary raw globularity over one-point bases -/

namespace LSTower

lemma isLocConst_of_subsingleton {P : Type*} [Preorder P] [Subsingleton P] {D : Type*}
    [Category D] (F : P ⥤ D) : IsLocConst F := fun a b h => by
  obtain rfl := Subsingleton.elim a b
  exact ⟨rfl, by rw [show homOfLE h = 𝟙 a from Subsingleton.elim _ _, F.map_id, eqToHom_refl]⟩

variable {E B : PartOrd.{0}}

/-- In height one over a one-point base the top test is vacuous. -/
theorem topRaw_of_subsingleton [Subsingleton E] {C : Type w} [Category.{w} C]
    (A : LSTower E (0 + 1) C) (hA : A.tower.IsFibOpen) : TopRaw A hA := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with
  | snoc T p =>
    cases T
    have : Subsingleton (STower.snoc STower.base p).lowerTop := ‹Subsingleton E›
    exact fun _ => isLocConst_of_subsingleton _

/-- **Boundary raw globularity is invariant under rebasing between one-point bases.** -/
theorem boundaryRawGlobular_rebase_iff [Subsingleton E] (e : E ≃o B) {C : Type w}
    [Category.{w} C] : ∀ {n : ℕ} (A : LSTower E (n + 1) C) (hA : A.tower.IsFibOpen)
      (hA' : (A.rebase e).tower.IsFibOpen),
      (A.rebase e).BoundaryRawGlobular hA' ↔ A.BoundaryRawGlobular hA
  | 0, A, hA, hA' => by
    have : Subsingleton B := e.symm.injective.subsingleton
    rw [boundaryRawGlobular_succ_iff, boundaryRawGlobular_succ_iff]
    exact ⟨fun _ => ⟨topRaw_of_subsingleton _ _, boundaryRawGlobular_zero _ _⟩,
      fun _ => ⟨topRaw_of_subsingleton _ _, boundaryRawGlobular_zero _ _⟩⟩
  | n + 1, ⟨F, .snoc T p, L⟩, hA, hA' => by
    have ht : TopRaw (rebase e ⟨F, .snoc T p, L⟩) hA' ↔ TopRaw ⟨F, .snoc T p, L⟩ hA := Iff.rfl
    exact (boundaryRawGlobular_succ_iff _ _).trans ((and_congr ht
      (boundaryRawGlobular_rebase_iff e (C := Zig C) (lastLayer ⟨F, .snoc T p, L⟩ hA) _
        (isFibOpen_lastLayer hA'))).trans
          (boundaryRawGlobular_succ_iff (⟨F, .snoc T p, L⟩ : LSTower E (n + 1 + 1) C) hA).symm)

end LSTower

namespace LSTower.Generated

/-- **A tower over a one-point base is generated once its rebasing is.** -/
theorem of_rebase {P B : PartOrd.{0}} [Subsingleton B] {n : ℕ} (e : P ≃o B)
    {U : LSTower P (n + 1) Bool} (h : Generated (U.rebase e)) : Generated U :=
  (Generated.rebase e.symm h).of_isom (isom_rebase_symm e U)

end LSTower.Generated

end FCT.Truss
