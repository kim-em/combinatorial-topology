module

public import FCT.ManifoldDiagram.ApexSplit
public import FCT.ManifoldDiagram.CubeProduct

/-!
# Invariance of the cone criterion

The combinatorial half of MD arXiv:2208.13758, Thm. 2.3.3 (1): MD passes from a tame framed
tubular neighbourhood to the cone criterion along a stratified subtruss `FTrs (N, e) ↪ FTrs (M, f)`
followed by the normalising coarsening `FTrs (M, f) ↠ NF`, and factorises the composite as a
coarsening followed by a subtruss.  The cone criterion (`LSTower.ConeCrit`, MD Defn. 2.2.9 read
on normal forms of local braces) is invariant under each kind of map separately, so no
factorisation is needed: labelled lower embeddings preserve and reflect it
(`LSTower.LowerEmb.coneCrit_iff`, FCT/ManifoldDiagram/ApexSplit.lean), and so do labelled
coarsenings:

* **`LSTower.Coarsening.coneCrit_iff`**: labelled coarsenings preserve and reflect the cone
  criterion (as Wei `transverse_invariance` for transverse signatures).
* **`LSTower.Coarsening.dimSig_eq_of_isOwnStratum`**: a coarsening out of a fibrewise open tower
  keeps the dimension signature of a cell that is its own stratum.
* **`LSTower.coneCrit_iff_of_isOwnStratum`**: in a fibrewise open tower, at a cell that no other
  cell of its local brace shares a label with, the cone criterion says that its dimension
  signature is transversal.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set FCT.Geometry

namespace FCT.Truss

universe u u₁ v₁

/-! ### Coarsenings out of fibrewise open towers at singular cells -/

namespace Bundle

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- **A singular element of an open fibre sent to a regular element is not alone in its
preimage**: a regular neighbour has the same image. -/
theorem HomOver.exists_ne_of_dim {c : HomOver p p' a} (hc : c.IsCoarsening) {t : F}
    (hO : (p.fibre (p.proj t)).IsOpen) (ht : p.dim t = 0) (hct : p'.dim (c.toFun t) = 1) :
    ∃ t', t' ≠ t ∧ c.toFun t' = c.toFun t := by
  set X := p.fibre (p.proj t)
  let t₀ : {e : F // p.proj e = p.proj t} := ⟨t, rfl⟩
  have ht₀ : X.dim t₀ = 0 := (dim_val p t₀).symm.trans ht
  obtain ⟨-, ⟨b, hb⟩⟩ := hO t₀ ht₀
  obtain ⟨s, hs, -⟩ := X.exists_fCov_of_fLT hb
  have hadj : X.FAdj t₀ s := Or.inl hs
  have hsd : X.dim s = 1 := by
    have := X.dim_ne_of_fAdj hadj
    rw [ht₀] at this
    rcases OneTrussStr.fin2_eq_zero_or_one (X.dim s) with h | h
    · exact absurd h.symm this
    · exact h
  have hcs : p'.dim (c.toFun s.1) = 1 := by
    have h1 := (hc (p.proj t)).1 s hsd
    rw [← dim_val] at h1
    exact h1
  have hproj : p'.proj (c.toFun s.1) = p'.proj (c.toFun t) := by
    rw [c.proj_toFun, c.proj_toFun, s.2]
  refine ⟨s.1, fun h => ?_, ?_⟩
  · have : s = t₀ := Subtype.ext h
    rw [this] at hsd
    rw [ht₀] at hsd
    exact absurd hsd (by decide)
  · rcases (X.lt_or_gt_iff_fAdj t₀ s).2 hadj with h | h
    · exact (eq_of_le_of_proj_eq_of_dim_eq_one p' (c.toFun.monotone h.le) hproj.symm hcs).symm
    · exact eq_of_le_of_proj_eq_of_dim_eq_one p' (c.toFun.monotone h.le) hproj hct

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **A coarsening out of a fibrewise open tower that makes a singular level of `t` regular
identifies `t` with another element.** -/
theorem IsCoarsening.exists_ne_of_dimSig : ∀ {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'}, T.IsCoarsening T' f → T.IsFibOpen → ∀ (t : F) (i : Fin n),
    T.dimSig t i = 0 → T'.dimSig (f t) i = 1 → ∃ t', t' ≠ t ∧ f t' = f t
  | 0, _, _, _, _, _, _, _, _, i, _, _ => i.elim0
  | _ + 1, _, _, snoc T p, snoc T' p', _, hf, hO, t, i, h0, h1 => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    rw [dimSig_snoc] at h0
    rw [dimSig_snoc, c.proj_toFun] at h1
    refine Fin.lastCases (motive := fun i => Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj t))
      (p.dim t) i = 0 → Fin.snoc (α := fun _ => Fin 2) (T'.dimSig (a (p.proj t))) (p'.dim (c.toFun t)) i = 1 →
      ∃ t', t' ≠ t ∧ c.toFun t' = c.toFun t) ?_ (fun j => ?_) i h0 h1
    · intro h0 h1
      rw [Fin.snoc_last] at h0 h1
      exact c.exists_ne_of_dim hc (hO.2 _) h0 h1
    · intro h0 h1
      rw [Fin.snoc_castSucc] at h0 h1
      obtain ⟨s, hs, hse⟩ := IsCoarsening.exists_ne_of_dimSig ha hO.1 (p.proj t) j h0 h1
      obtain ⟨t', ht'⟩ := (hc s).2 ⟨c.toFun t, by rw [c.proj_toFun, hse]⟩
      have ht'v : c.toFun t'.1 = c.toFun t := congrArg Subtype.val ht'
      refine ⟨t'.1, fun h => hs ?_, ht'v⟩
      rw [← h]
      exact t'.2.symm

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **Coarsenings out of fibrewise open towers keep the dimension signature of a cell that is its
own stratum.** -/
theorem Coarsening.dimSig_eq_of_isOwnStratum {A D : LSTower B n C} (c : Coarsening A D)
    (hA : A.tower.IsFibOpen) {t : A.top} (ht : A.IsOwnStratum t) :
    D.tower.dimSig (c.toFun t) = A.tower.dimSig t := by
  funext i
  have hle := c.dimSig_le t i
  rcases OneTrussStr.fin2_eq_zero_or_one (A.tower.dimSig t i) with h0 | h1
  · rcases OneTrussStr.fin2_eq_zero_or_one (D.tower.dimSig (c.toFun t) i) with h0' | h1'
    · rw [h0, h0']
    · obtain ⟨t', hne, he⟩ := c.isCoarsening.exists_ne_of_dimSig hA t i h0 h1'
      refine absurd (ht t' ?_) hne
      rw [← label_obj_eq c t', ← label_obj_eq c t, he]
  · rw [h1]
    rw [h1] at hle
    exact le_antisymm (Fin.le_last _) hle

/-! ### Coarsenings -/

/-- **Labelled coarsenings preserve and reflect the cone criterion.**  The restriction of `c` to
local braces followed by the normaliser of the target is terminal. -/
theorem Coarsening.coneCrit_iff {A D : LSTower B n C} (c : Coarsening A D) (x : A.top) :
    D.ConeCrit (c.toFun x) ↔ A.ConeCrit x := by
  have hb' : D.tower.proj (c.toFun x) = A.tower.proj x := c.isCoarsening.proj_eq x
  set LD := D.localBraceOver (c.toFun x) _ hb'
  let r : Coarsening (A.localBraceOver x _ rfl) LD := c.localBraceOver x _ rfl hb'
  let R : Out (A.localBraceOver x _ rfl) := ⟨LD.nf.tgt, r.comp LD.nf.map⟩
  have hR : IsTop R :=
    (isTop_iff_isNormal_tgt R).2 (isNormal_tgt_of_isTop (A := LD) LD.isTop_nf)
  rw [D.coneCrit_iff_of_isTop_over (c.toFun x) hb' LD.isTop_nf, A.coneCrit_iff_of_isTop x hR]
  rfl

/-! ### Cells that are their own stratum -/

/-- **At a cell alone in its label within its local brace, the cone criterion is the
transversality of its dimension signature** (fibrewise open towers). -/
theorem coneCrit_iff_of_isOwnStratum (A : LSTower B n C) (hA : A.tower.IsFibOpen) (x : A.top)
    (hx : ∀ y, y ≤ x → A.label.obj y = A.label.obj x → y = x) :
    A.ConeCrit x ↔ IsTransversal (A.tower.dimSig x) := by
  set L := A.localBraceOver x _ rfl
  have hL : L.tower.IsFibOpen := STower.isFibOpen_localBraceOver A.tower hA x _ rfl
  have ho : L.IsOwnStratum (A.apex x) := fun y hy => Subtype.ext (hx y.1 y.2 hy)
  rw [A.coneCrit_iff_of_isTop x (isTop_nf L), L.nf.map.dimSig_eq_of_isOwnStratum hL ho]
  refine ⟨fun h => ?_, fun h => ⟨?_, ho.map L.nf.map⟩⟩
  · have e := STower.dimSig_localBraceOver A.tower x _ rfl (A.apex x)
    exact e ▸ h.1
  · rw [show L.tower.dimSig (A.apex x) = A.tower.dimSig x from
      STower.dimSig_localBraceOver _ _ _ _ _]
    exact h

end LSTower

end FCT.Truss
