module

public import Diagram.Theory.Normalize.ZDesc
public import Diagram.Theory.Normalize.TowerReflection

/-!
# Diagram.Theory.Normalize.ZComp — normalising a coarsened dense bundle

Stage 1 of a dense bundle is invariant under top coarsening: over a lawful level,
normalising the coarsened bundle `nfOf d` of any top coarsening `d` of a valid dense bundle
`Z` gives the normal form of `Z`.

* `LCoarsening.compZ e e'`: the composite of a labelled coarsening `e` with a coarsening
  `e'` of (the labelled interval of) the zigzag of its target.  Its retained preimage is
  the retained preimage of the retained preimage (`LCoarsening.back_compZ`).
* **`descMap_descMap`**: over a lawful level, descending a valid map along `e₁, e₂` and
  then along `e₁', e₂'` is descending it along the composites.  Regular components are read
  at different representative regulars, which are collapsed together by the composite
  target coarsening (`regC_eq_of_collapse`, `descMap_regC_const`).
* `ZBundle.compC d q`: the composite of a top coarsening `d` with a top coarsening `q` of
  `nfOf d`; **`ZBundle.nfOf_compC`**: `nfOf (compC d q) = nfOf q` (lawful).
* `ZBundle.compC_stage1`: the composite of `d` with stage 1 of `nfOf d` is stage 1 of `Z`
  (it retains exactly the closure; two `closureFam_least` arguments).
* **`ZBundle.nf_nfOf`**: `(nfOf d).nf _ = Z.nf _`, and idempotence `ZBundle.nf_nf`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

variable {L : Level}

/-! ## Composite labelled coarsenings through a zigzag -/

namespace LCoarsening

variable {k : ℕ} {Y : LInt L k}

theorem rIdx_comp_eq {k m n : ℕ} {c : Pos k → Pos m} {d : Pos m → Pos n} {j j₀ : Fin k}
    (hj : j = j₀) (h : ret c j = true) (h' : ret d (rIdx c j h) = true)
    (h'' : ret (d ∘ c) j₀ = true) : rIdx d (rIdx c j h) h' = rIdx (d ∘ c) j₀ h'' := by
  subst hj
  apply Fin.ext
  simp only [rIdx, sIdx_val, sPos_sIdx, Function.comp]

/-- The retained preimage along a composite is the retained preimage of the retained
preimage. -/
theorem back_comp (e : LCoarsening Y) (s : LCoarsening e.tgt) (j' : Fin s.m) :
    (e.comp s).back j' = e.back (s.back j') := by
  have h1 := e.ret_back (s.back j')
  have h2 : ret s.map (rIdx e.map (e.back (s.back j')) h1) = true := by
    rw [e.rIdx_back]; exact s.ret_back j'
  have hc : ret (e.comp s).map (e.back (s.back j')) = true :=
    (ret_comp s.isCoarsening _).mpr ⟨h1, h2⟩
  have hr : rIdx (e.comp s).map (e.back (s.back j')) hc = j' :=
    (rIdx_comp_eq rfl h1 h2 hc).symm.trans
      ((rIdx_congr _ (e.rIdx_back _) _ (s.ret_back j')).trans (s.rIdx_back j'))
  exact (congrArg _ hr).symm.trans ((e.comp s).back_rIdx _ hc)

/-- A coarsening of the labelled interval of the zigzag of `Y`, as a coarsening of `Y`. -/
def ofZ (e : LCoarsening Y) (e' : LCoarsening (ofZigzag e.tgt.toZigzag)) : LCoarsening e.tgt :=
  ⟨e'.m, e'.map, e'.tgt, e'.isCoarsening, e'.pull_eq.trans (ofZigzag_toZigzag _)⟩

/-- The composite of `e` with a coarsening of the labelled interval of its target's zigzag. -/
def compZ (e : LCoarsening Y) (e' : LCoarsening (ofZigzag e.tgt.toZigzag)) : LCoarsening Y :=
  e.comp (e.ofZ e')

theorem compZ_map (e : LCoarsening Y) (e' : LCoarsening (ofZigzag e.tgt.toZigzag)) :
    (e.compZ e').map = e'.map ∘ e.map := rfl

theorem back_compZ (e : LCoarsening Y) (e' : LCoarsening (ofZigzag e.tgt.toZigzag))
    (j' : Fin e'.m) : (e.compZ e').back j' = e.back ((e.ofZ e').back j') :=
  back_comp e (e.ofZ e') j'

end LCoarsening

/-! ## Descending twice -/

/-- Closure along composite coarsenings. -/
theorem descClosed_compZ {f : ZMap L} {Zd Zc : Zigzag L} {ed : f.dom = Zd} {ec : f.cod = Zc}
    {e₁ : LCoarsening (ofZigzag Zd)} {e₂ : LCoarsening (ofZigzag Zc)} {hcl : DescClosed f ed ec e₁ e₂}
    {e₁' : LCoarsening (ofZigzag e₁.tgt.toZigzag)} {e₂' : LCoarsening (ofZigzag e₂.tgt.toZigzag)}
    (hcl' : DescClosed (descMap f ed ec e₁ e₂ hcl) rfl rfl e₁' e₂') :
    DescClosed f ed ec (e₁.compZ e₁') (e₂.compZ e₂') := by
  intro j hj
  obtain ⟨h1, h2⟩ := (ret_comp e₁'.isCoarsening j).mp hj
  have h3 := hcl' _ h2
  refine (ret_comp e₂'.isCoarsening _).mpr ⟨hcl j h1, ?_⟩
  have e := descMap_sing_rIdx (hcl := hcl) (e₂ := e₂) j h1
  have e' : (descMap f ed ec e₁ e₂ hcl).sing (sIdx (e₁.map (sPos j)) (ret_iff.mp h1)) =
      rIdx e₂.map _ (hcl j h1) := e
  exact (congrArg (ret e₂'.map) e').symm.trans h3

section Lawful
variable (hL : Lawful L)
include hL

/-- **Descending twice is descending along the composites**, over a lawful level. -/
theorem descMap_descMap {f : ZMap L} (hf : f.OK) {Zd Zc : Zigzag L} (ed : f.dom = Zd)
    (ec : f.cod = Zc) (e₁ : LCoarsening (ofZigzag Zd)) (e₂ : LCoarsening (ofZigzag Zc))
    (hcl : DescClosed f ed ec e₁ e₂)
    (e₁' : LCoarsening (ofZigzag e₁.tgt.toZigzag)) (e₂' : LCoarsening (ofZigzag e₂.tgt.toZigzag))
    (hcl' : DescClosed (descMap f ed ec e₁ e₂ hcl) rfl rfl e₁' e₂')
    (hcl'' : DescClosed f ed ec (e₁.compZ e₁') (e₂.compZ e₂')) :
    descMap (descMap f ed ec e₁ e₂ hcl) rfl rfl e₁' e₂' hcl' =
      descMap f ed ec (e₁.compZ e₁') (e₂.compZ e₂') hcl'' := by
  have hconst := descMap_regC_const hL hf ed ec _ _ hcl''
  obtain ⟨fd, fc, fs, fr, fsc, frc⟩ := f
  simp only at ed ec
  subst ed ec
  have hsing : (descMap (descMap ⟨fd, fc, fs, fr, fsc, frc⟩ rfl rfl e₁ e₂ hcl) rfl rfl e₁' e₂' hcl').sing =
      (descMap ⟨fd, fc, fs, fr, fsc, frc⟩ rfl rfl (e₁.compZ e₁') (e₂.compZ e₂') hcl'').sing := by
    funext j'
    simp only [descMap, Fin.cast_eq_self]
    apply LCoarsening.rIdx_comp_eq
    exact congrArg fs (LCoarsening.back_compZ e₁ e₁' j').symm
  refine ZMap.ext' rfl rfl (fun j' => congrArg Fin.val (congrFun hsing j')) (fun i => ?_)
    (fun j' => ?_) (fun i' => ?_)
  · show (regDual _ i).val = (regDual _ i).val
    exact congrArg Fin.val (congrFun (congrArg regDual hsing) i)
  · exact congrArg fsc (LCoarsening.back_compZ e₁ e₁' j').symm
  · show frc (e₂.rep (e₂'.rep i')) = frc ((e₂.compZ e₂').rep i')
    apply regC_eq_of_collapse (f := ⟨fd, fc, fs, fr, fsc, frc⟩) (e₂.compZ e₂').isCoarsening
      (fun u hu => by simpa using hconst u hu)
    exact (congrArg e₂'.map (e₂.map_rep (e₂'.rep i'))).trans
      ((e₂'.map_rep i').trans ((e₂.compZ e₂').map_rep i').symm)

end Lawful

/-! ## Composite top coarsenings of a dense bundle -/

namespace ZBundle

variable {G : Graph} {M : Level}

section Comp
variable {E : ZBundle G M} {hE : E.Typed}

/-- The composite of a top coarsening `d` with a top coarsening of the coarsened bundle. -/
def compC (d : E.Coarsening hE) (q : (nfOf d).Coarsening (typed_nfOf d)) : E.Coarsening hE where
  fib b := (d.fib b).compZ (q.fib b)
  closed := by
    intro a j hj
    obtain ⟨h1, h2⟩ := (ret_comp (q.fib _).isCoarsening j).mp hj
    refine (ret_comp (q.fib _).isCoarsening _).mpr ⟨d.closed a j h1, ?_⟩
    have h4 := q.closed a (rIdx _ j h1) h2
    have e : ((nfOf d).toO (typed_nfOf d)).sing a (rIdx _ j h1) =
        rIdx _ ((E.toO hE).sing a j) (d.closed a j h1) := d.coarseSing_rIdx a j h1
    rw [e] at h4
    exact h4

end Comp

section CompLawful
variable (hL : Lawful M) {E : ZBundle G M} (hE : E.OK)
include hL hE

/-- **Coarsening twice is coarsening along the composite**, over a lawful level. -/
theorem nfOf_compC (d : E.Coarsening hE.typed) (q : (nfOf d).Coarsening (typed_nfOf d)) :
    nfOf (compC d q) = nfOf q := by
  show (⟨czOf (compC d q), coarseMapOf (compC d q)⟩ : ZBundle G M) = ⟨czOf q, coarseMapOf q⟩
  congr 1
  funext a
  exact (descMap_descMap hL (hE.map_ok a) (hE.dom a) (hE.cod a) (d.fib (G.src a)) (d.fib (G.tgt a))
    (d.closed a) (q.fib (G.src a)) (q.fib (G.tgt a)) (q.closed a) ((compC d q).closed a)).symm

end CompLawful

section Stage1
variable [DecidableEq M.Obj] [DecidableEq M.Mor] {E : ZBundle G M} {hE : E.Typed}

/-- The composite of `d` with stage 1 of the coarsened bundle retains exactly the closure. -/
theorem ret_compC_stage1 (d : E.Coarsening hE) :
    (compC d ((nfOf d).stage1 (typed_nfOf d))).ret = (E.toO hE).closureFam (E.X hE) := by
  funext b j
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (ret_comp (((nfOf d).stage1 (typed_nfOf d)).fib b).isCoarsening j).mp h
    have h2' : ((nfOf d).toO (typed_nfOf d)).closureFam ((nfOf d).X (typed_nfOf d)) b
        (rIdx (d.fib b).map j h1) = true :=
      (congrFun (congrFun (ret_normalizeB ((nfOf d).toO (typed_nfOf d)) ((nfOf d).X (typed_nfOf d)))
        b) (rIdx (d.fib b).map j h1)).symm.trans h2
    have := ((nfOf d).toO (typed_nfOf d)).closureFam_least ((nfOf d).X (typed_nfOf d))
      (fun b j' => (E.toO hE).closureFam (E.X hE) b (d.back b j')) ?_ ?_ b _ h2'
    · beta_reduce at this; erw [d.back_rIdx b j h1] at this; exact this
    · intro a j' hj'
      have e : d.back ((E.toO hE).tgt a) (d.coarseSing a j') = (E.toO hE).sing a (d.back _ j') :=
        d.back_rIdx _ _ _
      show (E.toO hE).closureFam (E.X hE) _ (d.back _ (d.coarseSing a j')) = true
      erw [e]
      exact (E.toO hE).closureFam_closed (E.X hE) a _ hj'
    · intro b j' hj'
      have hj'' : nonTriv (d.fib b).tgt j' = true := by
        rw [← ofZigzag_toZigzag (d.fib b).tgt]; exact hj'
      exact (E.toO hE).nonTriv_le_closureFam (E.X hE) b _
        ((nonTriv_of_coarsening (d.fib b) (d.back b j')).mpr
          ⟨ret_iff.mp (d.ret_back b j'), by
            have : sIdx _ (ret_iff.mp (d.ret_back b j')) = j' := d.rIdx_back b j'
            rw [this]; exact hj''⟩)
  · intro h
    exact (E.toO hE).closureFam_least (E.X hE) _ (compC d _).closed
      (fun b j h => ((compC d ((nfOf d).stage1 (typed_nfOf d))).fib b).nonTriv_le j h) b j h

/-- The composite of `d` with stage 1 of the coarsened bundle is stage 1. -/
theorem compC_stage1 (d : E.Coarsening hE) :
    compC d ((nfOf d).stage1 (typed_nfOf d)) = E.stage1 hE :=
  BCoarsening.eq_of_ret _ _ ((ret_compC_stage1 d).trans (ret_normalizeB _ _).symm)

end Stage1

section NF
variable [DecidableEq M.Obj] [DecidableEq M.Mor] (hL : Lawful M) {Z : ZBundle G M} (hZ : Z.OK)
include hL hZ

/-- **Normalising a coarsened bundle gives the normal form of the original**, for every top
coarsening, over a lawful level. -/
theorem nf_nfOf (d : Z.Coarsening hZ.typed) : (nfOf d).nf (typed_nfOf d) = Z.nf hZ.typed := by
  show nfOf ((nfOf d).stage1 (typed_nfOf d)) = nfOf (Z.stage1 hZ.typed)
  rw [← nfOf_compC hL hZ d, compC_stage1]

/-- **Idempotence** of the stage-1 normal form. -/
theorem nf_nf : (Z.nf hZ.typed).nf (typed_nfOf _) = Z.nf hZ.typed := nf_nfOf hL hZ _

end NF

end ZBundle

end Diagram.Theory.Normalize
