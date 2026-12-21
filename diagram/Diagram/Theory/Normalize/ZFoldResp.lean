module

public import Diagram.Theory.Normalize.ZFoldPath

/-!
# Diagram.Theory.Normalize.ZFoldResp — validity and functoriality through folding

Functoriality over chosen squares (`ZBundle.Resp`) passes between a dense bundle `E`
labelled in `Level.zz M` and bundles over the total poset of its shape.

* `OBundle.hrvRel B`: the HRV squares of every base arrow (`left`, `right`, `inner`,
  `empty`), as pairs of two-arrow paths of `B.total`.
* `OBundle.liftRel B S`: for related parallel paths `P, P'` of the base with equal composite
  singular and regular maps, their singular-cross paths `scPath` and regular-cross paths
  `rcPath`.  `relU B S` is the union; `parallel_relU`: its related paths are parallel.
* **`unfold_resp`**: the unfolding of a valid `E` respecting `S` respects `relU _ S`.
* **`fold_ok_resp`**: a valid bundle over the total poset of a valid `E` respecting `S`,
  which respects `relU _ S`, folds to a valid bundle respecting `S`.  Monotonicity of the
  folded singular maps comes from `E`, the HRV conditions from the HRV squares.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

namespace OBundle

variable (B : OBundle)

/-- The **HRV squares** of the total poset: for every base arrow, the squares whose
commutativity is the HRV condition of a zigzag map (`left`, `right`, `inner`, `empty`). -/
inductive hrvRel : Fin B.total.n → List (Fin B.total.na) → List (Fin B.total.na) → Prop
  | left (a : Fin B.na) (i : Fin (B.len (B.tgt a))) (j : Fin (B.len (B.src a)))
      (h₁ : regDual (B.sing a) i.castSucc = j.castSucc) (h₂ : B.sing a j = i) :
      hrvRel (B.vtx (B.src a) (rPos j.castSucc)) [B.enc (.fwd (B.src a) j), B.enc (.sc a j)]
        [B.enc (.rc a i.castSucc), B.enc (.fwd (B.tgt a) i)]
  | right (a : Fin B.na) (i : Fin (B.len (B.tgt a))) (j : Fin (B.len (B.src a)))
      (h₁ : regDual (B.sing a) i.succ = j.succ) (h₂ : B.sing a j = i) :
      hrvRel (B.vtx (B.src a) (rPos j.succ)) [B.enc (.bwd (B.src a) j), B.enc (.sc a j)]
        [B.enc (.rc a i.succ), B.enc (.bwd (B.tgt a) i)]
  | inner (a : Fin B.na) (j j' : Fin (B.len (B.src a))) (h₁ : j'.val = j.val + 1)
      (h₂ : B.sing a j = B.sing a j') :
      hrvRel (B.vtx (B.src a) (rPos j.succ)) [B.enc (.bwd (B.src a) j), B.enc (.sc a j)]
        [B.enc (.fwd (B.src a) j'), B.enc (.sc a j')]
  | empty (a : Fin B.na) (i : Fin (B.len (B.tgt a)))
      (h₁ : regDual (B.sing a) i.castSucc = regDual (B.sing a) i.succ) :
      hrvRel (B.vtx (B.src a) (rPos (regDual (B.sing a) i.castSucc)))
        [B.enc (.rc a i.castSucc), B.enc (.fwd (B.tgt a) i)]
        [B.enc (.rc a i.succ), B.enc (.bwd (B.tgt a) i)]

/-- The lifts of related parallel paths of the base with equal composite singular and regular
maps: their singular-cross and regular-cross paths. -/
inductive liftRel (S : Rel B.graph) :
    Fin B.total.n → List (Fin B.total.na) → List (Fin B.total.na) → Prop
  | sc {x y : Fin B.n} {P P' : List (Fin B.na)} (hS : S x P P') (h : IsPath B.graph x P y)
      (h' : IsPath B.graph x P' y) (hs : B.psing P h = B.psing P' h')
      (hr : B.preg P h = B.preg P' h') (j : Fin (B.len x)) :
      liftRel S (B.vtx x (sPos j)) (B.scPath P h j) (B.scPath P' h' j)
  | rc {x y : Fin B.n} {P P' : List (Fin B.na)} (hS : S x P P') (h : IsPath B.graph x P y)
      (h' : IsPath B.graph x P' y) (hs : B.psing P h = B.psing P' h')
      (hr : B.preg P h = B.preg P' h') (i : Fin (B.len y + 1)) :
      liftRel S (B.vtx x (rPos (B.preg P h i))) (B.rcPath P h i) (B.rcPath P' h' i)

/-- The squares of the total poset: HRV squares and lifted relations. -/
def relU (S : Rel B.graph) : Rel B.total := fun v P P' => B.hrvRel v P P' ∨ B.liftRel S v P P'

/-- The related paths of `relU` are parallel. -/
theorem parallel_relU (S : Rel B.graph) : (B.relU S).Parallel := by
  intro v P P' hR
  rcases hR with hR | hR
  · cases hR with
    | left a i j h₁ h₂ =>
      subst h₂
      refine ⟨_, B.isPath_cons_enc (.fwd _ j) (B.isPath_cons_enc (.sc a j) rfl), ?_⟩
      rw [← h₁]
      exact B.isPath_cons_enc (.rc a _) (B.isPath_cons_enc (.fwd _ _) rfl)
    | right a i j h₁ h₂ =>
      subst h₂
      refine ⟨_, B.isPath_cons_enc (.bwd _ j) (B.isPath_cons_enc (.sc a j) rfl), ?_⟩
      rw [← h₁]
      exact B.isPath_cons_enc (.rc a _) (B.isPath_cons_enc (.bwd _ _) rfl)
    | inner a j j' h₁ h₂ =>
      refine ⟨_, B.isPath_cons_enc (.bwd _ j) (B.isPath_cons_enc (.sc a j) rfl), ?_⟩
      have e : j.succ = j'.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      rw [e]
      refine B.isPath_cons_enc (.fwd _ j') (B.isPath_cons_enc (.sc a j') ?_)
      show B.vtx _ (sPos (B.sing a j')) = B.vtx _ (sPos (B.sing a j))
      rw [h₂]
    | empty a i h₁ =>
      refine ⟨_, B.isPath_cons_enc (.rc a _) (B.isPath_cons_enc (.fwd _ i) rfl), ?_⟩
      rw [h₁]
      exact B.isPath_cons_enc (.rc a _) (B.isPath_cons_enc (.bwd _ _) rfl)
  · cases hR with
    | sc hS h h' hs hr j =>
      refine ⟨_, B.isPath_scPath _ h j, ?_⟩
      rw [hs]
      exact B.isPath_scPath _ h' j
    | rc hS h h' hs hr i =>
      refine ⟨_, B.isPath_rcPath _ h i, ?_⟩
      rw [hr]
      exact B.isPath_rcPath _ h' i

end OBundle

namespace ZBundle

variable {G : Graph} {M : Level}

theorem pathMap_pair (hL : Lawful M) (B : OBundle) {W : ZBundle B.total M} (hW : W.OK)
    (t₁ t₂ : B.TArr) (v : Fin B.total.n) (h : OBundle.TArr.tgt B t₁ = OBundle.TArr.src B t₂) :
    W.pathMap v [B.enc t₁, B.enc t₂] = ZMap.comp (W.map (B.enc t₁)) (W.map (B.enc t₂)) := by
  rw [pathMap_cons_enc, h, pathMap_single_enc hL B hW t₂]

section Resp
variable (hL : Lawful M) {E : ZBundle G (Level.zz M)} (hE : E.OK) {S : Rel G}
include hL hE

/-- **Unfolding is functorial over the HRV squares and the lifted relations.** -/
theorem unfold_resp (hS : E.Resp S) :
    (E.unfold hE.typed).Resp ((E.toO hE.typed).relU S) := by
  have hT := hE.typed
  have hU := unfold_ok hE
  intro v P P' hR
  rcases hR with hR | hR
  · cases hR with
    | left a i j h₁ h₂ =>
      rw [pathMap_pair hL _ hU _ _ _ rfl, pathMap_pair hL _ hU _ _ _ rfl]
      exact (congrArg₂ ZMap.comp (unfold_map_fwd _ _ _ _) (unfold_map_sc _ _ _ _)).trans
        ((left_cast (hd := hE.dom a) (hc := hE.cod a) (hE.map_ok a) i j h₁ h₂).trans
          (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_fwd _ _ _ _)).symm)
    | right a i j h₁ h₂ =>
      rw [pathMap_pair hL _ hU _ _ _ rfl, pathMap_pair hL _ hU _ _ _ rfl]
      exact (congrArg₂ ZMap.comp (unfold_map_bwd _ _ _ _) (unfold_map_sc _ _ _ _)).trans
        ((right_cast (hd := hE.dom a) (hc := hE.cod a) (hE.map_ok a) i j h₁ h₂).trans
          (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_bwd _ _ _ _)).symm)
    | inner a j j' h₁ h₂ =>
      rw [pathMap_pair hL _ hU _ _ _ rfl, pathMap_pair hL _ hU _ _ _ rfl]
      exact (congrArg₂ ZMap.comp (unfold_map_bwd _ _ _ _) (unfold_map_sc _ _ _ _)).trans
        ((inner_cast (hd := hE.dom a) (hc := hE.cod a) (hE.map_ok a) j j' h₁ h₂).trans
          (congrArg₂ ZMap.comp (unfold_map_fwd _ _ _ _) (unfold_map_sc _ _ _ _)).symm)
    | empty a i h₁ =>
      rw [pathMap_pair hL _ hU _ _ _ rfl, pathMap_pair hL _ hU _ _ _ rfl]
      exact (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_fwd _ _ _ _)).trans
        ((empty_cast (hd := hE.dom a) (hc := hE.cod a) (hE.map_ok a) i h₁).trans
          (congrArg₂ ZMap.comp (unfold_map_rc _ _ _ _) (unfold_map_bwd _ _ _ _)).symm)
  · cases hR with
    | sc hS' h h' hs hr j =>
      exact singC_of_eq ((pathMap_eq_unfold hE _ h).symm.trans
        ((hS _ _ _ hS').trans (pathMap_eq_unfold hE _ h'))) j
    | rc hS' h h' hs hr i =>
      have := regC_of_eq ((pathMap_eq_unfold hE _ h).symm.trans
        ((hS _ _ _ hS').trans (pathMap_eq_unfold hE _ h'))) i
      exact this.trans (congrArg (fun k => (E.unfold hT).pathMap ((E.toO hT).vtx _ (rPos k))
        ((E.toO hT).rcPath _ h' i)) (congrFun hr.symm i))

/-- **Folding preserves validity and functoriality**: a valid bundle over the total poset of
a valid `E`, functorial over the HRV squares and the lifts of `S`, folds to a valid bundle
functorial over `S`. -/
theorem fold_ok_resp (hS : E.Resp S) (hP : S.Parallel) (W : ZBundle (E.toO hE.typed).total M)
    (hW : W.OK) (hWS : W.Resp ((E.toO hE.typed).relU S)) :
    (fold (E.toO hE.typed) W).OK ∧ (fold (E.toO hE.typed) W).Resp S := by
  have fibOK : ∀ b, (foldFib (E.toO hE.typed) W b).OK := fun b =>
    { reg_ok := fun _ => hW.fib_ok _
      sing_ok := fun _ => hW.fib_ok _
      fwd_ok := fun _ => hW.map_ok _
      bwd_ok := fun _ => hW.map_ok _
      fwd_src := fun j => (hW.dom _).trans (congrArg W.fib ((E.toO hE.typed).total_src (.fwd b j)))
      fwd_tgt := fun j => (hW.cod _).trans (congrArg W.fib ((E.toO hE.typed).total_tgt (.fwd b j)))
      bwd_src := fun j => (hW.dom _).trans (congrArg W.fib ((E.toO hE.typed).total_src (.bwd b j)))
      bwd_tgt := fun j => (hW.cod _).trans (congrArg W.fib ((E.toO hE.typed).total_tgt (.bwd b j))) }
  have sq : ∀ {v P P'}, (E.toO hE.typed).hrvRel v P P' → W.pathMap v P = W.pathMap v P' :=
    fun h => hWS _ _ _ (Or.inl h)
  refine ⟨⟨fibOK, fun a => ?_, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  · exact
      { dom_ok := fibOK _
        cod_ok := fibOK _
        mono := fun x y h => (hE.map_ok a).mono h
        reg_eq := rfl
        singC_ok := fun _ => hW.map_ok _
        regC_ok := fun _ => hW.map_ok _
        singC_src := fun j => (hW.dom _).trans (congrArg W.fib ((E.toO hE.typed).total_src (.sc a j)))
        singC_tgt := fun j => (hW.cod _).trans (congrArg W.fib ((E.toO hE.typed).total_tgt (.sc a j)))
        regC_src := fun i => (hW.dom _).trans (congrArg W.fib ((E.toO hE.typed).total_src (.rc a i)))
        regC_tgt := fun i => (hW.cod _).trans (congrArg W.fib ((E.toO hE.typed).total_tgt (.rc a i)))
        left := fun i j h₁ h₂ => (pathMap_pair hL (E.toO hE.typed) hW (.fwd _ j) (.sc a j) _ rfl).symm.trans
          ((sq (.left a i j (by exact h₁) (by exact h₂))).trans (pathMap_pair hL (E.toO hE.typed) hW (.rc a _) (.fwd _ i) _ rfl))
        right := fun i j h₁ h₂ => (pathMap_pair hL (E.toO hE.typed) hW (.bwd _ j) (.sc a j) _ rfl).symm.trans
          ((sq (.right a i j (by exact h₁) (by exact h₂))).trans (pathMap_pair hL (E.toO hE.typed) hW (.rc a _) (.bwd _ i) _ rfl))
        inner := fun j j' h₁ h₂ => (pathMap_pair hL (E.toO hE.typed) hW (.bwd _ j) (.sc a j) _ rfl).symm.trans
          ((sq (.inner a j j' h₁ (by exact h₂))).trans (pathMap_pair hL (E.toO hE.typed) hW (.fwd _ j') (.sc a j') _ rfl))
        empty := fun i h₁ => (pathMap_pair hL (E.toO hE.typed) hW (.rc a _) (.fwd _ i) _ rfl).symm.trans
          ((sq (.empty a i (by exact h₁))).trans (pathMap_pair hL (E.toO hE.typed) hW (.rc a _) (.bwd _ i) _ rfl)) }
  · intro x P P' hSP
    obtain ⟨y, h, h'⟩ := hP x P P' hSP
    have e := (pathMap_eq_unfold hE P h).symm.trans ((hS _ _ _ hSP).trans (pathMap_eq_unfold hE P' h'))
    have hs : (E.toO hE.typed).psing P h = (E.toO hE.typed).psing P' h' := funext fun j => Fin.ext (sing_val_of_eq e j j rfl)
    have hr : (E.toO hE.typed).preg P h = (E.toO hE.typed).preg P' h' := by
      rw [OBundle.preg_eq_regDual (toO_mono hE) P h, OBundle.preg_eq_regDual (toO_mono hE) P' h', hs]
    rw [pathMap_fold (E.toO hE.typed) W (x := x) (y := y) P h, pathMap_fold (E.toO hE.typed) W (x := x) (y := y) P' h']
    refine ZMap.ext' rfl rfl (fun j => by rw [hs]; rfl) (fun i => by rw [hr]; rfl)
      (fun j => hWS _ _ _ (Or.inr (.sc hSP h h' hs hr j))) (fun i => ?_)
    have := hWS _ _ _ (Or.inr (.rc hSP h h' hs hr i))
    rw [← hr]
    exact this

end Resp

end ZBundle

end Diagram.Theory.Normalize
