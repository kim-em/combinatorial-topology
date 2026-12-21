module

public import Diagram.Theory.Normalize.ZDiagram

/-!
# Diagram.Theory.Normalize.ZDenseAgree — the top-first normal form agrees with the dense one

At height 2 the top-first normal form `normalizeZ 1` of a valid dense 2-diagram agrees with
the lawful dense normal form `Dense.nfFullL` (stage 1 over the base interval, then the
strict normal form of the reclassified base).

* `Dense.intQ D hE`: the map of bases from the base interval of `D` to the total poset of
  the one-fibre bundle `ofZigzag D`, sending the incidence `2J` (`2J+1`) to the forward
  (backward) leg `J`; **`Dense.intQ_open`**: it is open.
* **`Dense.toZB_eq_pull`**: over a lawful level, `toZB D` is the pullback of the unfolding
  of `ofZigzag D` along `intQ`.
* `Dense.foldFib_nf_unfold`: hence the fibre of the reclassified bundle `fold B (nf (unfold E))`
  is the coarsened dense 2-diagram `Dense.nfOf (normalizeDL D)`.
* `ZBundle.nf_fib_of_na_eq_zero`: over a base with no arrows, the fixed-base normal form is
  fibrewise the strict normal form `nf` of single zigzags.
* **`normalizeZ_one_eq_nfFullL`**: `normalizeZ 1 D hD = Dense.nfFullL D (Typed.of_ok hD)`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape LInt Relative ZBundle

variable {L : Level}

namespace Dense

section Q
variable (D : D2 L) (hE : (ZBundle.ofZigzag D).Typed)

/-- The one-fibre open bundle of a dense 2-diagram, over the point. -/
abbrev ptB : OBundle := (ZBundle.ofZigzag D).toO hE

/-- The fibre leg `⌊a / 2⌋`. -/
def half (a : Fin (2 * D.len)) : Fin D.len := ⟨a.val / 2, by omega⟩

/-- The incidence `2J`. -/
def ev (j : Fin D.len) : Fin (2 * D.len) := ⟨2 * j.val, by omega⟩
/-- The incidence `2J+1`. -/
def od (j : Fin D.len) : Fin (2 * D.len) := ⟨2 * j.val + 1, by omega⟩

theorem arrMap_ev (j : Fin D.len) : arrMap D (ev D j) = D.fwd j := by
  have h : (ev D j).val % 2 = 0 := by simp only [ev]; omega
  simp only [arrMap, h, ↓reduceIte]
  exact congrArg D.fwd (Fin.ext (by simp only [ev]; omega))

theorem arrMap_od (j : Fin D.len) : arrMap D (od D j) = D.bwd j := by
  have h : ¬ (od D j).val % 2 = 0 := by simp only [od]; omega
  simp only [arrMap, h, ↓reduceIte]
  exact congrArg D.bwd (Fin.ext (by simp only [od]; omega))

/-- The one-leg path over an incidence of the base interval. -/
def legPath (a : Fin (2 * D.len)) : List (Fin (ptB D hE).total.na) :=
  if a.val % 2 = 0 then [(ptB D hE).enc (.fwd 0 (half D a))] else [(ptB D hE).enc (.bwd 0 (half D a))]

theorem isPath_single {T : Graph} {e : Fin T.na} {x y : Fin T.n} (h1 : T.src e = x)
    (h2 : T.tgt e = y) : IsPath T x [e] y := ⟨h1, h2⟩

theorem intQ_isPath (a : Fin (2 * D.len)) :
    IsPath (ptB D hE).total ((ptB D hE).vtx 0 (arrSrc a)) (legPath D hE a)
      ((ptB D hE).vtx 0 (arrTgt a)) := by
  unfold legPath
  by_cases h : a.val % 2 = 0
  · simp only [h, ↓reduceIte]
    refine isPath_single (((ptB D hE).total_src _).trans (congrArg ((ptB D hE).vtx 0) (Fin.ext ?_)))
      (((ptB D hE).total_tgt _).trans (congrArg ((ptB D hE).vtx 0) (Fin.ext ?_)))
    · show 2 * (a.val / 2) = 2 * ((a.val + 1) / 2); omega
    · show 2 * (a.val / 2) + 1 = 2 * (a.val / 2) + 1; rfl
  · simp only [h, ↓reduceIte]
    refine isPath_single (((ptB D hE).total_src _).trans (congrArg ((ptB D hE).vtx 0) (Fin.ext ?_)))
      (((ptB D hE).total_tgt _).trans (congrArg ((ptB D hE).vtx 0) (Fin.ext ?_)))
    · show 2 * (a.val / 2 + 1) = 2 * ((a.val + 1) / 2); omega
    · show 2 * (a.val / 2) + 1 = 2 * (a.val / 2) + 1; rfl

/-- The base interval of `D` maps to the total poset of `ofZigzag D`: incidences go to
fibre legs. -/
def intQ : GMap (Graph.interval D.len) (ptB D hE).total where
  v p := (ptB D hE).vtx 0 p
  path := legPath D hE
  isPath a := intQ_isPath D hE a

theorem intQ_path_fwd (j : Fin D.len) :
    (intQ D hE).path (ev D j) = [(ptB D hE).enc (.fwd 0 j)] := by
  show legPath D hE _ = _
  unfold legPath
  simp only [show (ev D j).val % 2 = 0 by simp only [ev]; omega, ↓reduceIte]
  exact congrArg (fun j => [(ptB D hE).enc (.fwd 0 j)]) (Fin.ext (by simp only [half, ev]; omega))

theorem intQ_path_bwd (j : Fin D.len) :
    (intQ D hE).path (od D j) = [(ptB D hE).enc (.bwd 0 j)] := by
  show legPath D hE _ = _
  unfold legPath
  simp only [show ¬ (od D j).val % 2 = 0 by simp only [od]; omega, ↓reduceIte]
  exact congrArg (fun j => [(ptB D hE).enc (.bwd 0 j)]) (Fin.ext (by simp only [half, od]; omega))

theorem src_fwd (j : Fin D.len) : (ptB D hE).total.src ((ptB D hE).enc (.fwd 0 j)) =
    (ptB D hE).vtx 0 (arrSrc (ev D j)) :=
  ((ptB D hE).total_src _).trans (congrArg ((ptB D hE).vtx 0)
    (Fin.ext (by show 2 * j.val = 2 * ((2 * j.val + 1) / 2); omega)))

theorem src_bwd (j : Fin D.len) : (ptB D hE).total.src ((ptB D hE).enc (.bwd 0 j)) =
    (ptB D hE).vtx 0 (arrSrc (od D j)) :=
  ((ptB D hE).total_src _).trans (congrArg ((ptB D hE).vtx 0)
    (Fin.ext (by show 2 * (j.val + 1) = 2 * ((2 * j.val + 1 + 1) / 2); omega)))

theorem vtx_inj {p p' : Pos D.len} (h : (ptB D hE).vtx 0 p = (ptB D hE).vtx 0 p') : p = p' := by
  have h1 := (ptB D hE).vdec_vtx 0 p
  have h2 := (ptB D hE).vdec_vtx 0 p'
  rw [h] at h1
  exact eq_of_heq (Sigma.mk.inj (h1.symm.trans h2)).2

/-- **`intQ` is open.** -/
theorem intQ_open : (intQ D hE).Open := by
  intro y e he
  rw [← (ptB D hE).enc_dec e] at he ⊢
  generalize (ptB D hE).dec e = t at he ⊢
  rw [OBundle.total_tgt] at he
  cases t with
  | fwd b j =>
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : sPos j = y := vtx_inj D hE he
    refine ⟨arrSrc (ev D j), [(ev D j)],
      isPath_single rfl (Fin.ext ?_), ?_⟩
    · show 2 * (2 * j.val / 2) + 1 = 2 * j.val + 1; omega
    · exact (List.append_nil _).trans (intQ_path_fwd D hE j)
  | bwd b j =>
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : sPos j = y := vtx_inj D hE he
    refine ⟨arrSrc (od D j), [(od D j)],
      isPath_single rfl (Fin.ext ?_), ?_⟩
    · show 2 * ((2 * j.val + 1) / 2) + 1 = 2 * j.val + 1; omega
    · exact (List.append_nil _).trans (intQ_path_bwd D hE j)
  | sc a _ => exact a.elim0
  | rc a _ => exact a.elim0

end Q

theorem _root_.Diagram.Theory.Normalize.ZBundle.pathMap_single {T : Graph} {M : Level}
    (hL : Lawful M) {F : ZBundle T M} (hF : F.OK) (a : Fin T.na) {x : Fin T.n}
    (h : T.src a = x) : F.pathMap x [a] = F.map a := by
  subst h; exact pathMap_singleton hL hF a

section Pull
variable (hL : Lawful L) {D : D2 L} (hE : (ZBundle.ofZigzag D).OK)
include hL

/-- **`toZB D` is a pullback of the unfolding of `ofZigzag D`.** -/
theorem toZB_eq_pull :
    toZB D = pull (intQ D hE.typed) ((ZBundle.ofZigzag D).unfold hE.typed) := by
  have hU := unfold_ok hE
  show (⟨fib D, arrMap D⟩ : ZBundle (Graph.interval D.len) L) = ⟨_, _⟩
  congr 1
  · funext p
    exact (unfold_fib (ZBundle.ofZigzag D) hE.typed 0 p).symm
  · funext a
    show arrMap D a = ((ZBundle.ofZigzag D).unfold hE.typed).pathMap
      ((ptB D hE.typed).vtx 0 (arrSrc a)) ((intQ D hE.typed).path a)
    obtain ⟨j, rfl | rfl⟩ : ∃ j : Fin D.len, a = (ev D j) ∨
        a = (od D j) :=
      ⟨⟨a.val / 2, by omega⟩, by
        rcases Nat.mod_two_eq_zero_or_one a.val with h | h
        · exact Or.inl (Fin.ext (by simp only [ev]; omega))
        · exact Or.inr (Fin.ext (by simp only [od]; omega))⟩
    · rw [intQ_path_fwd, pathMap_single hL hU _ (src_fwd D hE.typed j)]
      refine Eq.trans ?_ (unfold_map_fwd (ZBundle.ofZigzag D) hE.typed 0 j).symm
      exact arrMap_ev D j
    · rw [intQ_path_bwd, pathMap_single hL hU _ (src_bwd D hE.typed j)]
      refine Eq.trans ?_ (unfold_map_bwd (ZBundle.ofZigzag D) hE.typed 0 j).symm
      exact arrMap_od D j

variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- The fixed-base normal form of the unfolding, pulled back to the interval, is the dense
stage-1 normal form. -/
theorem pull_nf_unfold :
    pull (intQ D hE.typed) (((ZBundle.ofZigzag D).unfold hE.typed).nf (unfold_ok hE).typed) =
      ZBundle.nfOf (E := toZB D) (hE := toZB_typed (Typed.of_ok ((ofZigzag_ok_iff D).1 hE)))
        (normalizeDL D (Typed.of_ok ((ofZigzag_ok_iff D).1 hE))) :=
  (nf_pull hL (intQ D hE.typed) (unfold_ok hE) (intQ_open D hE.typed)).symm.trans
    (ZBundle.nf_congr (toZB_eq_pull hL hE).symm _ _)

/-- **The reclassified fibre is the dense coarsened 2-diagram.** -/
theorem foldFib_nf_unfold :
    foldFib (ptB D hE.typed) (((ZBundle.ofZigzag D).unfold hE.typed).nf (unfold_ok hE).typed) 0 =
      nfOf (normalizeDL D (Typed.of_ok ((ofZigzag_ok_iff D).1 hE))) := by
  have hW := pull_nf_unfold hL hE
  have hWok := ZBundle.nf_ok hL (unfold_ok hE)
  refine Zigzag.ext' rfl (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · exact congrFun (congrArg ZBundle.fib hW) (rPos i)
  · exact congrFun (congrArg ZBundle.fib hW) (sPos j)
  · have := congrFun (congrArg ZBundle.map hW) (ev D j)
    refine Eq.trans ?_ this
    show _ = ZBundle.pathMap _ _ ((intQ D hE.typed).path (ev D j))
    erw [intQ_path_fwd, pathMap_single hL hWok _ (src_fwd D hE.typed j)]
    rfl
  · have := congrFun (congrArg ZBundle.map hW) (od D j)
    refine Eq.trans ?_ this
    show _ = ZBundle.pathMap _ _ ((intQ D hE.typed).path (od D j))
    erw [intQ_path_bwd, pathMap_single hL hWok _ (src_bwd D hE.typed j)]
    rfl

end Pull

end Dense

section Agree
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

theorem LCoarsening.ofFamily_tgt {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor] {k : ℕ}
    (Y : LInt M k) (R : Fin k → Bool) (hR : ∀ j, nonTriv Y j = true → R j = true)
    (e : R = nonTriv Y) :
    (LCoarsening.ofFamily Y R hR).tgt.toZigzag = (normalize Y).tgt.toZigzag := by
  subst e; rfl

/-- Over a base with no arrows, the fibre of the fixed-base normal form is the strict normal
form of the fibre. -/
theorem ZBundle.nf_fib_of_na_eq_zero {G : Graph} {M : Level} [DecidableEq M.Obj]
    [DecidableEq M.Mor] (F : ZBundle G M) (hF : F.Typed) (h : G.na = 0) (b : Fin G.n) :
    (F.nf hF).fib b = _root_.Diagram.Theory.Normalize.nf (F.fib b) := by
  have e := congrFun (closureFam_of_na_eq_zero (B := F.toO hF) (X := F.X hF) h) b
  exact LCoarsening.ofFamily_tgt _ _ ((F.toO hF).nonTriv_le_closureFam (F.X hF) b) e

/-- **Agreement at height 2**: the top-first normal form of a valid dense 2-diagram is the
lawful dense normal form. -/
theorem normalizeZ_one_eq_nfFullL (hL : Lawful L) (D : Dense.D2 L) (hD : D.OK) :
    normalizeZ (L := L) 1 D hD = Dense.nfFullL D (Dense.Typed.of_ok hD) := by
  have hE : (ZBundle.ofZigzag (M := L.iter 1) D).OK := (ofZigzag_ok_iff _).2 hD
  show ((fold _ (NF 0 _ _)).nf _).fib 0 = _
  refine (ZBundle.nf_fib_of_na_eq_zero _ _ rfl 0).trans ?_
  exact congrArg _root_.Diagram.Theory.Normalize.nf (Dense.foldFib_nf_unfold hL hE)

end Agree

end Diagram.Theory.Normalize
