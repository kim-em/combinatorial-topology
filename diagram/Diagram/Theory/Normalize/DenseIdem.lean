module

public import Diagram.Theory.Normalize.DenseNF

/-!
# Diagram.Theory.Normalize.DenseIdem — idempotence of the dense normaliser

* `nfD_eq_self`: if stage 1 retains every singular of a typed dense 2-diagram whose
  legs have regular maps the Wraith duals of their singular maps, `nfD` returns it
  unchanged.
* `ret_normalizeD_nfD`: stage 1 retains every singular of its own output (the seed
  and the forward closure are preserved by descent: nontriviality, both kinds of
  pin, and forward images).
* `ret_normalizeD_tgt`, `ret_normalizeD_nfFull`: the same after stage 2 (stage 2
  only deletes base singulars with identity legs between equal fibres, which carry
  no pins and propagate nothing).
* `nfD_idem`: `nfD (nfD D) = nfD D` for typed `D`.
* **`nfFull_idem`**: `nfFull (nfFull D) = nfFull D` for valid `D` (validity supplies
  the Wraith-dual regular maps that `nfD_eq_self` needs).
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

variable {L : Level}

/-! ## Coarsenings retaining everything -/

section
variable {k : ℕ}

/-- The identity labelled coarsening. -/
def LCoarsening.idC (Y : LInt L k) : LCoarsening Y := ⟨k, id, Y, IsCoarsening.id, pull_id Y⟩

/-- A labelled coarsening retaining every singular is the identity. -/
theorem LCoarsening.agree_id {Y : LInt L k} (q : LCoarsening Y) (h : ∀ j, ret q.map j = true) :
    q.m = k ∧ (∀ p, (q.map p).val = p.val) ∧ q.tgt.toZigzag = Y.toZigzag := by
  obtain ⟨h1, ⟨hh1, e1, p1⟩, -⟩ := (LCoarsening.idC Y).existsUnique_factor q
    (fun j _ => by simp [LCoarsening.idC, ret, sPos_val])
  obtain ⟨h2, ⟨hh2, -, -⟩, -⟩ := q.existsUnique_factor (LCoarsening.idC Y) (fun j _ => h j)
  exact LCoarsening.agree_of_factors hh1 e1 p1 hh2

end

theorem regDual_val_congr {n m n' m' : ℕ} (g : Fin n → Fin m) (g' : Fin n' → Fin m') (hn : n = n')
    (hg : ∀ j : Fin n, (g j).val = (g' (Fin.cast hn j)).val) (i : Fin (m + 1)) (i' : Fin (m' + 1))
    (hi : i.val = i'.val) : (regDual g i).val = (regDual g' i').val := by
  subst hn
  simp only [regDual]
  rw [show (List.ofFn g).countP (fun j => decide (j.val < i.val)) =
      ((List.ofFn g).map Fin.val).countP (fun x => decide (x < i.val)) by rw [List.countP_map]; rfl,
    show (List.ofFn g').countP (fun j => decide (j.val < i'.val)) =
      ((List.ofFn g').map Fin.val).countP (fun x => decide (x < i'.val)) by rw [List.countP_map]; rfl,
    List.map_ofFn, List.map_ofFn, hi]
  congr 2
  funext j
  simpa using hg j

theorem sing_val_of_eq {f g : ZMap L} (e : f = g) (j : Fin f.dom.len) (j' : Fin g.dom.len)
    (h : j.val = j'.val) : (f.sing j).val = (g.sing j').val := by
  subst e; rw [Fin.ext h]


/-! ## Bundle coarsenings retaining everything -/

section
variable {B : OBundle} {X : B.Labels L}

theorem BCoarsening.map_val_of_all (r : BCoarsening B X) (hall : ∀ b j, r.ret b j = true)
    (b : Fin B.n) (x : Pos (B.len b)) : ((r.fib b).map x).val = x.val :=
  ((r.fib b).agree_id (hall b)).2.1 x

theorem BCoarsening.sec_val_of_all (r : BCoarsening B X) (hall : ∀ b j, r.ret b j = true)
    (b : Fin B.n) (y : Pos (r.fib b).m) : (sec (r.fib b).map y).val = y.val := by
  have := sec_spec (r.fib b).isCoarsening.surj y
  have h := r.map_val_of_all hall b (sec (r.fib b).map y)
  rw [this] at h
  exact h.symm

theorem BCoarsening.back_val_of_all (r : BCoarsening B X) (hall : ∀ b j, r.ret b j = true)
    (b : Fin B.n) (j' : Fin (r.fib b).m) : (r.back b j').val = j'.val := by
  have := r.sec_val_of_all hall b (sPos j')
  simp only [BCoarsening.back, sIdx_val, sPos_val] at this ⊢; omega

theorem BCoarsening.coarseSing_val_of_all (r : BCoarsening B X) (hall : ∀ b j, r.ret b j = true)
    (a : Fin B.na) (j' : Fin (r.fib (B.src a)).m) :
    (r.coarseSing a j').val = (B.sing a (r.back _ j')).val := by
  have := r.map_val_of_all hall (B.tgt a) (sPos (B.sing a (r.back _ j')))
  simp only [BCoarsening.coarseSing, rIdx_val, sPos_val] at this ⊢; omega

end

namespace Dense

/-! ## Stage 1 retaining everything is the identity -/

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fib_rPos (D : D2 L) (i : Fin (D.len + 1)) : fib D (rPos i) = D.reg i :=
  ofZigzag_obj_rPos D i

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fib_sPos (D : D2 L) (j : Fin D.len) : fib D (sPos j) = D.sing j :=
  ofZigzag_obj_sPos D j

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem arrMap_fwd (D : D2 L) (i : Fin D.len) : arrMap D ⟨2 * i.val, by omega⟩ = D.fwd i := by
  simp only [arrMap, show (2 * i.val) % 2 = 0 by omega, ↓reduceIte]
  exact congrArg D.fwd (Fin.ext (by simp))

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem arrMap_bwd (D : D2 L) (i : Fin D.len) : arrMap D ⟨2 * i.val + 1, by omega⟩ = D.bwd i := by
  simp only [arrMap, show ¬ (2 * i.val + 1) % 2 = 0 by omega, ↓reduceIte]
  exact congrArg D.bwd (Fin.ext (by simp; omega))

variable {D : D2 L} {hD : Typed D}

/-- If stage 1 retains everything, the coarse fibres are the fibres. -/
theorem cz_eq_fib (hall : ∀ p j, (normalizeD D hD).ret p j = true) (p : Pos D.len) :
    cz D hD p = fib D p := by
  have := ((normalizeD D hD).fib p).agree_id (hall p)
  exact this.2.2.trans (toZigzag_ofZigzag _)

/-- If stage 1 retains everything, the coarse legs are the legs (given `reg_eq`). -/
theorem coarseMap_eq (hall : ∀ p j, (normalizeD D hD).ret p j = true) (a : Fin (2 * D.len))
    (hreg : (arrMap D a).reg = regDual (arrMap D a).sing) : coarseMap D hD a = arrMap D a := by
  have hd : (coarseMap D hD a).dom = (arrMap D a).dom := (cz_eq_fib hall _).trans (arrMap_dom hD a).symm
  have hc : (coarseMap D hD a).cod = (arrMap D a).cod := (cz_eq_fib hall _).trans (arrMap_cod hD a).symm
  have hs : ∀ j, ((coarseMap D hD a).sing j).val =
      ((arrMap D a).sing (Fin.cast (congrArg Zigzag.len hd) j)).val := by
    intro j
    have h1 := (normalizeD D hD).coarseSing_val_of_all hall a j
    have h4 : ((toTower2 D hD).sing a ((normalizeD D hD).back (arrSrc a) j)).val =
        ((arrMap D a).sing (Fin.cast (congrArg Zigzag.len hd) j)).val := by
      show ((arrMap D a).sing _).val = _
      congr 2
      apply Fin.ext
      exact (normalizeD D hD).back_val_of_all hall (arrSrc a) j
    exact h1.trans h4
  refine Relative.ZMap.ext' hd hc hs (fun i => ?_) (fun j => ?_) (fun i => ?_)
  · rw [hreg]
    exact regDual_val_congr _ _ (congrArg Zigzag.len hd) hs _ _ rfl
  · show (arrMap D a).singC _ = _
    congr 1; apply Fin.ext; exact (normalizeD D hD).back_val_of_all hall (arrSrc a) j
  · show (arrMap D a).regC _ = _
    congr 1; apply Fin.ext
    show (sec ((normalizeD D hD).fib (arrTgt a)).map (rPos i)).val / 2 = i.val
    have key : (sec ((normalizeD D hD).fib (arrTgt a)).map (rPos i)).val = 2 * i.val :=
      ((normalizeD D hD).sec_val_of_all hall _ (rPos i)).trans (rPos_val i)
    omega

/-- **If stage 1 retains everything, `nfD` is the identity** (for legs whose regular
maps are the Wraith duals of their singular maps). -/
theorem nfD_eq_self (hall : ∀ p j, (normalizeD D hD).ret p j = true)
    (hreg : ∀ a, (arrMap D a).reg = regDual (arrMap D a).sing) : nfD D hD = D := by
  refine Relative.Zigzag.ext' (X := nfD D hD) (Y := D) rfl ?_ ?_ ?_ ?_
  · intro i; exact (cz_eq_fib hall _).trans (fib_rPos D i)
  · intro j; exact (cz_eq_fib hall _).trans (fib_sPos D j)
  · intro j
    exact (coarseMap_eq hall _ (hreg _)).trans (arrMap_fwd D j)
  · intro j
    exact (coarseMap_eq hall _ (hreg _)).trans (arrMap_bwd D j)

/-! ## Stage 1 retains everything of its own output -/


omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem ext_eq_of_val {k : ℕ} (F : Fin k → Bool) (x : Fin k) {n : ℕ} (h : x.val = n) :
    ext F n = F x := by
  subst h; simp [ext]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem sing_cast {Z Z' : Zigzag L} (e : Z = Z') (j : Fin Z.len) :
    Z.sing j = Z'.sing (Fin.cast (congrArg Zigzag.len e) j) := by
  subst e; rfl

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem regC_eq_of_collapse_cast {f : ZMap L} {Zc : Zigzag L} (ec : f.cod = Zc) {m' : ℕ}
    {d : Pos Zc.len → Pos m'} (hd : IsCoarsening d)
    (htgt : ∀ i : Fin Zc.len, ret d i = false →
      f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.castSucc) =
        f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.succ))
    {i₁ i₂ : Fin (Zc.len + 1)} (e : d (rPos i₁) = d (rPos i₂)) :
    f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i₁) =
      f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i₂) := by
  subst ec
  simpa using regC_eq_of_collapse hd (by simpa using htgt) e

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem not_decide_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q)
    (hq : (!decide q) = true) : (!decide p) = true := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hq ⊢
  exact fun hp => hq (h.mp hp)

theorem fib_nfD (D : D2 L) (hD : Typed D) (p : Pos (nfD D hD).len) : fib (nfD D hD) p = cz D hD p := by
  unfold fib
  by_cases h : p.val % 2 = 0
  · refine (dite_eq_left h).trans ?_
    exact congrArg (cz D hD) (Fin.ext (by show 2 * (p.val / 2) = p.val; omega))
  · refine (dite_eq_right h).trans ?_
    exact congrArg (cz D hD) (Fin.ext (by show 2 * (p.val / 2) + 1 = p.val; omega))

theorem arrMap_nfD (D : D2 L) (hD : Typed D) (a : Fin (2 * (nfD D hD).len)) :
    arrMap (nfD D hD) a = coarseMap D hD a := by
  unfold arrMap
  by_cases h : a.val % 2 = 0
  · refine (ite_eq_left h).trans ?_
    exact congrArg (coarseMap D hD) (Fin.ext (by simp only; omega))
  · refine (ite_eq_right h).trans ?_
    exact congrArg (coarseMap D hD) (Fin.ext (by simp only; omega))

theorem pin_nfD (D : D2 L) (hD : Typed D) (p : Pos (nfD D hD).len) (n : ℕ) :
    pin (nfD D hD) p n = (List.finRange (2 * (nfD D hD).len)).any fun a =>
      (decide (arrSrc a = p) && srcPin (coarseMap D hD a) n) ||
        (decide (arrTgt a = p) && tgtPin (coarseMap D hD a) n) := by
  unfold pin
  congr 1
  funext a
  rw [arrMap_nfD]

/-- Retained pins of `D` are pins of `nfD D`. -/
theorem pin_nfD_of_pin (D : D2 L) (hD : Typed D) (p : Pos D.len) (j : Fin ((toTower2 D hD).bundle.len p))
    (hj : (normalizeD D hD).ret p j = true) (h : pin D p j.val = true) :
    pin (nfD D hD) p (rIdx _ j hj).val = true := by
  erw [pin_nfD]
  obtain ⟨a, -, ha⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨a, List.mem_finRange a, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  rcases ha with ⟨hp, hs⟩ | ⟨hp, ht⟩
  · subst hp
    refine Or.inl ⟨rfl, ?_⟩
    have hlt : j.val < (arrMap D a).dom.len := by rw [arrMap_dom hD a]; exact j.isLt
    have e1 := singC_nfD D hD a j hj
    have e2 : (coarseMap D hD a).dom.sing (rIdx _ j hj) =
        (arrMap D a).dom.sing (Fin.cast (congrArg Zigzag.len (arrMap_dom hD a)).symm j) := by
      have h1 : ((normalizeD D hD).fib (arrSrc a)).tgt.obj (((normalizeD D hD).fib (arrSrc a)).map (sPos j)) =
          (ofZigzag (fib D (arrSrc a))).obj (sPos j) :=
        congrArg (fun Y => LInt.obj Y (sPos j)) ((normalizeD D hD).fib (arrSrc a)).pull_eq
      show ((normalizeD D hD).fib (arrSrc a)).tgt.obj (sPos (rIdx _ j hj)) = _
      exact ((congrArg _ (sPos_rIdx _ j hj)).trans h1).trans
        ((ofZigzag_obj_sPos _ _).trans (sing_cast (arrMap_dom hD a).symm j))
    unfold srcPin at hs ⊢
    rw [dite_eq_left hlt] at hs
    refine (dite_eq_left (rIdx _ j hj).isLt).trans ?_
    exact not_decide_of_iff
      (q := (arrMap D a).singC ⟨j.val, hlt⟩ = L.id ((arrMap D a).dom.sing ⟨j.val, hlt⟩))
      ⟨fun h => e1.symm.trans (h.trans (congrArg L.id e2)),
        fun h => e1.trans (h.trans (congrArg L.id e2).symm)⟩ hs
  · subst hp
    refine Or.inr ⟨rfl, ?_⟩
    have hlt : j.val < (arrMap D a).cod.len := by rw [arrMap_cod hD a]; exact j.isLt
    unfold tgtPin at ht ⊢
    rw [dite_eq_left hlt] at ht
    refine (dite_eq_left (rIdx _ j hj).isLt).trans ?_
    have hc := ((normalizeD D hD).fib (arrTgt a)).isCoarsening
    have htg : ∀ i : Fin (fib D (arrTgt a)).len, ret ((normalizeD D hD).fib (arrTgt a)).map i = false →
        (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hD a)).symm i.castSucc) =
          (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hD a)).symm i.succ) :=
      fun i hi => (dropped_redundant D hD (arrTgt a) i hi).2.2 a rfl (by rw [arrMap_cod hD a]; exact i.isLt)
    have rv := retained_vals hc (ret_iff.mp hj)
    have r1 := regC_eq_of_collapse_cast (arrMap_cod hD a) hc htg
      ((rep_spec hc (rIdx _ j hj).castSucc).trans rv.1.symm)
    have r2 := regC_eq_of_collapse_cast (arrMap_cod hD a) hc htg
      ((rep_spec hc (rIdx _ j hj).succ).trans rv.2.symm)
    exact not_decide_of_iff
      (q := (arrMap D a).regC ⟨j.val, by omega⟩ = (arrMap D a).regC ⟨j.val + 1, by omega⟩)
      ⟨fun h => r1.symm.trans (h.trans r2), fun h => r1.trans (h.trans r2.symm)⟩ ht

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem band_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]
omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by simp_all
omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by simp_all

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem triv_congr {Z Z' : Zigzag L} (e : Z = Z') (j : Fin Z.len) (j' : Fin Z'.len)
    (h : j.val = j'.val) : (ofZigzag Z).Triv j ↔ (ofZigzag Z').Triv j' := by
  subst e; rw [Fin.ext h]

/-- **Stage 1 retains every singular of its own output.** -/
theorem ret_normalizeD_nfD (D : D2 L) (hD : Typed D) :
    ∀ p j, (normalizeD (nfD D hD) (typed_nfD D hD)).ret p j = true := by
  let N := nfD D hD
  let hN := typed_nfD D hD
  let q := normalizeD D hD
  let R' := (toTower2 N hN).bundle.closureFam (pinned N hN)
  have hlen : ∀ p : Pos N.len, (fib N p).len = (q.fib p).m := fun p =>
    congrArg Zigzag.len (fib_nfD D hD p)
  have hq : ∀ p j, (toTower2 D hD).bundle.closureFam (pinned D hD) p j = true → q.ret p j = true :=
    fun p j h => (congrFun (congrFun (ret_normalizeD D hD) p) j).trans h
  let R : ∀ p, Fin ((toTower2 D hD).bundle.len p) → Bool := fun p j =>
    q.ret p j && ext (R' p) (((q.fib p).map (sPos j)).val / 2)
  have closed : (toTower2 D hD).bundle.ForwardClosed R := by
    intro a j h
    have hj := band_left h
    have h2 := band_right h
    have hlt : (rIdx _ j hj).val < (toTower2 N hN).bundle.len ((toTower2 D hD).bundle.src a) :=
      lt_of_lt_of_eq (rIdx _ j hj).isLt (hlen _).symm
    have h3 : R' _ ⟨_, hlt⟩ = true := (ext_eq_of_val _ ⟨_, hlt⟩ rfl).symm.trans h2
    have h4 := (toTower2 N hN).bundle.closureFam_closed (pinned N hN) a _ h3
    have hval : ((toTower2 N hN).bundle.sing a ⟨_, hlt⟩).val =
        (rIdx _ ((toTower2 D hD).bundle.sing a j) (q.closed a j hj)).val :=
      (sing_val_of_eq (arrMap_nfD D hD a) _ (rIdx _ j hj) rfl).trans
        (congrArg Fin.val (q.coarseSing_rIdx a j hj))
    exact band_true (q.closed a j hj) ((ext_eq_of_val _ _ hval).trans h4)
  have seed : ∀ p j, nonTriv (pinned D hD p) j = true → R p j = true := by
    intro p j h
    have hj : q.ret p j = true := hq p j (OBundle.nonTriv_le_closureFam _ _ p j h)
    have hlt : (rIdx _ j hj).val < (toTower2 N hN).bundle.len p :=
      lt_of_lt_of_eq (rIdx _ j hj).isLt (hlen _).symm
    refine band_true hj ((ext_eq_of_val _ ⟨_, hlt⟩ rfl).trans ?_)
    apply OBundle.nonTriv_le_closureFam
    apply (nonTriv_pinned N hN p ⟨_, hlt⟩).mpr
    rcases (nonTriv_pinned D hD p j).mp h with h1 | h1
    · left
      apply nonTriv_eq_true.mpr
      intro ht
      apply nonTriv_eq_true.mp h1
      have hp : pull (q.fib p).map (q.fib p).tgt = (toTower2 D hD).X p := (q.fib p).pull_eq
      have t1 := triv_pull_iff (q.fib p).isCoarsening (q.fib p).tgt (ret_iff.mp hj) (j := j)
      have e5 : ofZigzag (cz D hD p) = (q.fib p).tgt := ofZigzag_toZigzag _
      have t2 := (triv_congr (fib_nfD D hD p) ⟨_, hlt⟩ (rIdx _ j hj) rfl).mp ht
      have t3 : (q.fib p).tgt.Triv (rIdx _ j hj) :=
        cast (congrArg (fun Y => LInt.Triv Y (rIdx _ j hj)) e5) t2
      have t4 := t1.mpr t3
      exact cast (congrArg (fun Y => LInt.Triv Y j) hp) t4
    · right
      exact pin_nfD_of_pin D hD p j hj h1
  intro p x
  have hx : x.val < (q.fib p).m := lt_of_lt_of_eq x.isLt (hlen p)
  obtain ⟨j, hj, hjx⟩ := exists_rIdx (q.fib p).isCoarsening ⟨x.val, hx⟩
  have hc : (toTower2 D hD).bundle.closureFam (pinned D hD) p j = true :=
    (congrFun (congrFun (ret_normalizeD D hD) p) j).symm.trans hj
  have hR := OBundle.closureFam_least _ _ R closed seed p j hc
  have h2 := band_right hR
  refine (congrFun (congrFun (ret_normalizeD N hN) p) x).trans ?_
  exact (ext_eq_of_val (R' p) x (congrArg Fin.val hjx).symm).symm.trans h2

theorem nfD_idem (D : D2 L) (hD : Typed D) : nfD (nfD D hD) (typed_nfD D hD) = nfD D hD :=
  nfD_eq_self (ret_normalizeD_nfD D hD) (fun a => by rw [arrMap_nfD]; rfl)

/-! ## Stage 2 preserves total retention -/

section Stage2
variable {E : D2 L} {hE : Typed E} (c : LCoarsening (ofZigzag E))

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fib_tgt (p : Pos E.len) : fib c.tgt.toZigzag (c.map p) = fib E p := by
  have h1 : fib c.tgt.toZigzag (c.map p) = c.tgt.obj (c.map p) := by
    show (ofZigzag c.tgt.toZigzag).obj (c.map p) = _
    rw [ofZigzag_toZigzag]
  exact h1.trans (congrArg (fun Y => LInt.obj Y p) c.pull_eq)

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- Typing descends along a base coarsening. -/
theorem typed_tgt (hE : Typed E) : Typed c.tgt.toZigzag := by
  have hc := c.isCoarsening
  have hrv : ∀ (j : Fin E.len) (hj : ret c.map j = true),
      c.map (rPos j.castSucc) = rPos (rIdx c.map j hj).castSucc ∧
        c.map (rPos j.succ) = rPos (rIdx c.map j hj).succ :=
    fun j hj => retained_vals hc (ret_iff.mp hj)
  have obj : ∀ x, c.tgt.obj (c.map x) = (ofZigzag E).obj x :=
    fun x => congrArg (fun Y => LInt.obj Y x) c.pull_eq
  have fw : ∀ j (hj : ret c.map j = true), c.tgt.fwd (rIdx c.map j hj) = E.fwd j := fun j hj =>
    (pull_fwd_ret c.tgt hj).symm.trans (congrArg (fun Y => LInt.fwd Y j) c.pull_eq)
  have bw : ∀ j (hj : ret c.map j = true), c.tgt.bwd (rIdx c.map j hj) = E.bwd j := fun j hj =>
    (pull_bwd_ret c.tgt hj).symm.trans (congrArg (fun Y => LInt.bwd Y j) c.pull_eq)
  refine ⟨fun j' => ?_, fun j' => ?_, fun j' => ?_, fun j' => ?_⟩
  all_goals obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'
  · show (c.tgt.fwd _).dom = c.tgt.obj (rPos _)
    rw [fw j hj]
    exact (hE.fwd_src j).trans ((ofZigzag_obj_rPos E _).symm.trans ((obj _).symm.trans
      (congrArg c.tgt.obj (hrv j hj).1)))
  · show (c.tgt.fwd _).cod = c.tgt.obj (sPos _)
    rw [fw j hj, sPos_rIdx, obj, hE.fwd_tgt, ofZigzag_obj_sPos]
  · show (c.tgt.bwd _).dom = c.tgt.obj (rPos _)
    rw [bw j hj]
    exact (hE.bwd_src j).trans ((ofZigzag_obj_rPos E _).symm.trans ((obj _).symm.trans
      (congrArg c.tgt.obj (hrv j hj).2)))
  · show (c.tgt.bwd _).cod = c.tgt.obj (sPos _)
    rw [bw j hj, sPos_rIdx, obj, hE.bwd_tgt, ofZigzag_obj_sPos]

end Stage2

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem arr_cases {K : ℕ} (a : Fin (2 * K)) :
    ∃ J : Fin K, a = ⟨2 * J.val, by omega⟩ ∨ a = ⟨2 * J.val + 1, by omega⟩ :=
  ⟨⟨a.val / 2, by omega⟩, by
    by_cases h : a.val % 2 = 0
    · left; ext; simp only; omega
    · right; ext; simp only; omega⟩

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem pull_fwd_del {M : Level} {k m : ℕ} {d : Pos k → Pos m} (Y : LInt M m) {j : Fin k}
    (hj : ret d j = false) : (pull d Y).fwd j = M.id (Y.obj (d (sPos j))) := by
  have : ¬ (d (sPos j)).val % 2 = 1 := by simpa [ret] using hj
  simp only [pull, this, ↓reduceDIte]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem pull_bwd_del {M : Level} {k m : ℕ} {d : Pos k → Pos m} (Y : LInt M m) {j : Fin k}
    (hj : ret d j = false) : (pull d Y).bwd j = M.id (Y.obj (d (sPos j))) := by
  have : ¬ (d (sPos j)).val % 2 = 1 := by simpa [ret] using hj
  simp only [pull, this, ↓reduceDIte]

section Stage2'
variable {E : D2 L} (c : LCoarsening (ofZigzag E))

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- Each incidence of `E` is either kept by the base coarsening (with the same leg) or
lies over a deleted base singular (an identity leg, collapsed). -/
theorem inc_cases (a : Fin (2 * E.len)) :
    (∃ a' : Fin (2 * c.m), arrMap c.tgt.toZigzag a' = arrMap E a ∧
      c.map (arrSrc a) = arrSrc a' ∧ c.map (arrTgt a) = arrTgt a') ∨
    (arrMap E a = ZMap.id (fib E (arrTgt a)) ∧ c.map (arrSrc a) = c.map (arrTgt a)) := by
  have hc := c.isCoarsening
  have obj : ∀ x, c.tgt.obj (c.map x) = fib E x :=
    fun x => congrArg (fun Y => LInt.obj Y x) c.pull_eq
  obtain ⟨J, rfl | rfl⟩ := arr_cases a
  · by_cases hJ : ret c.map J = true
    · left
      refine ⟨⟨2 * (rIdx c.map J hJ).val, by omega⟩, ?_, ?_, ?_⟩
      · refine (arrMap_fwd c.tgt.toZigzag (rIdx c.map J hJ)).trans ?_
        refine Eq.trans ?_ (arrMap_fwd E J).symm
        exact (pull_fwd_ret c.tgt hJ).symm.trans (congrArg (fun Y => LInt.fwd Y J) c.pull_eq)
      · rw [arrSrc_fwd', arrSrc_fwd', (retained_vals hc (ret_iff.mp hJ)).1]; rfl
      · rw [arrTgt_fwd', arrTgt_fwd', ← sPos_rIdx _ J hJ]
    · right
      simp only [Bool.not_eq_true] at hJ
      refine ⟨?_, ?_⟩
      · refine (arrMap_fwd E J).trans ?_
        refine ((congrArg (fun Y => LInt.fwd Y J) c.pull_eq).symm.trans (pull_fwd_del c.tgt hJ)).trans ?_
        show ZMap.id _ = ZMap.id _
        rw [obj, arrTgt_fwd']
      · rw [arrSrc_fwd', arrTgt_fwd', (deleted_vals hc hJ).1]
  · by_cases hJ : ret c.map J = true
    · left
      refine ⟨⟨2 * (rIdx c.map J hJ).val + 1, by omega⟩, ?_, ?_, ?_⟩
      · refine (arrMap_bwd c.tgt.toZigzag (rIdx c.map J hJ)).trans ?_
        refine Eq.trans ?_ (arrMap_bwd E J).symm
        exact (pull_bwd_ret c.tgt hJ).symm.trans (congrArg (fun Y => LInt.bwd Y J) c.pull_eq)
      · rw [arrSrc_bwd', arrSrc_bwd', (retained_vals hc (ret_iff.mp hJ)).2]; rfl
      · rw [arrTgt_bwd', arrTgt_bwd', ← sPos_rIdx _ J hJ]
    · right
      simp only [Bool.not_eq_true] at hJ
      refine ⟨?_, ?_⟩
      · refine (arrMap_bwd E J).trans ?_
        refine ((congrArg (fun Y => LInt.bwd Y J) c.pull_eq).symm.trans (pull_bwd_del c.tgt hJ)).trans ?_
        show ZMap.id _ = ZMap.id _
        rw [obj, arrTgt_bwd']
      · rw [arrSrc_bwd', arrTgt_bwd', (deleted_vals hc hJ).2]


omit [DecidableEq L.Obj] in
theorem srcPin_id (Z : Zigzag L) (n : ℕ) : srcPin (ZMap.id Z) n = false := by
  unfold srcPin; split <;> simp [ZMap.id]

omit [DecidableEq L.Obj] in
theorem reg_ne_of_tgtPin_id {Z : Zigzag L} {n : ℕ} (h : tgtPin (ZMap.id Z) n = true) :
    ∃ hn : n < Z.len, Z.reg ⟨n, by omega⟩ ≠ Z.reg ⟨n + 1, by omega⟩ := by
  unfold tgtPin at h
  split at h
  · rename_i hn
    refine ⟨hn, fun e => ?_⟩
    simp only [ZMap.id, Bool.not_eq_true'] at h
    exact of_decide_eq_false h (congrArg L.id e)
  · cases h

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem sing_val_id {f : ZMap L} {Z : Zigzag L} (hm : f = ZMap.id Z) (j : Fin f.dom.len) :
    (f.sing j).val = j.val := by
  subst hm; rfl

/-- **Stage 2 preserves total retention**: if stage 1 retains everything of `E`, it
retains everything of any labelled coarsening of `E`'s base. -/
theorem ret_normalizeD_tgt {E : D2 L} {hE : Typed E} (c : LCoarsening (ofZigzag E))
    (hall : ∀ p j, (normalizeD E hE).ret p j = true) :
    ∀ p j, (normalizeD c.tgt.toZigzag (typed_tgt c hE)).ret p j = true := by
  let E' := c.tgt.toZigzag
  let hE' := typed_tgt c hE
  let R' := (toTower2 E' hE').bundle.closureFam (pinned E' hE')
  have hlen : ∀ p, (fib E' (c.map p)).len = (fib E p).len := fun p =>
    congrArg Zigzag.len (fib_tgt c p)
  let R : ∀ p, Fin ((toTower2 E hE).bundle.len p) → Bool := fun p x => ext (R' (c.map p)) x.val
  have mv : ∀ {y₁ y₂ : Pos c.m} (e : y₁ = y₂) (n : ℕ), ext (R' y₁) n = ext (R' y₂) n := by
    intro y₁ y₂ e n; subst e; rfl
  have closed : (toTower2 E hE).bundle.ForwardClosed R := by
    intro a x h
    rcases inc_cases c a with ⟨a', hm, e1, e2⟩ | ⟨hm, e⟩
    · have h1 : ext (R' (arrSrc a')) x.val = true := (mv e1 x.val).symm.trans h
      have hlt : x.val < (toTower2 E' hE').bundle.len (arrSrc a') :=
        lt_of_lt_of_eq x.isLt ((hlen _).symm.trans (congrArg (fun y => (fib E' y).len) e1))
      have h3 : R' _ ⟨_, hlt⟩ = true := (ext_eq_of_val _ ⟨_, hlt⟩ rfl).symm.trans h1
      have h4 := (toTower2 E' hE').bundle.closureFam_closed (pinned E' hE') a' _ h3
      have hval : ((toTower2 E' hE').bundle.sing a' ⟨_, hlt⟩).val =
          ((toTower2 E hE).bundle.sing a x).val :=
        sing_val_of_eq hm _ _ rfl
      exact (mv e2 _).trans ((ext_eq_of_val _ _ hval).trans h4)
    · have hval : ((toTower2 E hE).bundle.sing a x).val = x.val :=
        sing_val_id hm _
      show ext (R' (c.map (arrTgt a))) _ = true
      rw [hval, ← mv e]
      exact h
  have seed : ∀ p x, nonTriv (pinned E hE p) x = true → R p x = true := by
    intro p x h
    have hlt : x.val < (toTower2 E' hE').bundle.len (c.map p) := lt_of_lt_of_eq x.isLt (hlen p).symm
    refine (ext_eq_of_val _ ⟨_, hlt⟩ rfl).trans ?_
    apply OBundle.nonTriv_le_closureFam
    apply (nonTriv_pinned E' hE' (c.map p) ⟨_, hlt⟩).mpr
    have hN : nonTriv ((toTower2 E hE).X p) x = true → nonTriv ((toTower2 E' hE').X (c.map p)) ⟨_, hlt⟩ = true := by
      intro h1
      apply nonTriv_eq_true.mpr
      intro ht
      exact nonTriv_eq_true.mp h1 ((triv_congr (fib_tgt c p) ⟨_, hlt⟩ x rfl).mp ht)
    rcases (nonTriv_pinned E hE p x).mp h with h1 | h1
    · exact Or.inl (hN h1)
    · obtain ⟨a, -, ha⟩ := List.any_eq_true.mp h1
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
      rcases inc_cases c a with ⟨a', hm, e1, e2⟩ | ⟨hm, e⟩
      · right
        refine List.any_eq_true.mpr ⟨a', List.mem_finRange a', ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases ha with ⟨hp, hs⟩ | ⟨hp, ht⟩
        · left; refine ⟨e1.symm.trans (congrArg c.map hp), ?_⟩
          show srcPin (arrMap E' a') x.val = true
          rw [hm]; exact hs
        · right; refine ⟨e2.symm.trans (congrArg c.map hp), ?_⟩
          show tgtPin (arrMap E' a') x.val = true
          rw [hm]; exact ht
      · rcases ha with ⟨-, hs⟩ | ⟨hp, ht⟩
        · rw [hm, srcPin_id] at hs; cases hs
        · left
          apply hN
          rw [hm] at ht
          obtain ⟨hn, hne⟩ := reg_ne_of_tgtPin_id ht
          apply nonTriv_eq_true.mpr
          intro htr
          subst hp
          have := (ofZigzag_triv_iff (fib E (arrTgt a)) x).mp htr
          apply hne
          have e3 : (⟨x.val, by omega⟩ : Fin ((fib E (arrTgt a)).len + 1)) = x.castSucc := rfl
          have e4 : (⟨x.val + 1, by omega⟩ : Fin ((fib E (arrTgt a)).len + 1)) = x.succ := rfl
          exact this.1.trans this.2.1.symm
  intro y x
  obtain ⟨p, rfl⟩ := c.isCoarsening.surj y
  have hx : x.val < (toTower2 E hE).bundle.len p := lt_of_lt_of_eq x.isLt (hlen p)
  have hc : (toTower2 E hE).bundle.closureFam (pinned E hE) p ⟨_, hx⟩ = true :=
    (congrFun (congrFun (ret_normalizeD E hE) p) _).symm.trans (hall p _)
  have hR := OBundle.closureFam_least _ _ R closed seed p _ hc
  refine (congrFun (congrFun (ret_normalizeD E' hE') (c.map p)) x).trans ?_
  exact (ext_eq_of_val (R' (c.map p)) x rfl).symm.trans hR

end Stage2'

/-! ## Idempotence of the whole pipeline -/

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- The legs of a valid dense 2-diagram have regular maps the Wraith duals of their
singular maps. -/
theorem arrMap_reg_eq {D : D2 L} (hD : D.OK) (a : Fin (2 * D.len)) :
    (arrMap D a).reg = regDual (arrMap D a).sing := by
  have : ∀ f : ZMap L, ZMap.OK f → f.reg = regDual f.sing := fun f hf => hf.reg_eq
  unfold arrMap
  by_cases h : a.val % 2 = 0
  · exact (ite_eq_left h).symm ▸ this _ (hD.fwd_ok _)
  · exact (ite_eq_right h).symm ▸ this _ (hD.bwd_ok _)

/-- Stage 1 retains every singular of the full normal form. -/
theorem ret_normalizeD_nfFull (D : D2 L) (hD : Typed D) (hF : Typed (nfFull D hD)) :
    ∀ p j, (normalizeD (nfFull D hD) hF).ret p j = true :=
  ret_normalizeD_tgt (hE := typed_nfD D hD) (stage2 D hD) (ret_normalizeD_nfD D hD)

/-- **Idempotence of the dense pipeline**: normalising the full normal form of a
valid dense 2-diagram returns it unchanged. -/
theorem nfFull_idem {D : D2 L} (hD : D.OK) (hF : Typed (nfFull D (Typed.of_ok hD))) :
    nfFull (nfFull D (Typed.of_ok hD)) hF = nfFull D (Typed.of_ok hD) := by
  have h1 : nfD (nfFull D (Typed.of_ok hD)) hF = nfFull D (Typed.of_ok hD) :=
    nfD_eq_self (ret_normalizeD_nfFull D _ hF) (arrMap_reg_eq (nfFull_ok hD))
  refine (nfFull_eq_nf _ hF).trans ?_
  rw [h1]
  exact nf_nfFull D _

end


end Dense

end Diagram.Theory.Normalize

end
